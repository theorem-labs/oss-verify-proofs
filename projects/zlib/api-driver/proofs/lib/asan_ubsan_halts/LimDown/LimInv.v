(* SPDX-License-Identifier: MIT *)
(** * LimDown.LimInv — the ledger invariant along a run

    [WfInvariant.WF] (the VM ledgers are well formed and every lazy byte
    and materialized page lies under a live mapping) and [WfInvariant.LZ_NZ]
    (no lazy entry is empty) hold at every configuration a run reaches.
    [WfInvariant.v] proves the initial state and the six writer arms for
    [WF], and says what it leaves open: the composition to a run, and the
    writer arms of [LZ_NZ].  This file closes both:
    - the 86 arms that are not writers keep the whole VM state
      ([LimArms1]/[LimArms2], projection [m_vm]);
    - [LZ_NZ] of the six writers is a walk ([sp_walk]) over the four
      constructions they build the lazy ledger from: subtract a range, add a
      lazy interior, keep it, or move it ([vm_resize_backing]). *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs.
From LinuxProcessSemantics Require Import LinuxProcessSem.Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require NoaccessOwned.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.LimDown Require Import LimBase LimFrame WfInvariant.
Import ListNotations.
Open Scope bv_scope.
Open Scope sys_scope.

(* =========================================================================
   [LZ_NZ] of the lazy constructions
   ========================================================================= *)

Lemma word_rng : forall w : word, (0 <= bv_unsigned w < 2 ^ 64)%Z.
Proof.
  intro w. pose proof (bv_unsigned_in_range 64 w) as H.
  change (bv_modulus 64) with (2 ^ 64)%Z in H. exact H.
Qed.

Lemma z2bv_small : forall z, (0 <= z < 2 ^ 64)%Z -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. apply Z_to_bv_small. change (bv_modulus 64) with (2 ^ 64)%Z. exact Hz. Qed.

Definition NZ (L : list (word * word)) : Prop := forall a n, In (a, n) L -> (0 < bv_unsigned n)%Z.

Lemma NZ_app : forall l1 l2, NZ l1 -> NZ l2 -> NZ (l1 ++ l2).
Proof. intros l1 l2 H1 H2 a n Hin. apply in_app_or in Hin as [H|H]; [exact (H1 _ _ H) | exact (H2 _ _ H)]. Qed.

(** No fit premise: a remnant is never larger than the entry it was cut from. *)
Lemma NZ_iv_subtract : forall a sz lo hi, (0 < bv_unsigned sz)%Z ->
  NZ (iv_subtract a sz lo hi).
Proof.
  intros a sz lo hi Hsz b n Hin. unfold iv_subtract in Hin. cbv zeta in Hin.
  pose proof (word_rng a). pose proof (word_rng sz).
  apply in_app_or in Hin as [Hin | Hin].
  - destruct (bv_unsigned a <? lo)%Z eqn:E; [|destruct Hin].
    destruct Hin as [Heq|[]]. injection Heq as <- <-. apply Z.ltb_lt in E.
    set (x := Z.min (bv_unsigned sz) (lo - bv_unsigned a)).
    assert (Hx : (0 < x <= bv_unsigned sz)%Z).
    { subst x. split; [apply Z.min_glb_lt; [exact Hsz | apply Z.lt_0_sub, E] | apply Z.le_min_l]. }
    rewrite z2bv_small by (destruct Hx as [Hx1 Hx2]; destruct H0 as [_ H0];
      split; [apply Z.lt_le_incl, Hx1 | exact (Z.le_lt_trans _ _ _ Hx2 H0)]).
    apply Hx.
  - destruct (hi <? bv_unsigned a + bv_unsigned sz)%Z eqn:E; [|destruct Hin].
    destruct Hin as [Heq|[]]. injection Heq as <- <-. apply Z.ltb_lt in E.
    set (x := (bv_unsigned a + bv_unsigned sz - Z.max (bv_unsigned a) hi)%Z).
    assert (Hx : (0 < x <= bv_unsigned sz)%Z).
    { subst x. pose proof (Z.le_max_l (bv_unsigned a) hi) as Hm1.
      assert (Hm2 : (Z.max (bv_unsigned a) hi < bv_unsigned a + bv_unsigned sz)%Z)
        by (apply Z.max_lub_lt; [apply Z.lt_add_pos_r, Hsz | exact E]).
      split; [apply Z.lt_0_sub, Hm2 |].
      apply (Z.le_trans _ (bv_unsigned a + bv_unsigned sz - bv_unsigned a)%Z);
        [apply Z.sub_le_mono_l, Hm1 | rewrite Z.add_simpl_l; apply Z.le_refl]. }
    rewrite z2bv_small by (destruct Hx as [Hx1 Hx2]; destruct H0 as [_ H0];
      split; [apply Z.lt_le_incl, Hx1 | exact (Z.le_lt_trans _ _ _ Hx2 H0)]).
    apply Hx.
Qed.

Lemma NZ_maps_subtract : forall L lo hi, NZ L -> NZ (maps_subtract L lo hi).
Proof.
  induction L as [|[a sz] L IH]; intros lo hi H; cbn [maps_subtract]; [intros ? ? []|].
  apply NZ_app.
  - apply NZ_iv_subtract. apply (H a sz). left. reflexivity.
  - apply IH. intros b n Hin. apply (H b n). right. exact Hin.
Qed.

(** No fit premise either: the interior is never longer than the range. *)
Lemma NZ_lazy_interior : forall a n, NZ (lazy_interior a n).
Proof.
  intros A N a n Hin. unfold lazy_interior in Hin. cbv zeta in Hin.
  pose proof (word_rng A) as RA. pose proof (word_rng N) as RN.
  set (lo := bv_unsigned A) in *. set (hi := (lo + bv_unsigned N)%Z) in *.
  set (lo' := (((lo + page_size - 1) / page_size) * page_size)%Z) in *.
  set (hi' := ((hi / page_size) * page_size)%Z) in *.
  assert (Hlo : (lo <= lo')%Z).
  { subst lo'. exact (NoaccessOwned.pu_ge lo). }
  assert (Hhi : (hi' <= hi)%Z).
  { subst hi'. rewrite Z.mul_comm. apply Z.mul_div_le. unfold page_size. reflexivity. }
  clearbody lo' hi'.
  destruct (lo' <? hi')%Z eqn:E; [|destruct Hin].
  destruct Hin as [Heq|[]]. injection Heq as <- <-. apply Z.ltb_lt in E.
  assert (Hb : (0 <= hi' - lo' < 2 ^ 64)%Z) by (subst hi; clear -RA RN Hlo Hhi E; lia).
  rewrite (z2bv_small _ Hb). clear -E. lia.
Qed.

Lemma lz_with_vmmaps : forall h m, LZ_NZ m -> LZ_NZ (with_vmmaps h m).
Proof. intros h m H. exact H. Qed.

Lemma lz_with_vm_backing : forall lz mt m, NZ lz -> LZ_NZ (with_vm_backing lz mt m).
Proof. intros lz mt m H. exact H. Qed.

Lemma lz_forget_range : forall lo hi m, LZ_NZ m -> LZ_NZ (vm_forget_range lo hi m).
Proof. intros lo hi m H. apply lz_with_vm_backing. apply NZ_maps_subtract. exact H. Qed.

Lemma lz_forget_ranges : forall rs m, LZ_NZ m -> LZ_NZ (forget_vm_ranges rs m).
Proof.
  induction rs as [|[a n] rs IH]; intros m H; [exact H|].
  cbn [forget_vm_ranges]. apply IH, lz_forget_range, H.
Qed.

Lemma lz_add_lazy : forall a n m, LZ_NZ m -> LZ_NZ (vm_add_lazy a n m).
Proof. intros a n m H. apply lz_with_vm_backing, NZ_app; [apply NZ_lazy_interior | exact H]. Qed.

Lemma lz_with_brk_next : forall m req r, LZ_NZ m -> LZ_NZ (with_brk_next m req r).
Proof. intros m req r H. apply lz_forget_ranges, lz_with_vmmaps, H. Qed.

Lemma lz_mmap_backing : forall flags a n m, LZ_NZ m -> LZ_NZ (with_mmap_backing flags a n m).
Proof. intros. unfold with_mmap_backing. destruct (mmap_noreserve_b flags); auto using lz_add_lazy. Qed.

Lemma lz_mmap_replacement : forall flags a n m,
  LZ_NZ m -> LZ_NZ (with_mmap_replacement flags a n m).
Proof. intros. apply lz_mmap_backing, lz_forget_range. assumption. Qed.

Lemma lz_mmap_destroyed : forall a n h m, LZ_NZ m -> LZ_NZ (with_mmap_destroyed a n h m).
Proof. intros. apply lz_forget_range, lz_with_vmmaps. assumption. Qed.

Lemma lz_resize_backing : forall b old old_n dst new_n m,
  LZ_NZ m -> LZ_NZ (vm_resize_backing b old old_n dst new_n m).
Proof.
  intros b old old_n dst new_n m H. unfold vm_resize_backing. cbv zeta.
  apply lz_with_vm_backing.
  assert (Hk : NZ (maps_subtract (maps_subtract (m_vm_lazy m)
              (bv_unsigned old) (bv_unsigned old + bv_unsigned old_n))
              (bv_unsigned dst) (bv_unsigned dst + bv_unsigned new_n)))
    by (apply NZ_maps_subtract, NZ_maps_subtract, H).
  destruct b; [apply NZ_app; [apply NZ_lazy_interior | exact Hk] | exact Hk].
Qed.

Lemma lz_mremap_next : forall m old old_n dst new_n,
  LZ_NZ m -> LZ_NZ (mremap_model_next m old old_n dst new_n).
Proof. intros. apply lz_resize_backing, lz_with_vmmaps. assumption. Qed.

Lemma lz_mprotect_next : forall m addr n, LZ_NZ m -> LZ_NZ (mprotect_model_next m addr n).
Proof. intros. apply lz_with_vmmaps. assumption. Qed.

Lemma lz_madvise_next : forall m addr n, LZ_NZ m -> LZ_NZ (madvise_dontneed_next m addr n).
Proof. intros m addr n H. exact H. Qed.

(* =========================================================================
   The preservation walk
   ========================================================================= *)

Section Pres.
Variable Q : Model -> Prop.

Definition spres {A} (c : Sys A) : Prop :=
  forall i m x m' evs, Q m -> c i m (Ok x m' evs) -> Q m'.

Lemma sp_pure {A} : forall (x : A), spres (pure x).
Proof. intros x i m y m' evs H Hc. unfold pure in Hc. injection Hc as _ E _. subst m'. exact H. Qed.

Lemma sp_unmodeled {A} : spres (@unmodeled A).
Proof. intros i m x m' evs H Hc. discriminate Hc. Qed.

Lemma sp_choose {A} : forall (P : A -> Prop), spres (choose P).
Proof. intros P i m x m' evs H (y & _ & Hc). injection Hc as _ E _. subst m'. exact H. Qed.

Lemma sp_emit : forall evs, spres (emit evs).
Proof. intros evs0 i m x m' evs H Hc. injection Hc as _ E _. subst m'. exact H. Qed.

Lemma sp_input : spres input.
Proof. intros i m x m' evs H Hc. injection Hc as _ E _. subst m'. exact H. Qed.

Lemma sp_sysno : spres sysno.
Proof. intros i m x m' evs H Hc. injection Hc as _ E _. subst m'. exact H. Qed.

Lemma sp_arg : forall k, spres (arg k).
Proof. intros k i m x m' evs H Hc. injection Hc as _ E _. subst m'. exact H. Qed.

Lemma sp_get_fds : spres get_fds.
Proof. intros i m x m' evs H Hc. injection Hc as _ E _. subst m'. exact H. Qed.

Lemma sp_alt {A} : forall (c1 c2 : Sys A), spres c1 -> spres c2 -> spres (alt c1 c2).
Proof. intros c1 c2 H1 H2 i m x m' evs H [Hc|Hc]; [exact (H1 _ _ _ _ _ H Hc) | exact (H2 _ _ _ _ _ H Hc)]. Qed.

Lemma sp_bind {A B} : forall (c : Sys A) (k : A -> Sys B),
  spres c -> (forall y, spres (k y)) -> spres (bind c k).
Proof.
  intros c k Hc Hk i m x m' evs H (y & m1 & evs1 & evs2 & H1 & H2 & _).
  exact (Hk y _ _ _ _ _ (Hc _ _ _ _ _ H H1) H2).
Qed.

Lemma sp_modify : forall f, (forall m, Q m -> Q (f m)) -> spres (modify f).
Proof. intros f Hf i m x m' evs H Hc. unfold modify in Hc. injection Hc as _ E _. subst m'. exact (Hf m H). Qed.

Lemma sp_bind_get_model {A} : forall (k : Model -> Sys A),
  (forall m0, Q m0 -> spres (k m0)) -> spres (bind get_model k).
Proof.
  intros k Hk i m x m' evs H Hc. apply bind_get_model in Hc. exact (Hk m H _ _ _ _ _ H Hc).
Qed.

Lemma sp_bind_get_vmmaps {A} : forall (k : VmMaps -> Sys A),
  (forall h, spres (k h)) -> spres (bind get_vmmaps k).
Proof.
  intros k Hk i m x m' evs H Hc. apply bind_get_vmmaps in Hc. exact (Hk _ _ _ _ _ _ H Hc).
Qed.

End Pres.

Global Hint Resolve lz_with_vmmaps lz_forget_range lz_forget_ranges lz_add_lazy
  lz_with_brk_next lz_mmap_backing lz_mmap_replacement lz_mmap_destroyed
  lz_resize_backing lz_mremap_next lz_mprotect_next lz_madvise_next : lzdb.

Ltac sp_step :=
  match goal with
  | |- spres _ (bind get_model _) => apply sp_bind_get_model; intros
  | |- spres _ (bind get_vmmaps _) => apply sp_bind_get_vmmaps; intros
  | |- spres _ (bind _ _) => apply sp_bind; [| intros]
  | |- spres _ (alt _ _) => apply sp_alt
  | |- spres _ (pure _) => apply sp_pure
  | |- spres _ (choose _) => apply sp_choose
  | |- spres _ (emit _) => apply sp_emit
  | |- spres _ (@unmodeled _) => apply sp_unmodeled
  | |- spres _ input => apply sp_input
  | |- spres _ sysno => apply sp_sysno
  | |- spres _ (arg _) => apply sp_arg
  | |- spres _ get_fds => apply sp_get_fds
  | |- spres _ (modify _) => apply sp_modify; intros; eauto 4 with lzdb
  | |- spres _ (if ?b then _ else _) => destruct b
  | |- spres _ (match ?x with _ => _ end) => destruct x
  | |- spres _ ?c => let h := lim_head c in progress unfold h
  end.

Ltac sp_walk := intros; repeat (cbn beta zeta iota; sp_step).

Lemma lzp_brk : forall req, spres LZ_NZ (brk_spec req).
Proof. intros; unfold brk_spec; sp_walk. Qed.
Lemma lzp_munmap : forall addr len, spres LZ_NZ (munmap_spec addr len).
Proof. intros; unfold munmap_spec; sp_walk. Qed.
Lemma lzp_mmap : forall addr len prot flags fd off, spres LZ_NZ (mmap_spec addr len prot flags fd off).
Proof. intros; unfold mmap_spec; sp_walk. Qed.
Lemma lzp_mremap : forall old old_size new_size flags,
  spres LZ_NZ (mremap_spec old old_size new_size flags).
Proof. intros; unfold mremap_spec; sp_walk. Qed.
Lemma lzp_mprotect : forall addr len prot, spres LZ_NZ (mprotect_spec addr len prot).
Proof. intros; unfold mprotect_spec; sp_walk. Qed.
Lemma lzp_madvise : forall addr len advice, spres LZ_NZ (madvise_spec addr len advice).
Proof. intros; unfold madvise_spec; sp_walk. Qed.
