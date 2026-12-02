(* SPDX-License-Identifier: MIT *)
(** * LimDown.LimMmDown — lowering the limit under a request the budget does not refuse

    For the four arms with a budget mark ([brk], [mmap], [mprotect],
    [mremap]): where the mark is [false] at the lower limit, every outcome
    at a model is an outcome at that model with the limit lowered
    ([lim_cond]).  The mark reads the gate of the one resolution the
    request can take, so the gate passes at the lower limit; the walk reads
    it off the mark after rewriting the branch tests the walk has taken.

    The one gate the mark does not read is [mremap]'s move: the mark reads
    the move's charge ([Mremap.mremap_move_budget_b]) and the move's gate
    reads the post-state backing at the destination
    ([Mremap.mremap_final_budget_b]).  They agree on a model whose lazy and
    materialized ledgers lie under live mappings
    ([WfInvariant.mremap_move_budget_admits_fresh_wf]); that fact enters as
    the section hypothesis [mv_gate] over an invariant [MV]. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs.
From LinuxProcessSemantics Require Import LinuxProcessSem.Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import VmMapsDisjoint.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require NoaccessOwned.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.LimDown Require Import LimBase LimFrame LimMm.
Import ListNotations.
Open Scope bv_scope.
Open Scope sys_scope.

(** [brk]: the mark is the grow's budget conjunct failing, on the requests
    where [brk_r_ok] consults it. *)
Lemma brk_r_ok_down : forall m req r L,
  brk_budget_refused_b (with_lim L m) req = false ->
  brk_r_ok m req r = true -> brk_r_ok (with_lim L m) req r = true.
Proof.
  intros m req r L HC H. unfold brk_budget_refused_b, brk_r_ok, brk_grow_ok in *.
  lim_unwrap. lim_unwrap_in HC. cbv zeta in *.
  set (h := m_vmmaps m) in *.
  destruct (w_is0 req || (bv_unsigned req <? bv_unsigned (min_brk h)))%Z eqn:E1;
    [exact H|].
  destruct (bv_unsigned req <? bv_unsigned (vm_brk h))%Z eqn:E2; [exact H|].
  cbn [negb andb] in HC.
  apply andb_true_iff in H as [Hr H]. rewrite Hr. cbn [andb].
  destruct (0 <? bv_unsigned (vm_brk h))%Z eqn:E3; [|exact H].
  destruct (bv_unsigned (vm_brk h) <? bv_unsigned r)%Z eqn:E4; [|exact H]. cbn [andb] in *.
  apply andb_true_iff in H as [Hroom _]. rewrite Hroom. cbn [andb].
  (* the grow moves the break: [r] is [req] *)
  apply orb_true_iff in Hr as [Hr | Hr]; apply bv_eqb_eq in Hr; subst r.
  - destruct (bv_unsigned (vm_brk h) <? bv_unsigned req)%Z eqn:E5; [|discriminate E4].
    cbn [andb] in HC. apply negb_false_iff in HC. exact HC.
  - apply Z.ltb_lt in E4. lia.
Qed.

Section Down.

Variable MV : Model -> Prop.

Hypothesis mv_gate : forall m old old_n dst new_n,
  MV m ->
  (bv_unsigned dst mod page_size = 0)%Z ->
  (bv_unsigned new_n mod page_size = 0)%Z ->
  (0 < bv_unsigned new_n)%Z ->
  (bv_unsigned dst + bv_unsigned new_n <= alloc_top (m_vmmaps m))%Z ->
  region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) dst new_n = true ->
  mremap_move_budget_b m old old_n new_n = true ->
  mremap_final_budget_b m old old_n dst new_n = true.

Lemma page_align_is0_b_false_u : forall len,
  page_align_is0_b len = false ->
  bv_unsigned (Z_to_bv 64 (page_round_up_Z (bv_unsigned len)))
  = page_round_up_Z (bv_unsigned len)
  /\ (0 < page_round_up_Z (bv_unsigned len))%Z
  /\ (page_round_up_Z (bv_unsigned len) mod page_size = 0)%Z.
Proof.
  intros len H. unfold page_align_is0_b in H.
  apply orb_false_iff in H as [H0 H]. apply Z.leb_gt in H.
  pose proof (bv_unsigned_in_range 64 len) as Hr.
  change (bv_modulus 64) with two_pow_64 in Hr.
  assert (Hm : (page_round_up_Z (bv_unsigned len) mod page_size = 0)%Z).
  { unfold page_round_up_Z. apply Z_mod_mult. }
  assert (Hge : (bv_unsigned len <= page_round_up_Z (bv_unsigned len))%Z).
  { exact (NoaccessOwned.pu_ge (bv_unsigned len)). }
  assert (Hne : bv_unsigned len <> 0%Z) by exact (w_is0_false len H0).
  split; [apply Z_to_bv_small; change (bv_modulus 64) with two_pow_64; lia|].
  split; [lia | exact Hm].
Qed.

Lemma mremap_dst_ok_down : forall m L old_nZ new_nZ old old_n dst new_n,
  MV (with_lim L m) ->
  mremap_move_budget_b (with_lim L m) old old_n new_n = true ->
  bv_unsigned new_n = new_nZ ->
  (0 < new_nZ)%Z -> (new_nZ mod page_size = 0)%Z ->
  mremap_dst_ok m old_nZ new_nZ old old_n dst new_n ->
  mremap_dst_ok (with_lim L m) old_nZ new_nZ old old_n dst new_n.
Proof.
  intros m L old_nZ new_nZ old old_n dst new_n HMV Hmv Hn Hpos Hmod [Hp Hf].
  split; [exact Hp|].
  unfold mremap_fresh_b in *. cbv zeta in *.
  rewrite !andb_true_iff in Hf.
  destruct Hf as (((((Hne & Hal) & Hd0) & Htop) & Hfree) & _).
  rewrite !andb_true_iff. split; [split; [split; [split; [split|]|]|]|]; try assumption.
  apply mv_gate; [exact HMV | apply Z.eqb_eq; exact Hal | rewrite Hn; exact Hmod
    | rewrite Hn; exact Hpos | rewrite Hn; apply Z.leb_le; exact Htop | exact Hfree | exact Hmv].
Qed.

Lemma mremap_dst_ok_down_sz : forall m L old_nZ old old_n dst new_size,
  MV (with_lim L m) ->
  page_align_is0_b new_size = false ->
  mremap_move_budget_b (with_lim L m) old old_n
    (Z_to_bv 64 (page_round_up_Z (bv_unsigned new_size))) = true ->
  mremap_dst_ok m old_nZ (page_round_up_Z (bv_unsigned new_size)) old old_n dst
    (Z_to_bv 64 (page_round_up_Z (bv_unsigned new_size))) ->
  mremap_dst_ok (with_lim L m) old_nZ (page_round_up_Z (bv_unsigned new_size)) old old_n dst
    (Z_to_bv 64 (page_round_up_Z (bv_unsigned new_size))).
Proof.
  intros m L old_nZ old old_n dst new_size HMV Hal Hmv H.
  destruct (page_align_is0_b_false_u new_size Hal) as (Hn & Hpos & Hmod).
  eapply mremap_dst_ok_down; eassumption.
Qed.

End Down.

(* =========================================================================
   The walk
   ========================================================================= *)

(** Read the gate at the lowered model off the mark there ([HCm]), after
    rewriting the branch tests the walk has already decided. *)
Ltac lim_gate_down :=
  match goal with
  | HCm : ?mk = false |- ?g = true =>
      let HC := fresh "HC" in pose proof HCm as HC;
      try match goal with
        | E1 : (?a =? ?b)%Z = false, E2 : (?b <? ?a)%Z = false |- _ =>
            let E3 := fresh "E" in
            assert (E3 : (b <=? a)%Z = false)
              by (apply Z.leb_gt; apply Z.eqb_neq in E1; apply Z.ltb_ge in E2; lia)
        end;
      unfold brk_budget_refused_b, mmap_budget_refused_b, mprotect_budget_refused_b,
        mremap_budget_refused_b in HC;
      lim_unwrap_in HC; cbv zeta in HC;
      repeat match goal with
        | E : ?c = ?v |- _ =>
            lazymatch v with true => idtac | false => idtac end;
            tryif constr_eq c mk then fail else idtac;
            tryif constr_eq E HC then fail else idtac;
            lazymatch type of HC with
            | context [c] => rewrite E in HC
            end
        end;
      cbv beta iota in HC;
      apply negb_false_iff in HC; exact HC
  end.

Ltac lim_gate1_down H :=
  first
    [ exact_syn H
    | lazymatch type of H with
      | brk_r_ok _ _ _ = true =>
          match goal with HCm : brk_budget_refused_b _ _ = false |- _ =>
            exact (brk_r_ok_down _ _ _ _ HCm H) end
      | mremap_dst_ok _ _ _ _ _ _ _ =>
          match goal with
          | HMV : ?MVp (with_lim _ _),
            Hg : forall m0 old0 old_n0 dst0 new_n0, ?MVp m0 -> _ |- _ =>
            refine (mremap_dst_ok_down_sz MVp Hg _ _ _ _ _ _ _ HMV _ _ H);
            [ assumption | lim_gate_down ]
          end
      | _ => lim_gate_down
      end
    | lim_unwrap; exact H ].

Ltac lim_gate H ::=
  first [ lim_gate1 H
        | lim_gate1_down H
        | let H1 := fresh "HP" in let H2 := fresh "HP" in
          destruct H as [H1 H2]; split; [lim_gate1_down H1 | lim_gate1_down H2] ].

Ltac lim_down_step :=
  match goal with
  | |- lim_cond _ _ (if ?b then _ else _) => destruct b eqn:?
  | |- lim_cond _ _ (bind get_model _) =>
      apply lcond_bind_get_model_dep;
      let HCm := fresh "HCm" in let HMV := fresh "HMV" in
      intros ? ? HCm; cbv beta in HCm;
      lazymatch type of HCm with _ /\ _ => destruct HCm as [HCm HMV] | _ => idtac end;
      repeat (cbn beta zeta iota; first [ progress lim_unwrap | lim_step2 ])
  | |- lim_cond _ _ (alt _ _) => apply lcond_alt
  | |- lim_cond _ _ _ => solve [ apply lcond_of_frame; lim_walk ]
  | |- lim_cond _ _ ?c => let h := lim_head c in progress unfold h
  end.

Ltac lim_down_walk := intros; repeat (cbn beta zeta iota; lim_down_step).

Lemma ld_brk_spec : forall req,
  lim_cond mlim (fun L m => brk_budget_refused_b (with_lim L m) req = false) (brk_spec req).
Proof. intros; unfold brk_spec; lim_down_walk. Qed.

Lemma ld_mprotect_spec : forall addr len prot,
  lim_cond mlim (fun L m => mprotect_budget_refused_b addr len prot (with_lim L m) = false)
    (mprotect_spec addr len prot).
Proof. intros; unfold mprotect_spec; lim_down_walk. Qed.

Lemma ld_mmap_spec : forall addr len prot flags fd off,
  lim_cond mlim
    (fun L m => mmap_budget_refused_b addr len prot flags fd off (with_lim L m) = false)
    (mmap_spec addr len prot flags fd off).
Proof.
  intros; unfold mmap_spec.
  destruct (negb (mmap_off_aligned_b off)) eqn:?; [lim_down_walk|].
  destruct (negb (mmap_anon_b flags)) eqn:?; [lim_down_walk|].
  destruct (w_is0 len) eqn:?; [lim_down_walk|].
  destruct (mmap_modeled_b prot flags off) eqn:?; [lim_down_walk|].
  destruct (mmap_noaccess_b prot flags off) eqn:?; [lim_down_walk|].
  destruct (mmap_fixed_noaccess_b prot flags off) eqn:?; [lim_down_walk|].
  destruct (mmap_fixed_rw_b prot flags off) eqn:?; [lim_down_walk|].
  destruct (mmap_noreplace_noaccess_b prot flags off) eqn:?; [lim_down_walk|].
  destruct (mmap_noreplace_rw_b prot flags off) eqn:?; lim_down_walk.
Qed.

Section DownMremap.
Variable MV : Model -> Prop.
Hypothesis mv_gate : forall m old old_n dst new_n,
  MV m ->
  (bv_unsigned dst mod page_size = 0)%Z ->
  (bv_unsigned new_n mod page_size = 0)%Z ->
  (0 < bv_unsigned new_n)%Z ->
  (bv_unsigned dst + bv_unsigned new_n <= alloc_top (m_vmmaps m))%Z ->
  region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) dst new_n = true ->
  mremap_move_budget_b m old old_n new_n = true ->
  mremap_final_budget_b m old old_n dst new_n = true.

Lemma ld_mremap_spec : forall old old_size new_size flags,
  lim_cond mlim
    (fun L m => mremap_budget_refused_b old old_size new_size flags (with_lim L m) = false
                /\ MV (with_lim L m))
    (mremap_spec old old_size new_size flags).
Proof.
  intros; unfold mremap_spec.
  destruct (negb (Z.eqb (bv_unsigned flags) MREMAP_MAYMOVE)) eqn:?; [lim_down_walk|].
  destruct (negb (Z.eqb (bv_unsigned old mod page_size) 0)) eqn:?; [lim_down_walk|].
  destruct (page_align_is0_b new_size) eqn:?; [lim_down_walk|].
  destruct (TASK_SIZE <? page_round_up_Z (bv_unsigned new_size))%Z eqn:?; [lim_down_walk|].
  destruct (page_align_is0_b old_size) eqn:?; lim_down_walk.
Qed.
End DownMremap.
