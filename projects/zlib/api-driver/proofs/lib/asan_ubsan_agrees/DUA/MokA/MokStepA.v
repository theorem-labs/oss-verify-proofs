(* mmap-port (side-2 MODEL-OK, AllocSafeA part (a);                  naming; DEV r0           ): the per-event step
   lemmas of the ASan allocator model's mapping events against DUA/MokA/MokInvA r1 (8c2108f2).
   Part 1, the node layer: a contained rw MAP_FIXED (the carve, the free-array growth and the pointer-array commit all
   map rw inside a PROT_NONE reservation the allocator holds) answers exactly its address, with lps's post-state
   (Checks/Sys/Mm/Mmap.check_mmap's contained rw branch), once its budget holds: the failure answers are refusals
   beside that grant, so alloc_forced's node relation drops them (NodesMm04.nstep_refusal_no_grant), as
   NodesMm04.nstep_mmap_fixed_none_no_err does for PROT_NONE. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MmapComplete NodesMm04.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO.P04 Require Import Mmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import OldShims.   (*            u1, as        os1: bv_eqb_sym *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section FixedRw.
Variables (a len prot flags : Z).
Hypothesis Hlen : 0 < len < 2^64.
Hypothesis Ha : 0 <= a.
Hypothesis Hal : a mod 4096 = 0.
Hypothesis Hwrap : a + mmap_len len < 2^64.

Let aw := Z_to_bv 64 a.
Let lenw := Z_to_bv 64 len.
Let nZ := mmap_len len.
Let nw := Z_to_bv 64 nZ.
Let ifx := pure_input 222 [Z_to_bv 64 a; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                           Z_to_bv 64 (-1); Z_to_bv 64 0].

(* NodesMm04's FixedMmap facts, restated here (that section's lemmas close over different variable sets) *)
Lemma frw_len_facts : w_is0 lenw = false /\ page_round_up_Z (bv_unsigned lenw) = nZ /\ bv_unsigned aw = a.
Proof.
  pose proof (mmap_len_bound len ltac:(lia)).
  repeat split.
  - subst lenw. rewrite w_is0_lit by lia. apply Z.eqb_neq. lia.
  - subst lenw nZ. rewrite unsigned_lit by lia. reflexivity.
  - subst aw. apply unsigned_lit. lia.
Qed.

Lemma frw_gate_wrap : (two_pow_64 <=? bv_unsigned aw + page_round_up_Z (bv_unsigned lenw)) = false.
Proof. destruct frw_len_facts as (_ & -> & ->). apply Z.leb_gt. unfold two_pow_64. subst nZ. lia. Qed.

Lemma frw_gate_align : negb (Z.eqb (bv_unsigned aw mod page_size) 0) = false.
Proof. destruct frw_len_facts as (_ & _ & ->). rewrite page_size_4096, Hal. reflexivity. Qed.

Lemma frw_shape_pre :
  mmap_fixed_rw_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  negb (mmap_off_aligned_b (Z_to_bv 64 0)) = false
  /\ negb (mmap_anon_b (Z_to_bv 64 flags)) = false
  /\ mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false
  /\ mmap_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false
  /\ mmap_fixed_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false.
Proof.
  intros Hs. unfold mmap_fixed_rw_b in Hs. apply andb_prop in Hs as [Hs _]. apply andb_prop in Hs as [Hp Hc].
  apply Z.eqb_eq in Hp. apply Z.eqb_eq in Hc.
  assert (BIT : Z.testbit (mmap_flags_core (Z_to_bv 64 flags)) 5 = true) by (rewrite Hc; reflexivity).
  unfold mmap_flags_core in BIT. rewrite Z.ldiff_spec in BIT. apply andb_prop in BIT as [BIT _].
  split; [reflexivity|]. split.
  { unfold mmap_anon_b. apply negb_false_iff, negb_true_iff, Z.eqb_neq. intros Z0.
    assert (T' : Z.testbit (Z.land (bv_unsigned (Z_to_bv 64 flags)) MAP_ANONYMOUS) 5 = true) by (rewrite Z.land_spec, BIT; reflexivity).
    rewrite Z0 in T'. discriminate. }
  assert (NE : Z.eqb (mmap_flags_core (Z_to_bv 64 flags)) (MAP_PRIVATE + MAP_ANONYMOUS) = false) by (rewrite Hc; reflexivity).
  unfold mmap_modeled_b, mmap_noaccess_b, mmap_fixed_noaccess_b. rewrite NE, Hp, !andb_false_r. cbn. auto.
Qed.

Lemma frw_ifx_off : injected_family_off alloc_forced_cfg ifx = true.
Proof. reflexivity. Qed.
Lemma frw_ifx_refusal_enomem : forall mo, refusal_b ifx mo (errno_ret ENOMEM) = true.
Proof. intros mo. reflexivity. Qed.
Lemma frw_ifx_refusal_errno_in : forall mo r, refusal_b ifx mo r = errno_ret_in mmap_errnos r.
Proof. intros mo r. reflexivity. Qed.

(** the contained rw MAP_FIXED's post-state *)
Definition fixed_rw_post (mo : Model) : Model :=
  with_mmap_replacement (Z_to_bv 64 flags) aw nw (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) aw nw) mo).

(** GRANT: contained in a map, outside the reservations, within budget: the spec admits the commit *)
Lemma fixed_rw_grant : forall mo,
  mmap_fixed_rw_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  a + nZ <= alloc_top (m_vmmaps mo) -> 0 < a ->
  region_free (vm_reserved (m_vmmaps mo)) aw nw && map_contains (vm_maps (m_vmmaps mo)) aw nw = true ->
  mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo aw nw = true ->
  errno_ret_in mmap_errnos aw = false ->
  check_mmap aw lenw (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 (-1)) (Z_to_bv 64 0)
    (mkEffectU aw [] [(aw, nw)] [] [] []) mo = CheckOk (fixed_rw_post mo) [].
Proof.
  intros mo Hshape Htop Hpos Hreg Hbud HEaw. destruct frw_len_facts as (L0 & L1 & La).
  destruct (frw_shape_pre Hshape) as (G1 & G2 & G3 & G4 & G5).
  unfold check_mmap. fold lenw. rewrite G1, G2, L0, G3, G4, G5, Hshape. cbv iota beta zeta.
  rewrite frw_gate_wrap, frw_gate_align, L1.
  fold aw. rewrite La.
  replace (a + nZ <=? alloc_top (m_vmmaps mo)) with true by (symmetry; apply Z.leb_le; lia).
  replace (0 <? a) with true by (symmetry; apply Z.ltb_lt; lia).
  cbn [negb]. cbv iota. fold nZ nw. rewrite Hreg, HEaw, bv_eqb_refl, listNN_eqb_refl_fo, Hbud. reflexivity.
Qed.

(** every answer of the contained rw MAP_FIXED, within budget, is the commit at [a] *)
Lemma nstep_mmap_fixed_rw_ok : forall mo rsp mo' evs,
  mmap_fixed_rw_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  region_free (vm_reserved (m_vmmaps mo)) aw nw && map_contains (vm_maps (m_vmmaps mo)) aw nw = true ->
  mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo aw nw = true ->
  nstep (NMmap a len prot flags) mo rsp mo' evs ->
  eff_ret rsp = aw /\ mo' = fixed_rw_post mo /\ evs = [].
Proof.
  intros mo rsp mo' evs Hshape Hreg Hbud H. destruct frw_len_facts as (L0 & L1 & La).
  destruct (frw_shape_pre Hshape) as (G1 & G2 & G3 & G4 & G5).
  pose proof H as Hst0.
  apply nstep_mmap_fwd04 in H. destruct H as [H _]. unfold check_mmap in H. fold lenw aw in H.  (*            u1, as        mm1 *)
  rewrite G1, G2, L0, G3, G4, G5, Hshape in H. cbv iota beta in H. cbv zeta in H.
  rewrite frw_gate_wrap in H.
  destruct (negb (bv_unsigned aw + page_round_up_Z (bv_unsigned lenw) <=? alloc_top (m_vmmaps mo))) eqn:Gt; [discriminate|].
  rewrite frw_gate_align in H.
  destruct (negb (0 <? bv_unsigned aw)) eqn:Gp; [discriminate|].
  apply negb_false_iff, Z.leb_le in Gt. rewrite L1, La in Gt.
  apply negb_false_iff, Z.ltb_lt in Gp. rewrite La in Gp.
  pose proof (mmap_len_bound len ltac:(lia)) as LB.
  assert (NOERR : errno_of aw = None) by (apply (errno_of_below_top aw (m_vmmaps mo) nZ); [subst nZ; lia| rewrite La; exact Gt]).
  assert (HEaw : errno_ret_in mmap_errnos aw = false).
  { unfold errno_ret_in, mmap_errnos. cbn [existsb]. rewrite bv_eqb_sym.
    rewrite (bv_eqb_errno_small ENOMEM aw NOERR) by (unfold ENOMEM; lia). reflexivity. }
  rewrite L1 in H. fold nZ nw in H. rewrite Hreg in H.
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret].
  destruct ws; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  case_errno_in_eqn H Herr.
  - exfalso. apply errno_ret_in_true in Herr as (e0 & He0 & ->). destruct He0 as [<- | []].
    apply (nstep_refusal_no_grant (NMmap a len prot flags) ifx mo _ _ _ (mkEffectU aw [] [(aw, nw)] [] [] []) (fixed_rw_post mo) []
             eq_refl Hst0 frw_ifx_off (frw_ifx_refusal_enomem mo)).
    + apply check_syscall_ok_iff. dispatch_pure check_syscall_mmap.   (*            u1: Lib/Nodes' form, as NodesMm04 *)
      exact (fixed_rw_grant mo Hshape ltac:(subst nZ; lia) ltac:(lia) Hreg Hbud HEaw).
    + rewrite frw_ifx_refusal_errno_in. exact HEaw.
  - destruct us; [|discriminate].
    destruct (bv_eqb r aw && listNN_eqb zs [(aw, nw)] && mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo aw nw) eqn:E;
      [|discriminate].
    apply andb_prop in E as [E _]. apply andb_prop in E as [E _]. apply bv_eqb_eq in E. subst r.
    injection H as <- <-. split; [reflexivity|]. split; reflexivity.
Qed.
End FixedRw.
