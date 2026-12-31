(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanNodeSem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its Require of Spec/RSim made one of ck/PATot and its Require of Spec/AsanTotalCore one of the ck copy, its comments reworded, and a comment on where it comes from. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanTotal.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its Require lines of Spec/AsanTotalCore and Spec/AsanNodeSem made
   ones of their ck copies, its comments reworded, and a comment on where it comes from; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused
   section variables on 71 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanFree.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its Require lines of Spec/AsanTotalCore, Spec/AsanNodeSem and
   Spec/AsanTotal made ones of their ck copies, and a comment on where it comes from; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused
   section variables on 26 section lemmas; one copy each of round_up64 and round_dn64 (from
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAD_handoff0.v) moved here; the other copies are deleted. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 10
   comments are reworded in the modules AsanNodeSem (5), AsanTotal (4), AsanFree (1); 1 comment is removed in the module
   AsanTotal; a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order of
   the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/AsanNodeSem.v,
   sha256 7e5f083f6b350a3dc062b0bc8ba2eb210ff0b258a476762b383075e816f1f8bd;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/AsanTotal.v,
   sha256 0fb425104db53a148e2e50967f28c6c47507aca56c91a7a359aabc5534cbd5ac;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/AsanFree.v,
   sha256 f2fb550a93a1e11c4a5f91136c78e0f3d9b1b46eb3a01c49e653d50d6b3bd710. *)
(* 3 modules, each named after the file that it was; other files name them ModelSafety_Progress.<module>. What they
   hold:
   - that malloc of the ASan allocator's model, from a state that meets its invariant and has room left, ends with a
     new block and keeps the invariant: AsanTotal;
   - that free of the ASan allocator's model, from a state that meets its invariant and has room left, ends and keeps
     the invariant: AsanFree;
   - what mmap and munmap answer to the ASan allocator's model when the kernel has room: AsanNodeSem. *)
From Stdlib Require ZArith.ZArith Lists.List Bool.Bool micromega.Lia NArith.NArith Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.Fs LinuxProcessSem.State
  LinuxProcessSem.Specs LinuxProcessSem.Sys.Mm.Mmap LinuxProcessSem.Checks.ExecutableSpecs LinuxProcessSem.Run
  LinuxProcessSem.Checks.Placement.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04 Require Mmap Mprotect.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require NodesA AcctCore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl AsanEmbed
  Monad AsanProgDeps AsanInv AsanCtrlProps SizeHist Gap AsanModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PATot AsanTotalCore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BackingAlgebra.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module AsanNodeSem.
(* AsanNodeSem: what the memory nodes (mmap, munmap) of the ASan allocator answer under [nstepA].  [aok] says when a
   node is allowed and [apost] what it answers then; [asan_node_sound] is [node_sound] of ck/AsanTotalCore for them, and
   [atotal_STOT_asan] the step from total trees to silent and total computations. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04.Mmap
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04.Mprotect.
Import LinuxProcessSemantics.LinuxProcessSem.Run.
Import FOCore.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import NodesA.
Import STree AsanCtrl AsanEmbed OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import PATot.
Import AsanProgDeps.
Import AsanTotalCore.
Import AsanInv.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* linux-process-semantics' own mmap placement and munmap, by full name *)
Module LMm := LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Module LPl := LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.

Lemma mmap_len_eq : forall len, 0 <= len < 2^63 -> page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) = mmap_len len.
Proof. intros. unfold mmap_len. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma mmap_len_bounds : forall l, 0 < l -> l <= mmap_len l < l + 4096.
Proof. intros. unfold mmap_len, page_round_up_Z, page_size. pose proof (Z.div_mod (l + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (l + 4096 - 1) 4096 ltac:(lia)). lia. Qed.

Section NodeSem.
Variable atop : Z.
Hypothesis Hatop : atop_ok atop.

Let atop_lt : atop < 2^47.
Proof. destruct Hatop as [_ H]. unfold ATOP_MAX in H. lia. Qed.

Let G_off : negb (mmap_off_aligned_b (Z_to_bv 64 0)) = false. Proof. reflexivity. Qed.
Let G_anon : forall flags, (flags = F_ANON \/ flags = F_FIXED \/ flags = F_FIXNORES) -> negb (mmap_anon_b (Z_to_bv 64 flags)) = false.
Proof. intros flags [-> |[-> | ->]]; reflexivity. Qed.

(* The mmap arm of the filtered node relation: its family is off, and its refusals are the errnos. *)
Lemma family_off_pure_mmap : forall l, injected_family_off alloc_forced_cfg (pure_input 222 l) = true.
Proof. intros l. reflexivity. Qed.

Lemma refusal_b_pure_mmap : forall l m r, refusal_b (pure_input 222 l) m r = errno_ret_in mmap_errnos r.
Proof. intros l m r. reflexivity. Qed.

Lemma asem_spurious_of_witness : forall i m eff eff0 m0 evs0,
  injected_family_off alloc_forced_cfg i = true ->
  refusal_b i m (eff_ret eff) = true ->
  syscall_spec i m (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok eff0 m0 evs0) -> refusal_b i m (eff_ret eff0) = false ->
  spurious_refusal_cfg alloc_forced_cfg i m eff.
Proof.
  intros i m eff eff0 m0 evs0 Hoff Hr Hs Hn.
  split; [exact Hoff | split; [exact Hr | exists eff0, m0, evs0; split; assumption]].
Qed.

(* the window the grant's gap lies in. The anonymous grant is at Linux's placement (LPl.linux_place_is behind
   place_declined_b); a NULL hint never declines (Lib/Nodes place_declined_b_null), and a gap in the bottom-up
   window [task_unmapped_base, alloc_top) is a placement (LPl.linux_place_exists, its right disjunct). The ASan
   model's gaps lie at or above Spec/Gap's FLOOR, far above task_unmapped_base, so the producer meets it
   (AsanTotal.INV_grant_aok). *)
Definition grant_window (mo : Model) (nZ : Z) : Prop :=
  exists g, LMm.gap_fits (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) LMm.task_unmapped_base
              (alloc_top (m_vmmaps mo)) nZ g.

(* The anonymous grant as a filtered step, and not an errno. *)
Lemma grant_step : forall len mo,
  0 < len <= 2^40 -> alloc_top (m_vmmaps mo) = atop ->
  vm_backing_used mo + mmap_len len <= vm_limit (m_vmmaps mo) ->
  Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true ->
  grant_window mo (mmap_len len) ->
  exists a mo', nstepA (NMmap 0 len PROT_RW F_ANON) mo (mkEffectU a [] [(a, Z_to_bv 64 (mmap_len len))] [] [] []) mo' []
    /\ errno_ret_in mmap_errnos a = false.
Proof.
  intros len mo Hlen Htop Hbud Hgap Hwin.
  pose proof (mmap_len_bounds len ltac:(lia)) as ML.
  assert (HnPos : 0 < mmap_len len) by lia.
  assert (HnAl : mmap_len len mod page_size = 0) by (unfold mmap_len; apply LPl.page_round_up_Z_aligned).
  destruct (LPl.linux_place_exists (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) HnPos HnAl
              ltac:(destruct Hwin as [g Hg]; exists g; right; exact Hg)) as [p Hp].
  destruct (LPl.linux_place_admissible _ _ _ _ _ HnPos HnAl Hp) as (B1 & B2 & B3 & B4).
  pose proof atop_lt as AL.
  assert (Up : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
  set (a := Z_to_bv 64 p).
  assert (A4 : LPl.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) a = true)
    by (apply LPl.linux_place_is_iff; [exact HnPos| exact HnAl| unfold a; rewrite Up; exact Hp]).
  assert (Ea : errno_ret_in mmap_errnos a = false).
  { apply errno_ret_in_below; [reflexivity|]. unfold a. rewrite Up. unfold two_pow_64. lia. }
  eexists a, _. split; [| exact Ea].
  apply nstepA_mmap_iff. split.
  2:{ apply spurious_refusal_not_refusal. rewrite refusal_b_pure_mmap. exact Ea. }
  unfold check_mmap.
  rewrite G_off, (G_anon F_ANON ltac:(auto)).
  rewrite w_is0_lit by lia. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  change (mmap_modeled_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 F_ANON) (Z_to_bv 64 0)) with true.
  cbv iota beta. rewrite mmap_len_eq by lia.
  rewrite (place_declined_b_null _ _ _). cbv iota beta zeta.
  rewrite Ea, A4.
  unfold mmap_noreserve_backed_ok. change (mmap_noreserve_b (Z_to_bv 64 F_ANON)) with false. cbv iota. rewrite (proj2 (Z.leb_le _ _) Hbud).
  cbn [andb]. rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma grant_answers : forall len mo rsp mo' evs,
  0 < len <= 2^40 -> alloc_top (m_vmmaps mo) = atop ->
  vm_backing_used mo + mmap_len len <= vm_limit (m_vmmaps mo) ->
  Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true ->
  grant_window mo (mmap_len len) ->
  nstepA (NMmap 0 len PROT_RW F_ANON) mo rsp mo' evs ->
  evs = [] /\ exists z, adec_mmap atop len PROT_RW rsp = Some z
   /\ z mod 4096 = 0 /\ 0 < z /\ z + mmap_len len <= atop
   /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 z) (Z_to_bv 64 (mmap_len len)) = true
   /\ mo' = grant_model mo z (mmap_len len).
Proof.
  intros len mo rsp mo' evs Hlen Htop Hbud Hgap Hwin Hst.
  pose proof (mmap_len_bounds len ltac:(lia)) as ML.
  assert (HnPos : 0 < mmap_len len) by lia.
  assert (HnAl : mmap_len len mod page_size = 0) by (unfold mmap_len; apply LPl.page_round_up_Z_aligned).
  apply -> nstepA_mmap_iff in Hst. destruct Hst as [Hst Hns]. unfold check_mmap in Hst.
  rewrite G_off, (G_anon F_ANON ltac:(auto)) in Hst.
  rewrite w_is0_lit in Hst by lia. replace (len =? 0) with false in Hst by (symmetry; apply Z.eqb_neq; lia).
  change (mmap_modeled_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 F_ANON) (Z_to_bv 64 0)) with true in Hst.
  cbv iota beta in Hst. rewrite mmap_len_eq in Hst by lia.
  rewrite (place_declined_b_null _ _ _) in Hst. cbv iota beta zeta in Hst.
  assert (Er : errno_ret_in mmap_errnos (eff_ret rsp) = false).
  { destruct (errno_ret_in mmap_errnos (eff_ret rsp)) eqn:Er; [|reflexivity]. exfalso. apply Hns.
    destruct (grant_step len mo Hlen Htop Hbud Hgap Hwin) as (a0 & mo0 & Hs0 & Ea0).
    cbn [nstepA node_input] in Hs0. destruct Hs0 as (_ & Hs0 & _).
    apply (asem_spurious_of_witness _ _ _ _ _ _ (family_off_pure_mmap _) (eq_trans (refusal_b_pure_mmap _ _ _) Er) Hs0).
    rewrite refusal_b_pure_mmap. exact Ea0. }
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in Er. cbn [eff_ret] in Hst. rewrite Er in Hst.
  destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
  destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
  cbv zeta in Hst.
  match type of Hst with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
  injection Hst as <- <-. split; [reflexivity|].
  apply andb_prop in E as [E Hzs]. apply andb_prop in E as [Hpl Hb].
  destruct (LPl.linux_place_is_admissible _ _ _ _ _ HnPos HnAl Hpl) as (Hal & Hpos & Htp & Hrf).
  apply listNN_eqb_eq in Hzs.
  rewrite Htop in Htp. unfold page_size in Hal.
  subst zs. exists (bv_unsigned r).
  assert (Hr : Z_to_bv 64 (bv_unsigned r) = r) by apply Z_to_bv_bv_unsigned.
  rewrite Hr. split.
  - unfold adec_mmap. change (PROT_RW =? 0) with false. cbv iota. unfold dec_mmap.
    rewrite !bv_eqb_refl.
    replace (mmap_addr_ok atop len [] (bv_unsigned r)) with true; [reflexivity|].
    symmetry. unfold mmap_addr_ok. cbn [avoids forallb]. unfold page_size. rewrite Hal, (proj2 (Z.ltb_lt _ _) Hpos), (proj2 (Z.leb_le _ _) Htp). reflexivity.
  - split; [exact Hal|]. split; [exact Hpos|]. split; [exact Htp|]. split; [exact Hrf|].
    unfold grant_model, with_mmap_backing. change (mmap_noreserve_b (Z_to_bv 64 F_ANON)) with false. cbv iota.
    rewrite Hr. reflexivity.
Qed.

Lemma grant_exists : forall len mo,
  0 < len <= 2^40 -> alloc_top (m_vmmaps mo) = atop ->
  vm_backing_used mo + mmap_len len <= vm_limit (m_vmmaps mo) ->
  Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true ->
  grant_window mo (mmap_len len) ->
  exists rsp mo' evs, nstepA (NMmap 0 len PROT_RW F_ANON) mo rsp mo' evs.
Proof.
  intros len mo Hlen Htop Hbud Hgap Hwin.
  destruct (grant_step len mo Hlen Htop Hbud Hgap Hwin) as (a & mo' & Hs & _). eauto.
Qed.

Lemma fixed_shape : forall flags, (flags = F_FIXED \/ flags = F_FIXNORES) ->
  mmap_modeled_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false
  /\ mmap_noaccess_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false
  /\ mmap_fixed_noaccess_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false
  /\ mmap_fixed_rw_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true.
Proof. intros flags [-> | ->]; repeat split; reflexivity. Qed.

(* The fixed-in grant as a filtered step, and not an errno. *)
Lemma fixed_step : forall addr len flags mo,
  (flags = F_FIXED \/ flags = F_FIXNORES) -> 0 < len <= 2^40 -> 0 < addr -> addr mod 4096 = 0 ->
  alloc_top (m_vmmaps mo) = atop -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo (Z_to_bv 64 addr) n = true ->
  exists mo', nstepA (NMmap addr len PROT_RW flags) mo (mkEffectU (Z_to_bv 64 addr) [] [(Z_to_bv 64 addr, n)] [] [] []) mo' []
    /\ errno_ret_in mmap_errnos (Z_to_bv 64 addr) = false.
Proof.
  intros addr len flags mo Hfl Hlen Ha Hal Htop Hce n Hrf Hmc Hbud.
  assert (Ea : errno_ret_in mmap_errnos (Z_to_bv 64 addr) = false).
  { apply errno_ret_in_below; [reflexivity|]. pose proof atop_lt. pose proof (mmap_len_bounds len ltac:(lia)).
    rewrite (unsigned_lit addr) by lia. unfold two_pow_64. lia. }
  eexists _. split; [| exact Ea].
  apply nstepA_mmap_iff. split.
  2:{ apply spurious_refusal_not_refusal. rewrite refusal_b_pure_mmap. exact Ea. }
  unfold check_mmap.
  rewrite G_off, (G_anon flags ltac:(tauto)).
  rewrite w_is0_lit by lia. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (fixed_shape flags Hfl) as (S1 & S2 & S3 & S4). rewrite S1, S2, S3, S4. cbv iota beta.
  rewrite mmap_len_eq by lia. pose proof (mmap_len_bounds len ltac:(lia)) as ML. rewrite (unsigned_lit addr) by lia.
  cbv zeta.
  replace (two_pow_64 <=? addr + mmap_len len) with false by (symmetry; apply Z.leb_gt; unfold two_pow_64; lia).
  rewrite Htop, (proj2 (Z.leb_le _ _) Hce). unfold page_size. rewrite Hal. rewrite (proj2 (Z.ltb_lt _ _) Ha).
  cbn [negb Z.eqb]. fold n. rewrite Hrf, Hmc. cbn [andb].
  rewrite Ea. cbv iota. rewrite !bv_eqb_refl, (proj2 (listNN_eqb_eq _ _) eq_refl), Hbud. reflexivity.
Qed.

Lemma fixed_answers : forall addr len flags mo rsp mo' evs,
  (flags = F_FIXED \/ flags = F_FIXNORES) -> 0 < len <= 2^40 -> 0 < addr -> addr mod 4096 = 0 ->
  alloc_top (m_vmmaps mo) = atop -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo (Z_to_bv 64 addr) n = true ->
  nstepA (NMmap addr len PROT_RW flags) mo rsp mo' evs ->
  evs = [] /\ adec_mmap atop len PROT_RW rsp = Some addr
  /\ mo' = with_mmap_replacement (Z_to_bv 64 flags) (Z_to_bv 64 addr) n (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) (Z_to_bv 64 addr) n) mo).
Proof.
  intros addr len flags mo rsp mo' evs Hfl Hlen Ha Hal Htop Hce n Hrf Hmc Hbud Hst.
  apply -> nstepA_mmap_iff in Hst. destruct Hst as [Hst Hns]. unfold check_mmap in Hst.
  rewrite G_off, (G_anon flags ltac:(tauto)) in Hst.
  rewrite w_is0_lit in Hst by lia. replace (len =? 0) with false in Hst by (symmetry; apply Z.eqb_neq; lia).
  destruct (fixed_shape flags Hfl) as (S1 & S2 & S3 & S4). rewrite S1, S2, S3, S4 in Hst. cbv iota beta in Hst.
  rewrite mmap_len_eq in Hst by lia. pose proof (mmap_len_bounds len ltac:(lia)) as ML. rewrite (unsigned_lit addr) in Hst by lia.
  cbv zeta in Hst.
  replace (two_pow_64 <=? addr + mmap_len len) with false in Hst by (symmetry; apply Z.leb_gt; unfold two_pow_64; lia).
  rewrite Htop, (proj2 (Z.leb_le _ _) Hce) in Hst. unfold page_size in Hst. rewrite Hal in Hst. rewrite (proj2 (Z.ltb_lt _ _) Ha) in Hst.
  cbn [negb Z.eqb] in Hst. fold n in Hst. rewrite Hrf, Hmc in Hst. cbn [andb] in Hst.
  assert (Er : errno_ret_in mmap_errnos (eff_ret rsp) = false).
  { destruct (errno_ret_in mmap_errnos (eff_ret rsp)) eqn:Er; [|reflexivity]. exfalso. apply Hns.
    destruct (fixed_step addr len flags mo Hfl Hlen Ha Hal Htop Hce Hrf Hmc Hbud) as (mo0 & Hs0 & Ea0).
    cbn [nstepA node_input] in Hs0. destruct Hs0 as (_ & Hs0 & _).
    apply (asem_spurious_of_witness _ _ _ _ _ _ (family_off_pure_mmap _) (eq_trans (refusal_b_pure_mmap _ _ _) Er) Hs0).
    rewrite refusal_b_pure_mmap. exact Ea0. }
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in Er. cbn [eff_ret] in Hst. rewrite Er in Hst.
  destruct ws; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct us; [|discriminate].
  match type of Hst with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
  injection Hst as <- <-. split; [reflexivity|].
  apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. apply bv_eqb_eq in E1. apply listNN_eqb_eq in E2. subst r zs.
  split; [|reflexivity].
  unfold adec_mmap. change (PROT_RW =? 0) with false. cbv iota. unfold dec_mmap. fold n. rewrite !bv_eqb_refl.
  rewrite unsigned_lit by lia.
  replace (mmap_addr_ok atop len [] addr) with true; [reflexivity|].
  symmetry. unfold mmap_addr_ok. cbn [avoids forallb]. unfold page_size. rewrite Hal, (proj2 (Z.ltb_lt _ _) Ha), (proj2 (Z.leb_le _ _) Hce). reflexivity.
Qed.

Lemma fixed_exists : forall addr len flags mo,
  (flags = F_FIXED \/ flags = F_FIXNORES) -> 0 < len <= 2^40 -> 0 < addr -> addr mod 4096 = 0 ->
  alloc_top (m_vmmaps mo) = atop -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo (Z_to_bv 64 addr) n = true ->
  exists rsp mo' evs, nstepA (NMmap addr len PROT_RW flags) mo rsp mo' evs.
Proof.
  intros addr len flags mo Hfl Hlen Ha Hal Htop Hce n Hrf Hmc Hbud.
  destruct (fixed_step addr len flags mo Hfl Hlen Ha Hal Htop Hce Hrf Hmc Hbud) as (mo' & Hs & _). eauto.
Qed.

(* linux-process-semantics' munmap. (1) Its check answers an errno (the ENOMEM arm) before the kept arm,
   and under alloc_forced_cfg that errno is a spurious refusal whenever the 0-return exact unmap is admitted, so
   the node's own refusal filter rules it out (as the mmap grant's). (2) Its kept arm rebuilds vm_maps with
   maps_subtract over the request (Sys/Mm/Mmap mmap_fixed_destroyed_next), where AsanInv.munmap_model names
   map_remove; the two agree on a separated ledger of nonempty entries (Lib/Decode.dec_maps_subtract_remove), which
   is exactly AsanInv.AMI's own seps and Forall (entry_ok ATOP) conjuncts: aok's AMunmap arm carries those two
   (linux-process-semantics' munmap needs them; see the anm_ lemmas below). *)
Lemma refusal_b_pure_munmap : forall l m r, refusal_b (pure_input 215 l) m r = errno_ret_in munmap_errnos r.
Proof. intros l m r. reflexivity. Qed.

Lemma family_off_pure_munmap : forall l, injected_family_off alloc_forced_cfg (pure_input 215 l) = true.
Proof. intros l. reflexivity. Qed.

Lemma munmap_errno_zero : errno_ret_in munmap_errnos (Z_to_bv 64 0) = false.
Proof. vm_compute. reflexivity. Qed.

(* The exact unmap as a filtered step, with return 0. *)
Lemma munmap_step0 : forall addr len mo,
  0 < len <= 2^40 -> 0 <= addr -> addr mod 4096 = 0 -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  exists mo', nstepA (NMunmap addr len) mo (mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 addr, n)] [] []) mo' [].
Proof.
  intros addr len mo Hlen Ha Hal Hce n Hmh.
  pose proof (mmap_len_bounds len ltac:(lia)) as ML. pose proof TASK_SIZE_val as TS.
  eexists. cbn [nstepA]. apply nstep_munmap_iff. split.
  2:{ apply spurious_refusal_not_refusal. rewrite refusal_b_pure_munmap. exact munmap_errno_zero. }
  unfold check_munmap.
  rewrite (unsigned_lit addr) by lia. unfold page_size. rewrite Hal.
  rewrite w_is0_lit by lia. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb Z.eqb].
  rewrite mmap_len_eq by lia. cbv zeta.
  replace (TASK_SIZE <? addr + mmap_len len) with false by (symmetry; apply Z.ltb_ge; lia).
  fold n. rewrite Hmh. rewrite ?munmap_errno_zero. cbv iota beta.
  rewrite w_is0_lit by lia. cbn [Z.eqb]. rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma anm_seps_In2 : forall l x y, seps l -> In x l -> In y l -> x <> y -> wsep x y.
Proof.
  intros l x y Hs. induction Hs as [|p l HF Hs IH]; intros Hx Hy Hne; [destruct Hx|].
  rewrite Forall_forall in HF. destruct Hx as [<-|Hx], Hy as [<-|Hy].
  - congruence.
  - apply HF. exact Hy.
  - apply wsep_sym. apply HF. exact Hx.
  - apply IH; assumption.
Qed.

Lemma anm_maps_subtract_remove_seps : forall l (a n : word),
  seps l -> Forall (entry_ok atop) l -> map_has l a n = true ->
  maps_subtract l (bv_unsigned a) (bv_unsigned a + bv_unsigned n) = map_remove l a.
Proof.
  intros l a n Hs Hent Hmh.
  assert (Hin : In (a, n) l).
  { unfold map_has in Hmh. apply existsb_exists in Hmh as ([b0 s0] & Hin0 & He0).
    cbn [fst snd] in He0. apply andb_true_iff in He0 as [H1 H2].
    apply bv_eqb_eq in H1. apply bv_eqb_eq in H2. subst. exact Hin0. }
  assert (Hpos : forall p, In p l -> 0 < bv_unsigned (snd p)).
  { intros p Hp. destruct (proj1 (Forall_forall _ _) Hent p Hp) as (Hp1 & _ & _ & _). exact Hp1. }
  pose proof (Hpos (a, n) Hin) as Hnp. cbn [snd] in Hnp.
  apply (dec_maps_subtract_remove l a n Hnp).
  intros e He Hne. split; [| exact (Hpos e He)].
  pose proof (anm_seps_In2 l e (a, n) Hs He Hin Hne) as W.
  unfold wsep in W. cbn [fst snd] in W. exact W.
Qed.

Lemma munmap_answers : forall addr len mo rsp mo' evs,
  0 < len <= 2^40 -> 0 <= addr -> addr mod 4096 = 0 -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  seps (vm_maps (m_vmmaps mo)) ->
  Forall (entry_ok atop) (vm_maps (m_vmmaps mo)) ->
  nstepA (NMunmap addr len) mo rsp mo' evs ->
  evs = [] /\ adec_munmap addr len rsp = Some 0
  /\ mo' = munmap_model mo addr (mmap_len len).
Proof.
  intros addr len mo rsp mo' evs Hlen Ha Hal Hce n Hmh Hsep Hent Hst.
  destruct (munmap_step0 addr len mo Hlen Ha Hal Hce Hmh) as (mo0 & Hs0).
  pose proof (mmap_len_bounds len ltac:(lia)) as ML. pose proof TASK_SIZE_val as TS.
  cbn [nstepA] in Hst. apply -> nstep_munmap_iff in Hst. destruct Hst as [Hst Hns]. unfold check_munmap in Hst.
  rewrite (unsigned_lit addr) in Hst by lia. unfold page_size in Hst. rewrite Hal in Hst.
  rewrite w_is0_lit in Hst by lia. replace (len =? 0) with false in Hst by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb Z.eqb] in Hst.
  rewrite mmap_len_eq in Hst by lia. cbv zeta in Hst.
  replace (TASK_SIZE <? addr + mmap_len len) with false in Hst by (symmetry; apply Z.ltb_ge; lia).
  fold n in Hst. rewrite Hmh in Hst.
  assert (Er : errno_ret_in munmap_errnos (eff_ret rsp) = false).
  { destruct (errno_ret_in munmap_errnos (eff_ret rsp)) eqn:Er; [|reflexivity]. exfalso. apply Hns.
    cbn [nstepA nstep node_input] in Hs0. destruct Hs0 as (_ & Hs0 & _).
    apply (asem_spurious_of_witness _ _ _ _ _ _ (family_off_pure_munmap _) (eq_trans (refusal_b_pure_munmap _ _ _) Er) Hs0).
    rewrite refusal_b_pure_munmap. exact munmap_errno_zero. }
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in Er. rewrite Er in Hst. cbv iota beta in Hst.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  match type of Hst with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
  injection Hst as <- <-. split; [reflexivity|].
  apply andb_prop in E as [E1 E2]. unfold w_is0 in E1. apply bv_eqb_eq in E1. apply listNN_eqb_eq in E2. subst r us.
  split.
  - unfold adec_munmap, dec_munmap. rewrite (unsigned_lit 0) by lia. cbn [Z.eqb]. fold n. rewrite !bv_eqb_refl. reflexivity.
  - unfold munmap_model, mmap_fixed_destroyed_next.
    rewrite (anm_maps_subtract_remove_seps (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n Hsep Hent Hmh).
    fold n. subst n. rewrite (unsigned_lit (mmap_len len)) by lia.
    rewrite (unsigned_lit addr) by lia. reflexivity.
Qed.

Lemma munmap_exists : forall addr len mo,
  0 < len <= 2^40 -> 0 <= addr -> addr mod 4096 = 0 -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  exists rsp mo' evs, nstepA (NMunmap addr len) mo rsp mo' evs.
Proof.
  intros addr len mo Hlen Ha Hal Hce n Hmh.
  destruct (munmap_step0 addr len mo Hlen Ha Hal Hce Hmh) as (mo' & Hs). eauto.
Qed.


Definition aok (e : aev) (mo : Model) : Prop :=
  match e with
  | AMmap addr len prot flags =>
      prot = PROT_RW /\ 0 < len <= 2^40 /\ alloc_top (m_vmmaps mo) = atop /\
      if addr =? 0 then
        flags = F_ANON /\ vm_backing_used mo + mmap_len len <= vm_limit (m_vmmaps mo)
        /\ Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true
        (* the bottom-up window of linux-process-semantics' Linux placement *)
        /\ grant_window mo (mmap_len len)
      else
        (flags = F_FIXED \/ flags = F_FIXNORES) /\ 0 < addr /\ addr mod 4096 = 0 /\ addr + mmap_len len <= atop
        /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)) = true
        /\ map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)) = true
        /\ mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)) = true
  | AMunmap addr len =>
      0 < len <= 2^40 /\ 0 <= addr /\ addr mod 4096 = 0 /\ addr + mmap_len len <= atop
      /\ map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)) = true
      (* AMI's own two conjuncts, for linux-process-semantics' maps_subtract rebuild *)
      /\ seps (vm_maps (m_vmmaps mo))
      /\ Forall (entry_ok atop) (vm_maps (m_vmmaps mo))
  | _ => False
  end.

Definition apost (e : aev) (mo : Model) (z : Z) (mo' : Model) : Prop :=
  match e with
  | AMmap addr len prot flags =>
      if addr =? 0 then
        z mod 4096 = 0 /\ 0 < z /\ z + mmap_len len <= atop
        /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 z) (Z_to_bv 64 (mmap_len len)) = true
        /\ mo' = grant_model mo z (mmap_len len)
      else z = addr /\ mo' = fixed_model mo flags addr (mmap_len len)
  | AMunmap addr len => z = 0 /\ mo' = munmap_model mo addr (mmap_len len)
  | _ => False
  end.

Theorem asan_node_sound : node_sound atop nstepA aok apost.
Proof.
  intros e mo Hok. destruct e as [t|b|addr len prot flags|addr len|a l p|w]; try (destruct Hok; fail); try contradiction.
  -
    cbn [aok] in Hok. destruct Hok as (-> & Hlen & Htop & Hc).
    exists (NMmap addr len PROT_RW flags), (adec_mmap atop len PROT_RW). split; [reflexivity|].
    destruct (Z.eqb_spec addr 0) as [->|Hnz].
    + destruct Hc as (-> & Hbud & Hgap & Hwin). split; [|split].
      * intros rsp mo' evs Hst. destruct (grant_answers len mo rsp mo' evs Hlen Htop Hbud Hgap Hwin Hst) as (-> & z & Hd & H1 & H2 & H3 & H4 & ->).
        split; [reflexivity|]. exists z. split; [exact Hd|]. cbn [apost]. rewrite Z.eqb_refl. repeat split; auto.
      * apply grant_exists; auto.
      * intros code mo' Hx. exact Hx.
    + destruct Hc as (Hfl & Ha & Hal & Hce & Hrf & Hmc & Hbud). split; [|split].
      * intros rsp mo' evs Hst. destruct (fixed_answers addr len flags mo rsp mo' evs Hfl Hlen Ha Hal Htop Hce Hrf Hmc Hbud Hst) as (-> & Hd & ->).
        split; [reflexivity|]. exists addr. split; [exact Hd|]. cbn [apost]. replace (addr =? 0) with false by (symmetry; apply Z.eqb_neq; lia). split; reflexivity.
      * apply (fixed_exists addr len flags mo); auto.
      * intros code mo' Hx. exact Hx.
  -
    cbn [aok] in Hok. destruct Hok as (Hlen & Ha & Hal & Hce & Hmh & Hsep & Hent).
    exists (NMunmap addr len), (adec_munmap addr len). split; [reflexivity|]. split; [|split].
    + intros rsp mo' evs Hst. destruct (munmap_answers addr len mo rsp mo' evs Hlen Ha Hal Hce Hmh Hsep Hent Hst) as (-> & Hd & ->).
      split; [reflexivity|]. exists 0. split; [exact Hd|]. cbn [apost]. split; reflexivity.
    + apply (munmap_exists addr len mo); auto.
    + intros code mo' Hx. exact Hx.
Qed.

Corollary atotal_STOT_asan : forall {R} (t : AM R) (s : APS) mo (Post : R -> Model -> Prop),
  aps_atop s = atop ->
  atotal aok apost t mo Post ->
  STOT (St:=APS) nstepA (fun R0 => texit (R:=R0) nstepA nexit) (alift t s) mo (fun r s' mo' => s' = s /\ Post r mo').
Proof. intros. apply (atotal_STOT atop nstepA aok apost asan_node_sound); assumption. Qed.
End NodeSem.
End AsanNodeSem.

Module AsanTotal.
(* AsanTotal: malloc of the ASan allocator is total.  [amalloc_core]: from a state in which the invariant [INV]
   holds, with room in the budgets, every answer of the memory nodes gives a new block of the asked size and the
   invariant again ([malloc_post]). *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04.Mmap
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO.P04.Mprotect.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import AcctCore.
Import BackingAlgebra.
Import STree AsanCtrl AsanCtrlProps SizeHist Gap AsanInv AsanModel.AsanBudget.
Import AsanTotalCore AsanNodeSem.
Import AsanModel.AsanPlace.
Import AsanModel.AsanVol.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* Spec/Gap's walk, keeping the base it finds. The anonymous grant is at Linux's placement, which a free gap in the
   bottom-up window [task_unmapped_base, alloc_top) admits (Checks/Placement.linux_place_exists, its right disjunct);
   Gap's walk finds a free gap at or above FLOOR and below CEIL, so the window holds (FLOOR > task_unmapped_base,
   CEIL <= alloc_top). The walk below is Gap's walk_step / walk with the region_free arm returned as the base
   itself. *)
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section WalkW.
Variable h : VmMaps.
Variable nZ : Z.
Let maps := vm_reserved h ++ vm_maps h.
Hypothesis HnZ : 0 < nZ.

Lemma walkw_step : forall c,
  c mod 4096 = 0 -> FLOOR <= c -> c + nZ + pot nZ c maps <= CEIL ->
  region_free maps (Z_to_bv 64 c) (Z_to_bv 64 nZ) = true
  \/ (exists e, In e maps /\ above c e = true /\ glo e < c + nZ).
Proof using h nZ HnZ. ltac2:(PinC.pin_clear [@h; @nZ; @HnZ; @maps]).
  intros c Hal Hfl Hinv. pose proof FLOOR_val as FV. pose proof CEIL_val as CV.
  assert (Hpot : 0 <= pot nZ c maps) by (unfold pot; pose proof (sum_sz_nonneg (List.filter (above c) maps)); nia).
  assert (Hc64 : 0 <= c < 2^64) by (unfold FLOOR, CEIL in *; lia).
  assert (HnZ64 : 0 <= nZ < 2^64) by (unfold FLOOR, CEIL in *; lia).
  destruct (region_free maps (Z_to_bv 64 c) (Z_to_bv 64 nZ)) eqn:Hfree; [left; reflexivity|].
  right. destruct (region_free_false_inv _ _ _ Hfree) as (e & Hin & Hov). exists e.
  unfold iv_overlap in Hov. rewrite !unsigned_lit in Hov by assumption. apply andb_prop in Hov as [O1 O2].
  apply Z.ltb_lt in O1. apply Z.ltb_lt in O2.
  split; [exact Hin|]. split; [| unfold glo; lia].
  unfold above, in_band_b, ghi, glo, gsz. unfold CEIL, FLOOR in *.
  rewrite (proj2 (Z.ltb_lt (bv_unsigned (fst e)) _)) by lia.
  rewrite (proj2 (Z.ltb_lt 0x2aaaaaaab000 _)) by lia.
  rewrite (proj2 (Z.ltb_lt c _)) by lia. reflexivity.
Qed.

Lemma walkw : forall k c,
  (length (List.filter (above c) maps) <= k)%nat ->
  c mod 4096 = 0 -> FLOOR <= c -> c + nZ + pot nZ c maps <= CEIL ->
  exists g, g mod 4096 = 0 /\ FLOOR <= g /\ g + nZ <= CEIL /\ region_free maps (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true.
Proof using h nZ HnZ. ltac2:(PinC.pin_clear [@h; @nZ; @HnZ; @maps]).
  induction k as [|k IH]; intros c Hk Hal Hfl Hinv;
    (assert (Hpot : 0 <= pot nZ c maps) by (unfold pot; pose proof (sum_sz_nonneg (List.filter (above c) maps)); nia)).
  - destruct (walkw_step c Hal Hfl Hinv) as [Hok|(e & Hin & Hab & Hlo)]; [exists c; repeat split; auto; lia|].
    exfalso. assert (HinF : In e (List.filter (above c) maps)) by (apply filter_In; auto).
    destruct (List.filter (above c) maps); [destruct HinF| cbn in Hk; lia].
  - destruct (walkw_step c Hal Hfl Hinv) as [Hok|(e & Hin & Hab & Hlo)]; [exists c; repeat split; auto; lia|].
    set (c' := page_round_up_Z (ghi e)).
    pose proof (page_round_up_Z_bounds (ghi e)) as [R1 R2]. fold c' in R1, R2.
    assert (Hhi : c < ghi e). { unfold above in Hab. apply andb_prop in Hab as [_ Hab]. apply Z.ltb_lt in Hab. exact Hab. }
    assert (Hcc : c <= c') by lia.
    destruct (filter_above_drop c c' maps e Hcc Hin Hab R1) as [D1 D2].
    apply (IH c').
    + lia.
    + apply page_round_up_Z_aligned'.
    + lia.
    + unfold pot in *. unfold ghi in *. pose proof (gsz_nonneg e).
      pose proof (sum_sz_nonneg (List.filter (above c') maps)). nia.
Qed.
End WalkW.

(* The grant's two gap facts at once: P04's first fit (vm_gap_available) and linux-process-semantics' placement window. *)
Lemma gap_window_intro_N : forall mo nZ N R T,
  0 < nZ <= R -> CEIL <= alloc_top (m_vmmaps mo) ->
  let maps := vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo) in
  Z.of_nat (length (List.filter in_band_b maps)) <= N ->
  live_bytes maps <= T ->
  (N + 1) * (R + 4095) + T <= CEIL - FLOOR ->
  Mmap.vm_gap_available (m_vmmaps mo) nZ = true /\ AsanNodeSem.grant_window mo nZ.
Proof.
  intros mo nZ N R T HnZ Htop maps HN HT HB. split.
  - exact (vm_gap_available_intro_N (m_vmmaps mo) nZ N R T HnZ Htop HN HT HB).
  - unfold AsanNodeSem.grant_window. fold maps.
    set (L := Z.of_nat (length (List.filter in_band_b maps))) in *.
    assert (M1 : (L + 1) * (nZ + 4095) <= (N + 1) * (nZ + 4095)) by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (M2 : (N + 1) * (nZ + 4095) <= (N + 1) * (R + 4095)) by (apply Z.mul_le_mono_nonneg_l; subst L; lia).
    assert (Hb : (L + 1) * (nZ + 4095) + live_bytes maps <= CEIL - FLOOR) by lia.
    assert (Hinv : FLOOR + nZ + pot nZ FLOOR maps <= CEIL).
    { unfold pot. rewrite <- sum_sz_live_bytes in Hb.
      assert (L1 : (length (List.filter (above FLOOR) maps) <= length (List.filter in_band_b maps))%nat).
      { unfold above. clear. induction maps as [|e l IH]; cbn; [lia|]. destruct (in_band_b e); cbn; [destruct (_ <? _); cbn; lia| lia]. }
      pose proof (sum_sz_filter_le (above FLOOR) maps). pose proof (sum_sz_nonneg maps).
      assert (M : Z.of_nat (length (List.filter (above FLOOR) maps)) * (nZ + 4095)
                  <= Z.of_nat (length (List.filter in_band_b maps)) * (nZ + 4095)) by (apply Z.mul_le_mono_nonneg_r; lia).
      subst L. lia. }
    destruct (walkw (m_vmmaps mo) nZ ltac:(lia) (length (List.filter (above FLOOR) maps)) FLOOR (le_n _) FLOOR_aligned
                (Z.le_refl _) Hinv) as (g & G1 & G2 & G3 & G4).
    assert (TUB : LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.task_unmapped_base = 0x2aaaaab000) by (vm_compute; reflexivity).
    exists g. unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.gap_fits. rewrite page_size_4096, TUB.
    rewrite FLOOR_val in G2. split; [exact G1|]. split; [lia|]. split; [lia| exact G4].
Qed.

Section WithResv.
Context {RESV : list (Z * Z)} {ATOP : Z}.
Local Notation INV := (AsanInv.INV RESV ATOP).
Local Notation AMI := (AsanInv.AMI RESV ATOP).
Local Notation AINV := (AsanInv.AINV ATOP).
Local Notation aok := (AsanNodeSem.aok ATOP).
Local Notation apost := (AsanNodeSem.apost ATOP).
Local Notation atot := (atotal aok apost).
Local Notation chunk_wf := (AsanInv.chunk_wf ATOP).

Lemma INV_atop : forall pc pb st mo, INV pc pb st mo -> atop_ok ATOP /\ alloc_top (m_vmmaps mo) = ATOP.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]). intros pc pb st mo [_ HM]. exact (AMI_atop _ _ _ HM). Qed.

Lemma region_free_sub : forall l (a n a' n' : Z),
  region_free l (Z_to_bv 64 a) (Z_to_bv 64 n) = true ->
  0 <= a -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> a + n < 2^64 ->
  region_free l (Z_to_bv 64 a') (Z_to_bv 64 n') = true.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|[b sz] l IH]; intros a n a' n' H Ha Haa Hn Hsub Htop; [reflexivity|].
  cbn [region_free] in H |- *. apply andb_prop in H as [H1 H2]. rewrite (IH _ _ _ _ H2 Ha Haa Hn Hsub Htop), andb_true_r.
  unfold iv_overlap in *. rewrite !unsigned_lit in H1 |- * by lia.
  apply negb_true_iff in H1. apply negb_true_iff. apply andb_false_iff in H1. apply andb_false_iff.
  destruct H1 as [H1|H1]; apply Z.ltb_ge in H1; [left|right]; apply Z.ltb_ge; lia.
Qed.

Definition same_but (c : Z) (st st' : astate) : Prop :=
  a_space_beg st' = a_space_beg st /\ a_ptr_array st' = a_ptr_array st /\ a_nres st' = a_nres st /\ a_nsec st' = a_nsec st
  /\ a_cinit st' = a_cinit st /\ a_live st' = a_live st /\ a_next st' = a_next st
  /\ a_qloc st' = a_qloc st /\ a_qloc_bytes st' = a_qloc_bytes st /\ a_qglob st' = a_qglob st /\ a_qglob_bytes st' = a_qglob_bytes st
  /\ (forall c', c' <> c -> get_cls st' c' = get_cls st c').

Lemma same_but_refl : forall c st, same_but c st st.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold same_but. repeat split; reflexivity. Qed.
Lemma same_but_put : forall c st r, same_but c st (put_cls c r st).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold same_but. repeat split; try reflexivity. intros c' Hc'. apply
  get_put_ne. congruence. Qed.
Lemma same_but_trans : forall c st1 st2 st3, same_but c st1 st2 -> same_but c st2 st3 -> same_but c st1 st3.
Proof using . ltac2:(PinC.pin_clear []).
  intros c st1 st2 st3 A B. unfold same_but in *.
  destruct A as (?&?&?&?&?&?&?&?&?&?&?&HA). destruct B as (?&?&?&?&?&?&?&?&?&?&?&HB).
  repeat split; try congruence. intros c' Hc'. rewrite HB, HA; auto.
Qed.

Definition CLSOK (pc : list achunk) (pb : list abatch) (st : astate) (c : Z) (r : aclass) : Prop :=
  0 <= c_allocated_user r /\ c_allocated_user r <= c_mapped_user r /\ c_mapped_user r <= K_FREEARR_OFF
  /\ c_mapped_user r - c_allocated_user r <= 2 * K_USER_MAP
  /\ c_mapped_user r mod K_USER_MAP = 0
  /\ 0 <= c_mapped_free_array r <= K_FREEARR_MAX /\ c_mapped_free_array r mod K_FREEARR_MAP = 0
  /\ 0 <= c_num_freed r /\ 0 <= c_count r <= max_count st c
  /\ c_allocated_user r = size_of_class c * (cntP c (all_chunks pc pb st) + nbatch c (qbatches pb st) + c_count r + c_num_freed r)
  /\ size_of_class c * (c_count r + c_num_freed r) <= UNUSED_MAX
  /\ c_mapped_free_array r <= K_FREEARR_MAP.

Lemma AINV_cls : forall pc pb st c, AINV pc pb st -> 1 <= c <= 31 -> CLSOK pc pb st c (get_cls st c).
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]). intros pc pb st c (H & _) Hc. exact (H c Hc). Qed.

Lemma AINV_put_cls : forall pc pb st c r, AINV pc pb st -> 1 <= c <= 31 -> CLSOK pc pb st c r -> AINV pc pb (put_cls c r st).
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pb st c r H Hc HR. unfold AINV in *. rewrite !all_chunks_put, !qbatches_put, !CH_put.
  destruct H as (HC & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). cbn [a_qloc_bytes a_qloc a_qglob_bytes a_qglob a_nsec a_nres a_live a_next a_space_beg a_ptr_array put_cls set_cls] in *.
  split; [| repeat (split; [assumption|]); assumption].
  intros c' Hc'. unfold cls_inv. rewrite max_count_put, all_chunks_put, qbatches_put.
  destruct (Z.eq_dec c' c) as [->|Hne].
  - rewrite get_put_eq. exact HR.
  - rewrite get_put_ne by congruence. exact (HC c' Hc').
Qed.

Lemma csum_bound : forall f st b, (forall c, 1 <= c <= 31 -> f (get_cls st c) <= b) -> csum f st <= 31 * b.
Proof using . ltac2:(PinC.pin_clear []).
  intros f st b H. unfold csum.
  assert (G : forall l, (forall c, In c l -> 1 <= c <= 31) -> fold_right (fun c acc => f (get_cls st c) + acc) 0 l <= zlen l * b).
  { induction l as [|c l IH]; intros Hl; unfold zlen in *; cbn [fold_right length]; [lia|]. rewrite Nat2Z.inj_succ.
    pose proof (H c (Hl c (or_introl eq_refl))). specialize (IH ltac:(intros; apply Hl; right; assumption)). lia. }
  specialize (G CLASSES ltac:(intros c Hc; apply In_CLASSES; exact Hc)). change (zlen CLASSES) with 31 in G. exact G.
Qed.
Lemma csum_nonneg : forall f st, (forall c, 1 <= c <= 31 -> 0 <= f (get_cls st c)) -> 0 <= csum f st.
Proof using . ltac2:(PinC.pin_clear []).
  intros f st H. unfold csum.
  assert (G : forall l, (forall c, In c l -> 1 <= c <= 31) -> 0 <= fold_right (fun c acc => f (get_cls st c) + acc) 0 l).
  { induction l as [|c l IH]; intros Hl; cbn [fold_right]; [lia|].
    pose proof (H c (Hl c (or_introl eq_refl))). specialize (IH ltac:(intros; apply Hl; right; assumption)). lia. }
  apply G. intros c Hc; apply In_CLASSES; exact Hc.
Qed.

Definition CBMAX : Z := 31 * (K_FREEARR_OFF + K_FREEARR_MAX) + 8 * K_CHUNKS_BLOCK.
Lemma commit_bytes_bound : forall pc pb st, AINV pc pb st -> 0 <= commit_bytes st <= CBMAX.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pb st H. pose proof H as (HC & _ & _ & _ & _ & _ & Hres & _).
  unfold commit_bytes, CBMAX.
  pose proof (csum_bound cls_mapped_bytes' st (K_FREEARR_OFF + K_FREEARR_MAX)) as B1.
  pose proof (csum_nonneg cls_mapped_bytes' st) as B0.
  assert (A : forall c, 1 <= c <= 31 -> 0 <= cls_mapped_bytes' (get_cls st c) <= K_FREEARR_OFF + K_FREEARR_MAX).
  { intros c Hc. destruct (HC c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10). unfold cls_mapped_bytes'. lia. }
  specialize (B1 ltac:(intros c Hc; apply A; exact Hc)). specialize (B0 ltac:(intros c Hc; apply A; exact Hc)).
  unfold K_CHUNKS_BLOCK in *. destruct Hres as [-> | ->]; lia.
Qed.

Lemma mmap_len_id : forall l, 0 <= l -> l mod 4096 = 0 -> mmap_len l = l.
Proof using . ltac2:(PinC.pin_clear []).
  intros l Hl Hm. unfold mmap_len, page_round_up_Z, page_size.
  pose proof (Z.div_mod l 4096 ltac:(lia)). rewrite Hm in H.
  replace (l + 4096 - 1) with (l / 4096 * 4096 + 4095) by lia.
  rewrite Z.div_add_l by lia. change (4095 / 4096) with 0. lia.
Qed.

Lemma region_free_above : forall l (a n : Z) R,
  Forall (fun e => bv_unsigned (fst e) + bv_unsigned (snd e) <= R) l -> R <= a -> 0 <= a -> a + n < 2^64 -> 0 <= n ->
  region_free l (Z_to_bv 64 a) (Z_to_bv 64 n) = true.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|[b s] l IH]; intros a n R Hf HR Ha Han Hn; [reflexivity|].
  apply Forall_cons_iff in Hf as [H1 Hf]. cbn [region_free]. rewrite (IH a n R Hf HR Ha Han Hn).
  unfold iv_overlap. rewrite !unsigned_lit by lia. cbn [fst snd] in H1.
  replace (a <? bv_unsigned b + bv_unsigned s) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

(* a range inside a map that is apart from every entry of l is free in l (AsanInv's AMI
   says that every map is apart from every reserved range) *)
Lemma region_free_inside_wsep : forall l (e : word * word) (a n : Z),
  Forall (wsep e) l -> bv_unsigned (fst e) <= a -> a + n <= bv_unsigned (fst e) + bv_unsigned (snd e) ->
  0 <= a -> a + n < 2^64 -> 0 <= n ->
  region_free l (Z_to_bv 64 a) (Z_to_bv 64 n) = true.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|[b s] l IH]; intros e a n Hf H1 H2 Ha Han Hn; [reflexivity|].
  apply Forall_cons_iff in Hf as [Hw Hf]. cbn [region_free]. rewrite (IH e a n Hf H1 H2 Ha Han Hn).
  unfold iv_overlap. rewrite !unsigned_lit by lia. unfold wsep in Hw. cbn [fst snd] in Hw.
  destruct Hw as [Hw|Hw].
  - replace (bv_unsigned b <? a + n) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r. reflexivity.
  - replace (a <? bv_unsigned b + bv_unsigned s) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma CH_wf : forall pc pb st, AINV pc pb st -> Forall (fun e => 0 <= snd e < 2^64) (CH pc pb st).
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pb st (_ & Hwf & _). unfold CH. induction (all_chunks pc pb st) as [|ch l IH]; [constructor|].
  apply Forall_cons_iff in Hwf as [H1 Hwf]. rewrite secs_cons. apply Forall_app. split; [|apply IH; exact Hwf].
  destruct ch as [c n|mb ms n]; cbn [sec_of]; [constructor|]. constructor; [|constructor]. cbn [snd].
  cbn [chunk_wf] in H1. destruct H1 as (Hn & -> & _). pose proof (sec_map_size_bounds n ltac:(lia)). lia.
Qed.

Lemma INV_backing_bound : forall pc pb st mo, INV pc pb st mo ->
  vm_backing_used mo <= EAGER0 + CBMAX + zsum2 (CH pc pb st).
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo [HA HM]. pose proof (AMI_nonlazy_bound _ _ _ HM (CH_wf _ _ _ HA)).
  pose proof (commit_bytes_bound _ _ _ HA). rewrite vm_backing_used_split. destruct HM as (-> & _). cbn [length Z.of_nat]. lia.
Qed.

Lemma INV_backing_vol : forall pc pb st mo, INV pc pb st mo ->
  vm_backing_used mo <= EAGER0 + W pc pb st + VOL_CONST.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo [HA HM]. pose proof (AMI_nonlazy_bound _ _ _ HM (CH_wf _ _ _ HA)).
  pose proof (VOL_W ATOP _ _ _ HA). rewrite vm_backing_used_split. destruct HM as (-> & _). cbn [length Z.of_nat]. lia.
Qed.
Lemma vroom_CH35 : forall pc pb st, AINV pc pb st -> vroomL pc pb st -> zsum2 (CH pc pb st) <= 2^35.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pb st HA HV. pose proof (VOL_W ATOP _ _ _ HA) as V. pose proof (commit_bytes_bound _ _ _ HA) as [C0 _].
  unfold vroomL, WCAP in HV. rewrite VOL_CONST_val in V. lia.
Qed.

Lemma INV_fixed_aok : forall pc pb st mo E a len,
  INV pc pb st mo -> In E (vm_maps (m_vmmaps mo)) -> B E <= a -> a + len <= B E + S E ->
  region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 len) = true -> 0 < a ->
  a mod 4096 = 0 -> len mod 4096 = 0 -> 0 < len <= 2^30 -> vroomL pc pb st ->
  aok (AMmap a len PROT_RW F_FIXED) mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo E a len HI HinE HE1 HE2 HR Ha0 Hal Hll Hlen HSB.
  pose proof HI as [HA HM]. pose proof (AMI_ivs_wf _ _ _ HM) as Hwf.
  pose proof HM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & [[T1 T2] T3] & _).
  assert (HEok : bv_unsigned (fst E) + bv_unsigned (snd E) <= ATOP) by (destruct (proj1 (Forall_forall _ _) M6 E HinE) as (_ & _ & _ & ?); assumption).
  unfold RES_HI, ACEIL, ATOP_MAX in *. unfold B, S in *. pose proof (bv_unsigned_in_range 64 (fst E)) as HE0.
  assert (ML : mmap_len len = len) by (apply mmap_len_id; lia).
  cbn [AsanNodeSem.aok]. split; [reflexivity|]. split; [lia|]. split; [exact T3|].
  replace (a =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite ML. split; [left; reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [|split].
  - exact HR.
  - apply (map_contains_In _ E); auto; rewrite !unsigned_lit by lia; lia.
  - apply mmap_fixed_rw_budget_ok_commit_intro; [reflexivity| exact Hwf|].
    rewrite !unsigned_lit by lia. apply Z.le_trans with HLIMIT; [| exact M2]. unfold HLIMIT.
    pose proof (INV_backing_vol _ _ _ _ HI) as BV. unfold vroomL, WCAP in HSB. rewrite VOL_CONST_val in BV.
    pose proof (overlap_sum_contained (vm_maps (m_vmmaps mo)) E a (a + len) M9 HinE ltac:(unfold B; lia) ltac:(unfold B, S; lia) ltac:(lia)).
    unfold EAGER0, CBMAX, K_FREEARR_OFF, K_FREEARR_MAX, K_CHUNKS_BLOCK in *. lia.
Qed.


Lemma INV_fixed_aok_high : forall pc pb st mo E a len,
  INV pc pb st mo -> In E (vm_maps (m_vmmaps mo)) -> B E <= a -> a + len <= B E + S E -> RES_HI <= a ->
  a mod 4096 = 0 -> len mod 4096 = 0 -> 0 < len <= 2^30 -> vroomL pc pb st ->
  aok (AMmap a len PROT_RW F_FIXED) mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo E a len HI HinE HE1 HE2 HR Hal Hll Hlen HSB.
  pose proof HI as [HA HM]. pose proof HM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & [[T1 T2] T3] & _).
  assert (HEok : bv_unsigned (fst E) + bv_unsigned (snd E) <= ATOP) by (destruct (proj1 (Forall_forall _ _) M6 E HinE) as (_ & _ & _ & ?); assumption).
  unfold ACEIL, ATOP_MAX in T1, T2. unfold B, S in HE1, HE2. unfold RES_HI in HR.
  apply (INV_fixed_aok pc pb st mo E a len HI HinE); unfold B, S; auto; try lia.
  (* from "E is apart from every reserved range" (AMI) *)
  pose proof (bv_unsigned_in_range 64 (fst E)) as HE0.
  apply (region_free_inside_wsep _ E a len (proj1 (Forall_forall _ _) M3 E HinE)); lia.
Qed.

Lemma INV_recommit_aok : forall pc pb st mo E a len,
  INV pc pb st mo -> In E (vm_maps (m_vmmaps mo)) -> B E <= a -> a + len <= B E + S E -> RES_HI <= a ->
  a mod 4096 = 0 -> len mod 4096 = 0 -> 0 < len <= 2^30 -> vroomL pc pb st ->
  aok (AMmap a len PROT_RW F_FIXNORES) mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo E a len HI HinE HE1 HE2 HR Hal Hll Hlen HSB.
  pose proof HI as [HA HM]. pose proof (AMI_ivs_wf _ _ _ HM) as Hwf.
  pose proof HM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & [[T1 T2] T3] & _).
  assert (HEok : bv_unsigned (fst E) + bv_unsigned (snd E) <= ATOP) by (destruct (proj1 (Forall_forall _ _) M6 E HinE) as (_ & _ & _ & ?); assumption).
  unfold RES_HI, ACEIL, ATOP_MAX in *. unfold B, S in *. pose proof (bv_unsigned_in_range 64 (fst E)) as HE0.
  assert (ML : mmap_len len = len) by (apply mmap_len_id; lia).
  cbn [AsanNodeSem.aok]. split; [reflexivity|]. split; [lia|]. split; [exact T3|].
  replace (a =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite ML. split; [right; reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [|split].
  - (* as INV_fixed_aok_high *)
    apply (region_free_inside_wsep _ E a len (proj1 (Forall_forall _ _) M3 E HinE)); lia.
  - apply (map_contains_In _ E); auto; rewrite !unsigned_lit by lia; lia.
  - apply mmap_fixed_rw_budget_ok_recommit_intro; [reflexivity| exact Hwf| | | | |];
      rewrite ?unsigned_lit by lia; unfold page_size; try lia.
    apply Z.le_trans with HLIMIT; [| exact M2]. unfold HLIMIT. pose proof (INV_backing_vol _ _ _ _ HI) as BV. unfold vroomL, WCAP in HSB. rewrite VOL_CONST_val in BV. unfold EAGER0 in *. lia.
Qed.

Lemma INV_munmap_aok : forall pc pb st mo mb ms,
  INV pc pb st mo -> In (mb, ms) (CH pc pb st) ->
  0 < mb -> mb mod 4096 = 0 -> 0 < ms <= 2^31 -> ms mod 4096 = 0 -> mb + ms <= ATOP ->
  aok (AMunmap mb ms) mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo mb ms [HA HM] Hin Hmb Hal Hms Hml Hce.
  pose proof HM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & MT & L0 & HP & HS & HB).
  assert (ML : mmap_len ms = ms) by (apply mmap_len_id; lia).
  cbn [AsanNodeSem.aok]. rewrite ML. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [| split; [exact M9| exact M6]].   (* AMI's seps and entry_ok, for aok's AMunmap arm *)
  apply map_has_In. eapply Permutation_in; [apply Permutation_sym; exact HP|]. apply in_app_iff. right.
  change (Z_to_bv 64 mb, Z_to_bv 64 ms) with (went (mb, ms)). apply in_map. exact Hin.
Qed.

Lemma live_bytes_perm' : forall l l', Permutation l l' -> live_bytes l = live_bytes l'.
Proof using . ltac2:(PinC.pin_clear []). intros. rewrite !live_bytes_sum_count. apply sum_count_perm. assumption. Qed.
Lemma live_bytes_app' : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof using . ltac2:(PinC.pin_clear []). intros. apply BackingAlgebra.live_bytes_app. Qed.

Lemma INV_grant_aok : forall pc pb st mo n,
  INV pc pb st mo -> 64512 < n <= 2^30 -> vroomL pc pb st -> zlen (CH pc pb st) <= 16000 ->
  aok (AMmap 0 (sec_map_size n) PROT_RW F_ANON) mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo n HI Hn HV HSL.
  pose proof HI as [HA HM]. pose proof (AMI_ivs_wf _ _ _ HM) as Hwf. pose proof (vroom_CH35 _ _ _ HA HV) as HSB.
  pose proof HM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & [[T1 T2] T3] & L0 & HP & HS & HB).
  pose proof (sec_map_size_bounds n ltac:(lia)) as SB.
  assert (ML : mmap_len (sec_map_size n) = sec_map_size n).
  { apply mmap_len_id; [lia|]. unfold sec_map_size, rup, PG.
    match goal with |- ?x mod 4096 = 0 => replace x with ((((needed_size n + 4096 - 1) / 4096) + 1) * 4096) by lia end.
    apply Z_mod_mult. }
  cbn [AsanNodeSem.aok]. rewrite Z.eqb_refl. rewrite ML. split; [reflexivity|]. split; [lia|]. split; [exact T3|]. split; [reflexivity|]. split.
  - apply Z.le_trans with HLIMIT; [| exact M2]. unfold HLIMIT. pose proof (INV_backing_vol _ _ _ _ HI) as BV. unfold vroomL, WCAP in HV. rewrite VOL_CONST_val in BV. unfold EAGER0 in *. lia.
  - (* both gap facts (P04's first fit and linux-process-semantics' placement window) *)
    apply (gap_window_intro_N _ _ (LEN0 + LEN0 + 16000) (2^30 + 2^20) (RTOT0 + TOT0 + 2^35)); [lia| | | |].
    + rewrite T3. unfold ACEIL in T1. rewrite CEIL_val. exact T1.
    + eapply Z.le_trans. { apply inj_le. apply length_filter_le. }
      rewrite length_app, Nat2Z.inj_add. fold (zlen (vm_reserved (m_vmmaps mo))). fold (zlen (vm_maps (m_vmmaps mo))).
      unfold zlen at 2. rewrite (Permutation_length HP). fold (zlen (L0 ++ map went (CH pc pb st))). rewrite zlen_app.
      unfold zlen at 3. rewrite length_map. fold (zlen (CH pc pb st)). destruct HS as (_ & _ & _ & _ & _ & _ & _ & HL & _). lia.
    + rewrite live_bytes_app'. rewrite (live_bytes_perm' _ _ HP).
      rewrite live_bytes_app', (live_bytes_went _ (CH_wf _ _ _ HA)). destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HT & _). lia.
    + rewrite CEIL_val, FLOOR_val. unfold LEN0, RTOT0, TOT0. lia.
Qed.

Lemma INV_prim : forall pc pb st mo, INV pc pb st mo ->
  exists pb0, In (went (pb0, PRIM_SZ)) (vm_maps (m_vmmaps mo)) /\ pb0 <= a_space_beg st /\ a_space_beg st + 2^37 + 2^12 <= pb0 + PRIM_SZ
              /\ KHIGH <= pb0 /\ pb0 + PRIM_SZ <= ATOP.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo [_ HM]. destruct HM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L0 & HP & HS & _).
  destruct HS as ((pb0 & Hin & H1 & H2 & H3 & H4) & _). exists pb0. split; [|repeat split; assumption].
  eapply Permutation_in; [apply Permutation_sym; exact HP|]. apply in_app_iff. left. exact Hin.
Qed.
Lemma INV_ptr : forall pc pb st mo, INV pc pb st mo ->
  In (went (a_ptr_array st, PTR_SZ)) (vm_maps (m_vmmaps mo)) /\ a_ptr_array st + PTR_SZ <= ATOP
  /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 (a_ptr_array st)) (Z_to_bv 64 PTR_SZ) = true.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo [_ HM]. destruct HM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L0 & HP & HS & _).
  destruct HS as (_ & Hin & H1 & H2 & _). split; [|split; assumption].
  eapply Permutation_in; [apply Permutation_sym; exact HP|]. apply in_app_iff. left. exact Hin.
Qed.
Lemma INV_shadows : forall pc pb st mo, INV pc pb st mo ->
  In (went (LS_LO, LS_SZ)) (vm_maps (m_vmmaps mo)) /\ In (went (GAP_LO, GAP_SZ)) (vm_maps (m_vmmaps mo)) /\ In (went (HS_LO, HS_SZ)) (vm_maps (m_vmmaps mo)).
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo [_ HM]. destruct HM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L0 & HP & HS & _).
  destruct HS as (_ & _ & _ & _ & H1 & H2 & H3 & _).
  repeat split; (eapply Permutation_in; [apply Permutation_sym; exact HP|]; apply in_app_iff; left; assumption).
Qed.

Lemma AINV_geom : forall pc pb st, AINV pc pb st -> a_space_beg st mod 65536 = 0 /\ 0 < a_space_beg st /\ a_ptr_array st mod 4096 = 0 /\ 0 < a_ptr_array st.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]). intros pc pb st H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & G1 &
  G2 & G3 & G4 & _). auto. Qed.

Lemma rup_mod : forall x a, 0 < a -> rup x a mod a = 0.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold rup. apply Z_mod_mult. Qed.
Lemma rup_ge' : forall x a, 0 < a -> x <= rup x a. Proof using . ltac2:(PinC.pin_clear []). exact rup_ge. Qed.

Lemma is_err_small : forall a, 0 <= a <= TWO64 - 4096 -> is_err a = false.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold is_err. apply Z.ltb_ge. lia. Qed.


Lemma mod0_divide : forall x m, 0 < m -> x mod m = 0 -> (m | x).
Proof using . ltac2:(PinC.pin_clear []). intros. apply Z.mod_divide; lia. Qed.
Lemma divide_mod0 : forall x m, 0 < m -> (m | x) -> x mod m = 0.
Proof using . ltac2:(PinC.pin_clear []). intros. apply Z.mod_divide; [lia| assumption]. Qed.
Lemma div4096_of_mod : forall x m, (4096 | m) -> 0 < m -> x mod m = 0 -> (4096 | x).
Proof using . ltac2:(PinC.pin_clear []). intros x m Hm Hp Hx. eapply Z.divide_trans; [exact Hm|]. apply mod0_divide;
  assumption. Qed.
Lemma div_65536 : (4096 | 65536). Proof using . ltac2:(PinC.pin_clear []). exists 16. reflexivity. Qed.
Lemma div_262144 : (4096 | 262144). Proof using . ltac2:(PinC.pin_clear []). exists 64. reflexivity. Qed.
Lemma div_lit : forall k, (4096 | k * 4096). Proof using . ltac2:(PinC.pin_clear []). intros. exists k. reflexivity.
  Qed.

Lemma ensure_ok : forall R (P : R -> Model -> Prop) pc pb st c nf (k : astate -> bool -> AM R) mo,
  INV pc pb st mo -> 1 <= c <= 31 -> 0 <= nf ->
  4 * nf <= K_FREEARR_MAP ->
  vroom pc pb st ->
  (forall st' mo', INV pc pb st' mo' -> same_but c st st' ->
     c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
     c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
     c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
     c_count (get_cls st' c) = c_count (get_cls st c) ->
     nf * 4 <= c_mapped_free_array (get_cls st' c) ->
     atot (k st' true) mo' P) ->
  atot (ensure_free_array st c nf k) mo P.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros R P pc pb st c nf k mo HI Hc Hnf Hroom HSB Hk.
  pose proof HI as [HA HM]. pose proof (AINV_cls _ _ _ _ HA Hc) as HC.
  destruct (INV_atop _ _ _ _ HI) as [[AT1 AT2] AT3]. unfold ACEIL, ATOP_MAX in AT1, AT2.
  destruct HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12).
  destruct (AINV_geom _ _ _ HA) as (G1 & G2 & G3 & G4).
  destruct (INV_prim _ _ _ _ HI) as (pb0 & HinP & P1 & P2 & P3 & P4).
  unfold ensure_free_array. cbv zeta.
  destruct (Z.leb_spec (nf * 4) (c_mapped_free_array (get_cls st c))) as [Hle|Hgt].
  { apply (Hk st mo HI (same_but_refl c st)); auto. }
  pose proof (rup_ge (nf * 4) K_FREEARR_MAP ltac:(unfold K_FREEARR_MAP; lia)) as R1.
  pose proof (rup_le (nf * 4) K_FREEARR_MAP ltac:(unfold K_FREEARR_MAP; lia)) as R2.
  pose proof (rup_mod (nf * 4) K_FREEARR_MAP ltac:(unfold K_FREEARR_MAP; lia)) as R3.
  pose proof (rup_small (nf * 4) K_FREEARR_MAP ltac:(unfold K_FREEARR_MAP; lia) ltac:(lia)) as R4.
  destruct (Z.ltb_spec K_FREEARR_MAX (rup (nf * 4) K_FREEARR_MAP)) as [Hbig|Hok]; [unfold K_FREEARR_MAP, K_FREEARR_MAX in *; lia|].
  set (len := rup (nf * 4) K_FREEARR_MAP - c_mapped_free_array (get_cls st c)).
  set (a := region_beg st c + K_FREEARR_OFF + c_mapped_free_array (get_cls st c)).
  assert (Hlen : 0 < len <= 2^30) by (unfold len, K_FREEARR_MAX in *; lia).
  assert (Dmfa : (4096 | c_mapped_free_array (get_cls st c))) by (apply (div4096_of_mod _ 262144); [apply div_262144| lia| unfold K_FREEARR_MAP in C7; exact C7]).
  assert (Drup : (4096 | rup (nf * 4) K_FREEARR_MAP)) by (apply (div4096_of_mod _ 262144); [apply div_262144| lia| unfold K_FREEARR_MAP in *; exact R3]).
  assert (Dsb : (4096 | a_space_beg st)) by (apply (div4096_of_mod _ 65536); [apply div_65536| lia| exact G1]).
  assert (Hlm : len mod 4096 = 0).
  { apply divide_mod0; [lia|]. unfold len. apply Z.divide_sub_r; assumption. }
  assert (Ham : a mod 4096 = 0).
  { apply divide_mod0; [lia|]. unfold a, region_beg, K_REGION, K_FREEARR_OFF.
    apply Z.divide_add_r; [|exact Dmfa]. apply Z.divide_add_r; [| exists 917504; reflexivity].
    apply Z.divide_add_r; [exact Dsb|]. replace (c * 2 ^ 32) with ((c * 2^20) * 4096) by lia. apply div_lit. }
  assert (Hc32 : 0 <= c * 2^32 <= 31 * 2^32) by (split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg_r; lia]).
  assert (HE1 : pb0 <= a) by (unfold a, region_beg, K_REGION, K_FREEARR_OFF; lia).
  assert (HE2 : a + len <= pb0 + PRIM_SZ).
  { unfold a, len, region_beg, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, PRIM_SZ in *. lia. }
  assert (HBS : B (went (pb0, PRIM_SZ)) = pb0 /\ S (went (pb0, PRIM_SZ)) = PRIM_SZ).
  { unfold B, S, went. cbn [fst snd]. unfold ACEIL, PRIM_SZ, KHIGH in *. rewrite !unsigned_lit by lia. lia. }
  destruct HBS as [HB1 HS1].
  unfold ev. apply atotal_vis.
  - pose proof (vroom_L _ _ _ HSB) as HSBL. apply (INV_fixed_aok_high pc pb st mo (went (pb0, PRIM_SZ))); auto; try lia. unfold RES_HI, KHIGH in *. lia.
  - intros z mo' Hpost. cbn [apost] in Hpost.
    assert (Hanz : (a =? 0) = false) by (apply Z.eqb_neq; unfold KHIGH in *; lia).
    rewrite Hanz in Hpost. destruct Hpost as [-> ->].
    rewrite fixed_answer_ok_self. cbn [negb].
    rewrite is_err_small by (unfold TWO64, ACEIL, KHIGH, PRIM_SZ in *; lia).
    assert (ML : mmap_len len = len) by (apply mmap_len_id; lia). rewrite ML.
    apply Hk.
    + split.
      * apply AINV_put_cls; [exact HA| exact Hc|]. unfold CLSOK. cbn [c_allocated_user c_mapped_user c_mapped_free_array c_num_freed c_count cls_set_mapped_free_array].
        unfold K_FREEARR_MAP in *. repeat split; try lia.
      * rewrite CH_put. apply (AMI_commit _ st _ _ (went (pb0, PRIM_SZ))); auto; try lia; try reflexivity.
        rewrite commit_bytes_put by exact Hc. unfold cls_mapped_bytes'. cbn [c_mapped_user c_mapped_free_array cls_set_mapped_free_array]. unfold len. lia.
    + apply same_but_put.
    + rewrite get_put_eq. reflexivity.
    + rewrite get_put_eq. reflexivity.
    + rewrite get_put_eq. reflexivity.
    + rewrite get_put_eq. reflexivity.
    + rewrite get_put_eq. cbn [c_mapped_free_array cls_set_mapped_free_array]. lia.
Qed.

Local Ltac cproj := cbn [c_mapped_user c_allocated_user c_num_freed c_mapped_free_array c_count
                         cls_set_allocated_user cls_set_num_freed cls_set_mapped_free_array cls_set_mapped_user cls_set_count negb].

Lemma populate_ok : forall R (P : R -> Model -> Prop) pc pb st c req (k : astate -> bool -> AM R) mo,
  INV pc pb st mo -> 1 <= c <= 31 -> 32 <= size_of_class c <= 65536 -> 0 < req -> req * size_of_class c <= K_USER_MAP ->
  c_allocated_user (get_cls st c) + 2^20 <= K_FREEARR_OFF ->
  vroom pc pb st ->
  size_of_class c * (c_count (get_cls st c) + c_num_freed (get_cls st c)) <= K_USER_MAP ->
  (forall st' mo', INV pc pb st' mo' -> same_but c st st' ->
     c_count (get_cls st' c) = c_count (get_cls st c) ->
     c_num_freed (get_cls st c) + req <= c_num_freed (get_cls st' c) ->
     atot (k st' true) mo' P) ->
  atot (populate_free_array st c req k) mo P.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros R P pc pb st c req k mo HI Hc Hsz Hreq Hrs Hroom HSB Hhalf Hk.
  pose proof HI as [HA HM]. pose proof (AINV_cls _ _ _ _ HA Hc) as HC.
  destruct (INV_atop _ _ _ _ HI) as [[AT1 AT2] AT3]. unfold ACEIL, ATOP_MAX in AT1, AT2.
  destruct HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12).
  destruct (AINV_geom _ _ _ HA) as (G1 & G2 & G3 & G4).
  destruct (INV_prim _ _ _ _ HI) as (pb0 & HinP & P1 & P2 & P3 & P4).
  remember (size_of_class c) as size eqn:Hsize.
  assert (TAIL : forall st1 mo1,
    INV pc pb st1 mo1 -> same_but c st st1 -> c_count (get_cls st1 c) = c_count (get_cls st c) -> c_num_freed (get_cls st1 c) = c_num_freed (get_cls st c) ->
    c_allocated_user (get_cls st1 c) = c_allocated_user (get_cls st c) ->
    c_allocated_user (get_cls st c) + req * size <= c_mapped_user (get_cls st1 c) -> vroom pc pb st1 ->
    atot (let r1 := get_cls st1 c in
          let new_cnt := (c_mapped_user r1 - c_allocated_user r1) / size in
          let total_freed := c_num_freed r1 + new_cnt in
          ensure_free_array st1 c total_freed (fun st2 ok =>
            if negb ok then k st2 false else
            k (put_cls c (cls_set_allocated_user (c_allocated_user (get_cls st2 c) + new_cnt * size) (cls_set_num_freed total_freed (get_cls st2 c))) st2) true)) mo1 P).
  { intros st1 mo1 HI1 HSB1 Hcnt1 Hnf1 Hal1 Hen1 HSB2. cbv zeta.
    pose proof HI1 as [HA1 HM1]. pose proof (AINV_cls _ _ _ _ HA1 Hc) as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12). rewrite <- Hsize in D10, D11.
    pose proof (carve_facts (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) size ltac:(lia) ltac:(lia)) as (Q0 & Qcv & Qrest).
    pose proof (carve_enough_nomap (c_mapped_user (get_cls st1 c)) (c_allocated_user (get_cls st1 c)) size req ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hcarve.
    set (q := (c_mapped_user (get_cls st1 c) - c_allocated_user (get_cls st1 c)) / size) in *. set (cv := q * size) in *.
    assert (Hcnt0 : 0 <= cntP c (all_chunks pc pb st1) + nbatch c (qbatches pb st1)).
    { pose proof (cntP_nonneg c (all_chunks pc pb st1)). unfold nbatch. destruct (c =? K_BATCH_CLASS); [pose proof (zlen_nonneg (qbatches pb st1))|]; lia. }
    assert (HV2 : size * (c_count (get_cls st1 c) + (c_num_freed (get_cls st1 c) + q)) <= UNUSED_MAX).
    { rewrite Hcnt1, Hnf1. replace (size * (c_count (get_cls st c) + (c_num_freed (get_cls st c) + q)))
        with (size * (c_count (get_cls st c) + c_num_freed (get_cls st c)) + cv) by (unfold cv; ring).
      unfold UNUSED_MAX. lia. }
    assert (Hnf' : 4 * (c_num_freed (get_cls st1 c) + q) <= K_FREEARR_MAP).
    { assert (H0 : 0 <= size * c_count (get_cls st1 c)) by (apply Z.mul_nonneg_nonneg; lia).
      assert (H1 : size * (c_num_freed (get_cls st1 c) + q) <= UNUSED_MAX).
      { replace (size * (c_count (get_cls st1 c) + (c_num_freed (get_cls st1 c) + q)))
          with (size * c_count (get_cls st1 c) + size * (c_num_freed (get_cls st1 c) + q)) in HV2 by ring. lia. }
      assert (H2 : 32 * (c_num_freed (get_cls st1 c) + q) <= UNUSED_MAX).
      { apply Z.le_trans with (size * (c_num_freed (get_cls st1 c) + q)); [apply Z.mul_le_mono_nonneg_r; lia| lia]. }
      unfold UNUSED_MAX, K_USER_MAP, K_FREEARR_MAP in *. lia. }
    assert (Hcv : cv = q * size) by reflexivity. clearbody cv q.
    apply (ensure_ok R P pc pb st1 c (c_num_freed (get_cls st1 c) + q) _ mo1 HI1 Hc ltac:(lia) Hnf' HSB2).
    intros st2 mo2 HI2 HSB12 E1 E2 E3 E4 E5. cproj.
    pose proof HI2 as [HA2 HM2].
    assert (AC : all_chunks pc pb st2 = all_chunks pc pb st1 /\ qbatches pb st2 = qbatches pb st1).
    { destruct HSB12 as (_&_&_&_&_&Hl&_&Hq1&_&Hq2&_&_). unfold all_chunks, qbatches, live_chunks. rewrite Hl, Hq1, Hq2. split; reflexivity. }
    destruct AC as [AC1 AC2].
    apply Hk.
    - split.
      + apply AINV_put_cls; [exact HA2| exact Hc|].
        pose proof (AINV_cls _ _ _ _ HA2 Hc) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
        unfold CLSOK. cproj. rewrite <- Hsize. rewrite AC1, AC2. rewrite E1, E2, E3, E4 in *.
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact D5|]. split; [exact F6|]. split; [exact F7|].
        split; [lia|]. split; [exact F9|]. rewrite <- Hsize in F10. rewrite AC1, AC2 in F10.
        split; [rewrite F10, Hcv; ring|]. split; [exact HV2| exact F12].
      + rewrite CH_put. apply (AMI_mono _ st2); auto. rewrite commit_bytes_put by exact Hc. unfold cls_mapped_bytes'. cproj. lia.
    - eapply same_but_trans; [exact HSB1|]. eapply same_but_trans; [exact HSB12| apply same_but_put].
    - rewrite get_put_eq. cproj. congruence.
    - rewrite get_put_eq. cproj. lia. }
  unfold populate_free_array. rewrite <- Hsize. cbv zeta.
  destruct (Z.leb_spec (c_allocated_user (get_cls st c) + req * size) (c_mapped_user (get_cls st c))) as [Hen|Hmap].
  { apply (TAIL st mo HI (same_but_refl c st)); auto. }
  assert (Hums : rup (c_allocated_user (get_cls st c) + req * size - c_mapped_user (get_cls st c)) K_USER_MAP = K_USER_MAP).
  { apply rup_small; unfold K_USER_MAP in *; lia. }
  rewrite Hums.
  destruct (Z.ltb_spec K_FREEARR_OFF (c_mapped_user (get_cls st c) + K_USER_MAP)) as [Hex|Hok]; [unfold K_USER_MAP, K_FREEARR_OFF in *; lia|].
  destruct (Z.ltb_spec UWIN (c_mapped_user (get_cls st c) + K_USER_MAP + 64)) as [Hwin|Hwin].
  { exfalso. pose proof (cls_user_W ATOP pc pb st c HA Hc) as CW. unfold vroom, WPCAP in HSB.
    unfold CLS_SLACK, UNUSED_MAX, K_USER_MAP, K_FREEARR_MAP, UWIN in *. change (2 ^ 30) with 1073741824 in HSB. change (2 ^ 22) with 4194304 in HSB. lia. }
  pose proof (vroom_L _ _ _ HSB) as HSBL.
  set (a := region_beg st c + c_mapped_user (get_cls st c)).
  assert (Hc32 : 0 <= c * 2^32 <= 31 * 2^32) by (split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg_r; lia]).
  assert (Dsb : (4096 | a_space_beg st)) by (apply (div4096_of_mod _ 65536); [apply div_65536| lia| exact G1]).
  assert (Dmu : (4096 | c_mapped_user (get_cls st c))) by (apply (div4096_of_mod _ 262144); [apply div_262144| lia| unfold K_USER_MAP in C5; exact C5]).
  assert (Ham : a mod 4096 = 0).
  { apply divide_mod0; [lia|]. unfold a, region_beg, K_REGION. apply Z.divide_add_r; [|exact Dmu]. apply Z.divide_add_r; [exact Dsb|].
    replace (c * 2 ^ 32) with ((c * 2^20) * 4096) by lia. apply div_lit. }
  assert (HE1 : pb0 <= a) by (unfold a, region_beg, K_REGION; lia).
  assert (HE2 : a + K_USER_MAP <= pb0 + PRIM_SZ) by (unfold a, region_beg, K_REGION, K_FREEARR_OFF, K_USER_MAP, PRIM_SZ in *; lia).
  assert (HBS : B (went (pb0, PRIM_SZ)) = pb0 /\ S (went (pb0, PRIM_SZ)) = PRIM_SZ).
  { unfold B, S, went. cbn [fst snd]. unfold ACEIL, PRIM_SZ, KHIGH in *. rewrite !unsigned_lit by lia. lia. }
  destruct HBS as [HB1 HS1].
  unfold ev. apply atotal_vis.
  - apply (INV_fixed_aok_high pc pb st mo (went (pb0, PRIM_SZ))); auto; try lia; [unfold RES_HI, KHIGH in *; lia| unfold K_USER_MAP; lia].
  - intros z mo' Hpost. cbn [apost] in Hpost.
    assert (Hanz : (a =? 0) = false) by (apply Z.eqb_neq; unfold KHIGH in *; lia).
    rewrite Hanz in Hpost. destruct Hpost as [-> ->].
    rewrite fixed_answer_ok_self. cbn [negb].
    rewrite is_err_small by (unfold TWO64, ACEIL, KHIGH, PRIM_SZ, K_USER_MAP in *; lia).
    assert (ML : mmap_len K_USER_MAP = K_USER_MAP) by reflexivity. rewrite ML.
    set (st1 := put_cls c (cls_set_mapped_user (c_mapped_user (get_cls st c) + K_USER_MAP) (get_cls st c)) st).
    assert (HI1 : INV pc pb st1 (fixed_model mo F_FIXED a K_USER_MAP)).
    { split.
      + apply AINV_put_cls; [exact HA| exact Hc|]. unfold CLSOK. cproj. rewrite <- Hsize. repeat split; try (unfold K_USER_MAP in *; lia).
        all: unfold K_USER_MAP in *; rewrite <- Zplus_mod_idemp_l, C5; reflexivity.
      + unfold st1. rewrite CH_put. apply (AMI_commit _ st _ _ (went (pb0, PRIM_SZ))); auto; try lia; try reflexivity.
        all: try (unfold K_USER_MAP; lia).
        all: rewrite commit_bytes_put by exact Hc; unfold cls_mapped_bytes'; cproj; unfold K_USER_MAP; lia. }
    assert (Er1 : get_cls st1 c = cls_set_mapped_user (c_mapped_user (get_cls st c) + K_USER_MAP) (get_cls st c)) by (unfold st1; apply get_put_eq).
    apply (TAIL st1 (fixed_model mo F_FIXED a K_USER_MAP) HI1); try (rewrite Er1; cproj; lia).
    + unfold st1. apply same_but_put.
    + unfold st1. apply vroom_put. exact HSB.
Qed.

Lemma max_count_same_but : forall c st1 st2 c', same_but c st1 st2 -> max_count st2 c' = max_count st1 c'.
Proof using . ltac2:(PinC.pin_clear []). intros c st1 st2 c' H. destruct H as (_&_&_&_&Hci&_). unfold max_count. rewrite
  Hci. reflexivity. Qed.

Lemma all_chunks_cons : forall ch pc pb st, all_chunks (ch :: pc) pb st = ch :: all_chunks pc pb st. Proof using .
  ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma qbatches_cons : forall b pb st, qbatches (b :: pb) st = b :: qbatches pb st. Proof using . ltac2:(PinC.pin_clear
  []). reflexivity. Qed.
Lemma CH_cons : forall ch pc pb st, CH (ch :: pc) pb st = sec_of ch ++ CH pc pb st. Proof using . ltac2:(PinC.pin_clear
  []). reflexivity. Qed.

Lemma CH_repc : forall pc pc' pb st, secs pc' = secs pc -> CH pc' pb st = CH pc pb st.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold CH, all_chunks. rewrite !secs_app, H. reflexivity. Qed.

Lemma AINV_repc : forall pc pc' pb st c r',
  AINV pc pb st -> 1 <= c <= 31 ->
  Forall chunk_wf pc' ->
  (forall c', 1 <= c' <= 31 -> c' <> c -> cntP c' pc' = cntP c' pc) -> secs pc' = secs pc ->
  CLSOK pc' pb st c r' -> AINV pc' pb (put_cls c r' st).
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pc' pb st c r' H Hc Hwf Hcnt Hsec HR. unfold AINV in *.
  destruct H as (HC & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  cbn [a_qloc_bytes a_qloc a_qglob_bytes a_qglob a_nsec a_nres a_live a_next a_space_beg a_ptr_array put_cls set_cls] in *.
  rewrite (CH_put pc' pb c r' st), (CH_repc pc pc' pb st Hsec).
  split.
  { intros c' Hc'. unfold cls_inv. rewrite max_count_put, all_chunks_put, qbatches_put.
    destruct (Z.eq_dec c' c) as [->|Hne].
    - rewrite get_put_eq. exact HR.
    - rewrite get_put_ne by congruence. pose proof (HC c' Hc') as X. unfold cls_inv in X.
      unfold all_chunks in *. rewrite !cntP_app in *. rewrite (Hcnt c' Hc' Hne). exact X. }
  split.
  { rewrite all_chunks_put. unfold all_chunks in *. apply Forall_app in H2 as [_ H2]. apply Forall_app. split; assumption. }
  rewrite qbatches_put. repeat (split; [assumption|]). assumption.
Qed.

Lemma INV_repc : forall pc pc' pb st c r' mo,
  INV pc pb st mo -> 1 <= c <= 31 ->
  Forall chunk_wf pc' ->
  (forall c', 1 <= c' <= 31 -> c' <> c -> cntP c' pc' = cntP c' pc) -> secs pc' = secs pc ->
  CLSOK pc' pb st c r' -> cls_mapped_bytes' (get_cls st c) <= cls_mapped_bytes' r' ->
  INV pc' pb (put_cls c r' st) mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pc' pb st c r' mo [HA HM] Hc Hwf Hcnt Hsec HR Hmono. split.
  - apply AINV_repc with (pc := pc); assumption.
  - rewrite CH_put, (CH_repc pc pc' pb st Hsec). apply (AMI_mono _ st); auto. rewrite commit_bytes_put by exact Hc. lia.
Qed.

Lemma AINV_init_cache : forall pc pb st, AINV pc pb st -> AINV pc pb (init_cache st).
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pb st H. unfold init_cache. destruct (a_cinit st) eqn:E; [exact H|].
  unfold AINV in *. destruct H as (HC & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  cbn [a_qloc_bytes a_qloc a_qglob_bytes a_qglob a_nsec a_nres a_live a_next a_space_beg a_ptr_array set_cinit a_cinit] in *.
  split; [| repeat (split; [assumption|]); assumption].
  intros c Hc. pose proof (HC c Hc) as X. unfold cls_inv in *. unfold max_count in *. cbn [a_cinit set_cinit] in *. rewrite E in X.
  unfold get_cls in *. cbn [a_cls set_cinit] in *.
  unfold all_chunks, qbatches, live_chunks in *. cbn [a_live a_qloc a_qglob set_cinit] in *.
  pose proof (primary_class_facts 0 ltac:(lia) eq_refl) as _.
  assert (0 <= max_cached c) by (unfold max_cached; lia). lia.
Qed.

Lemma INV_init_cache : forall pc pb st mo, INV pc pb st mo -> INV pc pb (init_cache st) mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo [HA HM]. split; [apply AINV_init_cache; exact HA|].
  rewrite CH_init_cache. apply (AMI_mono _ st); auto.
  - unfold init_cache; destruct (a_cinit st); reflexivity.
  - unfold init_cache; destruct (a_cinit st); reflexivity.
  - rewrite commit_bytes_init_cache. lia.
Qed.

Lemma same_but_init_cache : forall c st, same_but c (init_cache st) st \/ True. Proof using . ltac2:(PinC.pin_clear []).
  intros. right. exact I. Qed.

Lemma cache_alloc_ok : forall R (P : R -> Model -> Prop) pc pb st c n (k : astate -> bool -> AM R) mo,
  INV pc pb st mo -> 0 <= n -> is_primary n = true -> c = class_id (needed_size n) ->
  size_of_class c * (cntP c (all_chunks pc pb st) + nbatch c (qbatches pb st) + 8) + 2^20 <= K_FREEARR_OFF ->
  vroom pc pb st ->
  (forall st' mo', INV (CPrim c n :: pc) pb st' mo' -> (same_but c st st' \/ same_but c (init_cache st) st') ->
     atot (k st' true) mo' P) ->
  atot (cache_alloc st c k) mo P.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros R P pc pb st c n k mo HI Hn Hp Hcl Hroom HSB Hk.
  pose proof (primary_class_facts n Hn Hp) as F. cbv zeta in F. rewrite <- Hcl in F. destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
  assert (Hc : 1 <= c <= 31) by lia.
  assert (Hwf : chunk_wf (CPrim c n)).
  { cbn. split; [|exact Hcl]. split; [lia|]. destruct (Z_lt_dec 64512 n) as [Hlt|]; [|lia]. rewrite (large_not_primary n Hlt) in Hp. discriminate. }
  pose proof HI as [HA HM]. pose proof (AINV_cls _ _ _ _ HA Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12).
  assert (Hcnt0 : 0 <= cntP c (all_chunks pc pb st) /\ 0 <= nbatch c (qbatches pb st)).
  { split; [apply cntP_nonneg|]. unfold nbatch. destruct (c =? K_BATCH_CLASS); [apply zlen_nonneg| lia]. }
  assert (REPC : forall st0 r', INV pc pb st0 mo -> all_chunks pc pb st0 = all_chunks pc pb st -> qbatches pb st0 = qbatches pb st ->
            CLSOK (CPrim c n :: pc) pb st0 c r' -> cls_mapped_bytes' (get_cls st0 c) <= cls_mapped_bytes' r' ->
            INV (CPrim c n :: pc) pb (put_cls c r' st0) mo).
  { intros st0 r' HI0 E1 E2 HR Hm. apply (INV_repc pc); auto.
    - constructor; [exact Hwf|]. destruct HA as (_ & Hall & _). unfold all_chunks in Hall. apply Forall_app in Hall as [Hpc _]. exact Hpc.
    - intros c' Hc' Hne. rewrite cntP_cons. cbn [is_prim_of]. replace (c =? c') with false by (symmetry; apply Z.eqb_neq; lia). lia. }
  unfold cache_alloc. cbv zeta.
  destruct (Z.ltb_spec 0 (c_count (get_cls st c))) as [Hpos|Hz].
  -
    apply Hk; [|left; apply same_but_put].
    apply REPC; auto. all: try (unfold cls_mapped_bytes'; cproj; lia).
    unfold CLSOK. cproj. rewrite all_chunks_cons, cntP_cons. cbn [is_prim_of]. rewrite Z.eqb_refl. repeat split; try lia.
  - rewrite max_count_init_cache, get_cls_init_cache.
    assert (Hhalf : 1 <= max_cached c / 2 <= 8 /\ 2 * (max_cached c / 2) <= max_cached c).
    { split. split; [apply Z.div_le_lower_bound|apply Z.div_le_upper_bound]; lia. apply Z.mul_div_le; lia. }
    set (m := max_cached c / 2) in *. clearbody m.
    pose proof (INV_init_cache _ _ _ _ HI) as HI1.
    assert (Hcz : c_count (get_cls st c) = 0) by lia. rewrite Hcz in C11.
    destruct (Z.leb_spec m (c_num_freed (get_cls st c))) as [Hen|Hlt].
    +
      destruct (Z.ltb_spec (c_num_freed (get_cls st c)) m); [lia|].
      apply Hk; [|right; apply same_but_put].
      apply REPC; auto; rewrite ?all_chunks_init_cache, ?qbatches_init_cache, ?get_cls_init_cache; try reflexivity.
      all: try (unfold cls_mapped_bytes'; cproj; lia).
      unfold CLSOK. cproj. rewrite max_count_init_cache, all_chunks_init_cache, qbatches_init_cache, all_chunks_cons, cntP_cons. cbn [is_prim_of]. rewrite Z.eqb_refl. repeat split; try lia.
    +
      apply (populate_ok R P pc pb (init_cache st) c (m - c_num_freed (get_cls st c)) _ mo HI1 Hc ltac:(lia) ltac:(lia)).
      * rewrite get_cls_init_cache || idtac. apply Z.le_trans with (m * size_of_class c); [apply Z.mul_le_mono_nonneg_r; lia| lia].
      * rewrite get_cls_init_cache. rewrite C10.
        assert (size_of_class c * c_num_freed (get_cls st c) <= size_of_class c * 8) by (apply Z.mul_le_mono_nonneg_l; lia).
        assert (size_of_class c * c_count (get_cls st c) = 0) by (replace (c_count (get_cls st c)) with 0 by lia; ring).
        first [clear - Hroom H H0; lia | nia || lia].
      * apply vroom_init_cache. exact HSB.
      * rewrite get_cls_init_cache, Hcz.
        apply Z.le_trans with (size_of_class c * m); [apply Z.mul_le_mono_nonneg_l; lia| lia].
      * intros st2 mo2 HI2 HSB2 Ecnt Enf. rewrite get_cls_init_cache in Ecnt, Enf.
        destruct (Z.ltb_spec (c_num_freed (get_cls st2 c)) m); [lia|].
        pose proof HI2 as [HA2 HM2]. pose proof (AINV_cls _ _ _ _ HA2 Hc) as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12).
        rewrite Ecnt, Hcz in D11.
        assert (AC : all_chunks pc pb st2 = all_chunks pc pb st /\ qbatches pb st2 = qbatches pb st).
        { destruct HSB2 as (_&_&_&_&_&Hl&_&Hq1&_&Hq2&_&_). unfold all_chunks, qbatches, live_chunks. unfold init_cache in Hl, Hq1, Hq2.
          destruct (a_cinit st); cbn in Hl, Hq1, Hq2; rewrite Hl, Hq1, Hq2; split; reflexivity. }
        destruct AC as [AC1 AC2].
        apply Hk. 2:{ right. eapply same_but_trans; [exact HSB2| apply same_but_put]. }
        apply (INV_repc pc); auto.
        -- constructor; [exact Hwf|]. destruct HA as (_ & Hall & _). unfold all_chunks in Hall. apply Forall_app in Hall as [Hpc _]. exact Hpc.
        -- intros c' Hc' Hne. rewrite cntP_cons. cbn [is_prim_of]. replace (c =? c') with false by (symmetry; apply Z.eqb_neq; first [exact (not_eq_sym Hne) | lia]). lia.
        -- unfold CLSOK. cproj. rewrite all_chunks_cons, cntP_cons. cbn [is_prim_of]. rewrite Z.eqb_refl. rewrite AC1, AC2 in D10. rewrite AC1, AC2.
           rewrite (max_count_same_but _ _ _ c HSB2), max_count_init_cache in *. repeat split; try lia.
        -- unfold cls_mapped_bytes'. cproj. lia.
Qed.

Lemma AMI_perm : forall ch ch' st mo, Permutation ch ch' -> AMI ch st mo -> AMI ch' st mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros ch ch' st mo HP H. destruct H as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & MT & L0 & HPm & HS & HB).
  unfold AsanInv.AMI. repeat (split; [assumption|]). exists L0. split; [|split; assumption].
  eapply Permutation_trans; [exact HPm|]. apply Permutation_app_head. apply Permutation_map. exact HP.
Qed.

Lemma AINV_live_perm : forall pc pc' pb st lv nx,
  AINV pc pb st ->
  Permutation (all_chunks pc' pb (set_next nx (set_live lv st))) (all_chunks pc pb st) ->
  (forall id ch, lv !! id = Some ch -> (id < nx)%N) ->
  live_budget (set_next nx (set_live lv st)) ->
  AINV pc' pb (set_next nx (set_live lv st)).
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pc' pb st lv nx H HP Hid HLB. unfold AINV in *.
  destruct H as (HC & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13).
  cbn [a_qloc_bytes a_qloc a_qglob_bytes a_qglob a_nsec a_nres a_live a_next a_space_beg a_ptr_array set_next set_live a_cinit] in *.
  assert (Hq : qbatches pb (set_next nx (set_live lv st)) = qbatches pb st) by reflexivity.
  assert (HCH : zlen (CH pc' pb (set_next nx (set_live lv st))) = zlen (CH pc pb st)).
  { unfold CH, zlen. f_equal. apply Permutation_length. apply secs_perm. exact HP. }
  split.
  { intros c Hc. pose proof (HC c Hc) as X. unfold cls_inv in *. unfold get_cls, max_count in *. cbn [a_cls a_cinit set_next set_live] in *.
    rewrite Hq, (cntP_perm c _ _ HP). exact X. }
  split. { eapply Permutation_Forall; [apply Permutation_sym; exact HP| exact H2]. }
  rewrite Hq, HCH. repeat (split; [assumption|]). exact HLB.
Qed.

Lemma INV_hand_to_live : forall ch pc pb st mo,
  INV (ch :: pc) pb st mo ->
  live_budget_list (ch :: live_chunks st) ->
  INV pc pb (set_next (N.succ (a_next st)) (set_live (<[a_next st := ch]> (a_live st)) st)) mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros ch pc pb st mo [HA HM] HLB.
  assert (Hnone : (a_live st) !! (a_next st) = None).
  { destruct ((a_live st) !! (a_next st)) as [ch0|] eqn:E; [|reflexivity]. exfalso.
    destruct HA as (_ & _ & _ & _ & _ & _ & _ & Hid & _). specialize (Hid _ _ E). lia. }
  pose proof (live_chunks_insert st (a_next st) ch Hnone) as HPl.
  assert (HP : Permutation (all_chunks pc pb (set_next (N.succ (a_next st)) (set_live (<[a_next st := ch]> (a_live st)) st))) (all_chunks (ch :: pc) pb st)).
  { unfold all_chunks. cbn [app]. unfold live_chunks in *. cbn [a_live set_next set_live] in *.
    change (qbatches pb (set_next (N.succ (a_next st)) (set_live (<[a_next st:=ch]> (a_live st)) st))) with (qbatches pb st).
    eapply Permutation_trans. { apply Permutation_app_head. apply Permutation_app_tail. exact HPl. }
    rewrite app_comm_cons. apply Permutation_sym. cbn. apply Permutation_middle. }
  split.
  - apply (AINV_live_perm (ch :: pc)); auto.
    + intros id ch0 Hl. destruct (N.eq_dec id (a_next st)) as [->|Hne]; [lia|].
      rewrite lookup_insert_ne in Hl by congruence. destruct HA as (_ & _ & _ & _ & _ & _ & _ & Hid & _). specialize (Hid _ _ Hl). lia.
    + apply live_budget_list_iff. unfold live_chunks. cbn [a_live set_next set_live]. unfold live_chunks in HPl. cbn [a_live set_live] in HPl.
      destruct HLB as (B1 & B2 & B3). split; [|split].
      * intros c Hc. rewrite (cntP_perm c _ _ HPl). apply B1. exact Hc.
      * unfold zlen in *. rewrite (Permutation_length (secs_perm _ _ HPl)). exact B2.
      * assert (E : forall l l', Permutation l l' -> secbytes l = secbytes l').
        { intros l l' P0. induction P0; cbn; try lia. - destruct x; lia. - destruct x, y; lia. }
        rewrite (E _ _ HPl). exact B3.
  - apply (AMI_perm (CH (ch :: pc) pb st)).
    + unfold CH. apply secs_perm. apply Permutation_sym. exact HP.
    + apply (AMI_mono _ st); auto. apply Z.le_refl || (unfold commit_bytes, csum, get_cls; cbn; lia).
Qed.

Lemma rdn_le : forall x a, 0 < a -> rdn x a <= x. Proof using . ltac2:(PinC.pin_clear []). intros. unfold rdn. rewrite
  Z.mul_comm. apply Z.mul_div_le. lia. Qed.
Lemma rdn_mod : forall x a, 0 < a -> rdn x a mod a = 0. Proof using . ltac2:(PinC.pin_clear []). intros. unfold rdn.
  apply Z_mod_mult. Qed.

Lemma poison0_ok : forall R (P : R -> Model -> Prop) pc pb st (k : AM R) mo a s,
  INV pc pb st mo -> 0 <= a -> 0 <= s <= 2^31 ->
  (a + s <= LS_LO \/ (KHIGH <= a /\ a + s <= ATOP)) ->
  zsum2 (CH pc pb st) <= 2^35 ->
  (forall mo', INV pc pb st mo' -> atot k mo' P) ->
  atot (poison0 a s k) mo P.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros R P pc pb st k mo a s HI Ha Hs Hrange HSB Hk. unfold poison0. apply Hk. exact HI.
Qed.

Lemma grant_range : forall pc pb st mo z n,
  INV pc pb st mo -> 0 < z -> 0 < n -> z + n <= ATOP ->
  region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 z) (Z_to_bv 64 n) = true ->
  z + n <= LS_LO \/ (KHIGH <= z /\ z + n <= ATOP).
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo z n HI Hz Hn Hce Hrf.
  destruct (INV_atop _ _ _ _ HI) as [[AT1 AT2] AT3]. unfold ACEIL, ATOP_MAX in AT1, AT2.
  destruct (INV_shadows _ _ _ _ HI) as (HinLS & HinGAP & HinHS).
  rewrite region_free_app in Hrf. apply andb_true_iff in Hrf as [_ Hrf].
  pose proof (region_free_wsep _ _ _ Hrf) as HW. rewrite Forall_forall in HW.
  pose proof (HW _ HinLS) as W1. pose proof (HW _ HinGAP) as W2. pose proof (HW _ HinHS) as W3.
  unfold wsep, went in W1, W2, W3. cbn [fst snd] in W1, W2, W3.
  unfold ACEIL, LS_LO, LS_SZ, GAP_LO, GAP_SZ, HS_LO, HS_SZ, KHIGH in *. rewrite !unsigned_lit in W1, W2, W3 by lia. lia.
Qed.

Lemma filter_perm : forall {A} (f : A -> bool) l l', Permutation l l' -> Permutation (List.filter f l) (List.filter f l').
Proof using . ltac2:(PinC.pin_clear []).
  intros A f l l' HP. induction HP as [|x l l' HP IH|x y l|l l' l'' H1 IH1 H2 IH2]; cbn.
  - constructor.
  - destruct (f x); [apply perm_skip|]; exact IH.
  - destruct (f y), (f x); try apply perm_swap; try apply perm_skip; apply Permutation_refl.
  - eapply Permutation_trans; eassumption.
Qed.
Lemma zsizes_perm : forall l l', Permutation l l' -> zsizes l = zsizes l'.
Proof using . ltac2:(PinC.pin_clear []). intros l l' HP. induction HP; cbn; lia. Qed.
Lemma zsizes_filter_le : forall f l, Forall (fun e => 0 <= snd e) l -> zsizes (List.filter f l) <= zsizes l.
Proof using . ltac2:(PinC.pin_clear []). induction l as [|e l IH]; intros HF; cbn; [lia|]. apply Forall_cons_iff in HF
  as [He HF]. specialize (IH HF). destruct (f e); cbn; lia. Qed.
Lemma filter_none : forall {A} (f : A -> bool) l, Forall (fun x => f x = false) l -> List.filter f l = [].
Proof using . ltac2:(PinC.pin_clear []). induction l as [|x l IH]; intros HF; cbn; [reflexivity|]. apply Forall_cons_iff
  in HF as [Hx HF]. rewrite Hx. apply IH. exact HF. Qed.
Lemma zsizes_zent_went : forall ch, Forall (fun e => 0 <= snd e < 2^64) ch -> Forall (fun e => 0 <= fst e < 2^64) ch ->
  zsizes (map zent (map went ch)) = zsum2 ch.
Proof using . ltac2:(PinC.pin_clear []).
  induction ch as [|[mb ms] ch IH]; intros H1 H2; cbn -[Z_to_bv bv_unsigned Z.pow]; [reflexivity|].
  apply Forall_cons_iff in H1 as [A1 H1]. apply Forall_cons_iff in H2 as [A2 H2]. cbn [fst snd] in A1, A2.
  rewrite unsigned_lit by lia. rewrite (IH H1 H2). reflexivity.
Qed.

Lemma achunks_all_chunks : forall pc pb st ch, In ch (achunks st) -> In ch (all_chunks pc pb st).
Proof using . ltac2:(PinC.pin_clear []).
  intros pc pb st ch Hin. unfold achunks, all_chunks, live_chunks, qchunks, qbatches in *.
  apply in_app_iff. right. apply in_app_iff in Hin as [Hin|Hin]; apply in_app_iff; [left; exact Hin| right].
  apply in_flat_map in Hin as (b & Hb & Hin). apply in_flat_map. exists b. split; [|exact Hin]. apply in_app_iff. right. exact Hb.
Qed.

Lemma grant_avoids : forall pc pb st mo z len,
  INV pc pb st mo -> 0 < z -> 0 < len -> z + len <= ATOP ->
  region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 z) (Z_to_bv 64 len) = true ->
  avoids_all z len (RESV ++ asec_ranges st) = true.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb st mo z len HI Hz Hlen Hce Hrf.
  pose proof HI as [HA HM]. pose proof HM as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & MT & L0 & HPm & HS & HB).
  pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HRC).
  destruct (INV_atop _ _ _ _ HI) as [[AT1 AT2] AT3]. unfold ACEIL, ATOP_MAX in AT1, AT2.
  assert (ZL : 0 <= z < 2^64 /\ 0 <= len < 2^64) by lia.
  assert (RF : forall e, In e (vm_reserved (m_vmmaps mo) ++ L0 ++ map went (CH pc pb st)) ->
               z + len <= bv_unsigned (fst e) \/ bv_unsigned (fst e) + bv_unsigned (snd e) <= z).
  { intros [b sz] He. pose proof (region_free_In _ _ _ b sz Hrf) as X. rewrite !unsigned_lit in X by lia. cbn [fst snd]. apply X.
    apply in_app_iff in He as [He|He]; apply in_app_iff; [left; exact He| right].
    eapply Permutation_in; [apply Permutation_sym; exact HPm| exact He]. }
  unfold avoids_all. apply forallb_forall. intros [lo hi] Hin. unfold iv_clear. cbn [fst snd].
  apply in_app_iff in Hin as [Hin|Hin].
  -
    destruct (proj1 (Forall_forall _ _) HRC _ Hin) as (e & He & C1 & C2). cbn [fst snd] in C1, C2.
    specialize (RF e ltac:(rewrite app_assoc; apply in_app_iff; left; exact He)).
    apply orb_true_iff. destruct RF as [X|X]; [left| right]; apply Z.leb_le; lia.
  -
    unfold asec_ranges in Hin. apply in_flat_map in Hin as (ch & Hch & Hin).
    destruct ch as [c n|mb ms n]; cbn in Hin; [destruct Hin|]. destruct Hin as [E|[]]. injection E as <- <-.
    pose proof (achunks_all_chunks pc pb st _ Hch) as Hall.
    assert (HinCH : In (mb, ms) (CH pc pb st)).
    { unfold CH, secs. apply in_flat_map. exists (CSec mb ms n). split; [exact Hall| cbn; left; reflexivity]. }
    destruct HA as (_ & HW & _). pose proof (proj1 (Forall_forall _ _) HW _ Hall) as Hwf. cbn in Hwf.
    destruct Hwf as (Hn' & Hms & Hwf). pose proof (sec_map_size_bounds n ltac:(lia)). unfold LS_LO, KHIGH, ACEIL in Hwf.
    specialize (RF (went (mb, ms)) ltac:(apply in_app_iff; right; apply in_app_iff; right; apply in_map; exact HinCH)).
    unfold went in RF. cbn [fst snd] in RF. rewrite !unsigned_lit in RF by lia.
    apply orb_true_iff. destruct RF as [X|X]; [left| right]; apply Z.leb_le; lia.
Qed.

Lemma large_alloc_ok : forall R (P : R -> Model -> Prop) pc pb st n (k : astate -> option achunk -> AM R) mo,
  INV pc pb st mo -> 64512 < n <= 2^29 ->
  W pc pb st + 2 * n + 128 <= WCAP -> zlen (CH pc pb st) <= 5330 ->
  (forall st' mo' mb, INV (CSec mb (sec_map_size n) n :: pc) pb st' mo' ->
      (st' = set_nsec (a_nsec st + 1) st \/ st' = set_nres (a_nres st + K_CHUNKS_BLOCK) (set_nsec (a_nsec st + 1) st)) ->
      atot (k st' (Some (CSec mb (sec_map_size n) n))) mo' P) ->
  atot (large_alloc ATOP RESV st n k) mo P.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros R P pc pb st n k mo HI Hn HSB HSL Hk.
  destruct (INV_atop _ _ _ _ HI) as [[AT1 AT2] AT3]. unfold ACEIL, ATOP_MAX in AT1, AT2.
  pose proof (sec_map_size_bounds n ltac:(lia)) as SB.
  assert (MSA : sec_map_size n mod 4096 = 0).
  { unfold sec_map_size, rup, PG. match goal with |- ?x mod 4096 = 0 => replace x with ((((needed_size n + 4096 - 1) / 4096) + 1) * 4096) by lia end. apply Z_mod_mult. }
  unfold large_alloc. unfold ev. apply atotal_vis.
  { apply (INV_grant_aok pc pb st mo n HI ltac:(lia)); [unfold vroomL; lia| lia]. }
  intros z mo' Hpost. cbn [apost] in Hpost. rewrite Z.eqb_refl in Hpost.
  assert (ML : mmap_len (sec_map_size n) = sec_map_size n) by (apply mmap_len_id; lia). rewrite ML in Hpost.
  destruct Hpost as (Z1 & Z2 & Z3 & Z4 & ->).
  assert (RUP : rup (sec_map_size n) PG = sec_map_size n).
  { unfold rup, PG. pose proof (Z.div_mod (sec_map_size n) 4096 ltac:(lia)) as Hd. rewrite MSA in Hd.
    replace (sec_map_size n + 4096 - 1) with (sec_map_size n / 4096 * 4096 + 4095) by lia. rewrite Z.div_add_l by lia. change (4095/4096) with 0. lia. }
  assert (Hok : mmap_answer_ok ATOP (sec_map_size n) z = true).
  { unfold mmap_answer_ok. rewrite RUP. apply orb_true_iff. right. unfold TWO64, PG.
    rewrite (proj2 (Z.ltb_lt 0 z)) by lia. rewrite Z1. cbn [Z.eqb andb]. rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
  rewrite Hok. cbn [negb]. rewrite is_err_small by (unfold TWO64; lia).
  pose proof (grant_range pc pb st mo z (sec_map_size n) HI Z2 ltac:(lia) Z3 Z4) as Hrange.
  pose proof (grant_avoids pc pb st mo z (sec_map_size n) HI Z2 ltac:(lia) Z3 Z4) as HAV.
  rewrite HAV. cbn [andb negb].
  set (ch := CSec z (sec_map_size n) n).
  set (st1 := set_nsec (a_nsec st + 1) st).
  assert (HI1 : INV (ch :: pc) pb st1 (grant_model mo z (sec_map_size n))).
  { destruct HI as [HA HM]. split.
    - unfold AINV in *. destruct HA as (HC & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
      unfold st1. cbn [a_qloc_bytes a_qloc a_qglob_bytes a_qglob a_nsec a_nres a_live a_next a_space_beg a_ptr_array set_nsec a_cinit] in *.
      rewrite all_chunks_set_nsec, all_chunks_cons.
      change (qbatches pb (set_nsec (a_nsec st + 1) st)) with (qbatches pb st).
      change (CH (ch :: pc) pb (set_nsec (a_nsec st + 1) st)) with (sec_of ch ++ CH pc pb st).
      split. { intros c Hc. pose proof (HC c Hc) as X. unfold cls_inv in *. unfold get_cls, max_count in *. cbn [a_cls a_cinit set_nsec] in *.
               rewrite all_chunks_set_nsec, all_chunks_cons, cntP_cons. cbn [is_prim_of]. change (qbatches pb (set_nsec (a_nsec st + 1) st)) with (qbatches pb st). rewrite Z.add_0_l. exact X. }
      split. { constructor; [|exact H2]. cbn. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exact Hrange. }
      split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
      split. { unfold ch. cbn [sec_of app]. rewrite zlen_cons. lia. }
      split; [exact H7|]. split; [exact H8|]. unfold live_budget, live_chunks in *. cbn [a_live set_nsec]. exact H9.
    - unfold st1. change (CH (ch :: pc) pb (set_nsec (a_nsec st + 1) st)) with ((z, sec_map_size n) :: CH pc pb st).
      apply (AMI_mono _ st); try reflexivity; try (unfold commit_bytes, csum, get_cls; cbn; lia).
      apply AMI_grant; auto; lia. }
  destruct (Z.eqb_spec (a_nsec st) (a_nres st)) as [Heq|Hne].
  2:{ apply Hk; [exact HI1| left; reflexivity]. }
  destruct HI as [HA HM]. pose proof HA as (_ & _ & _ & _ & _ & Hnsec & Hres & _).
  assert (Hres0 : a_nres st = 0) by (destruct Hres as [?|E]; [assumption|]; rewrite E in Heq; unfold K_CHUNKS_BLOCK in Heq; lia).
  rewrite Hres0 in Hk |- *. destruct (Z.ltb_spec K_PTRARR_RESERVE (8 * (0 + K_CHUNKS_BLOCK))) as [X|_]; [unfold K_PTRARR_RESERVE, K_CHUNKS_BLOCK in X; lia|].
  destruct (INV_ptr _ _ _ _ HI1) as (HinP & P2 & PRF). unfold st1 in HinP, P2, PRF. cbn [a_ptr_array set_nsec] in HinP, P2, PRF.
  destruct (AINV_geom _ _ _ HA) as (_ & _ & G3 & G4).
  rewrite Z.mul_0_r, Z.add_0_r.
  assert (HBS : B (went (a_ptr_array st, PTR_SZ)) = a_ptr_array st /\ S (went (a_ptr_array st, PTR_SZ)) = PTR_SZ).
  { unfold B, S, went. cbn [fst snd]. unfold ACEIL, PTR_SZ, KHIGH in *. rewrite !unsigned_lit by lia. lia. }
  destruct HBS as [HB1 HS1].
  apply atotal_vis.
  { apply (INV_fixed_aok _ _ _ _ (went (a_ptr_array st, PTR_SZ)) _ _ HI1); auto; try lia.
    - rewrite HB1, HS1. unfold K_PTRARR_COMMIT, PTR_SZ. lia.
    -
      apply (region_free_sub _ (a_ptr_array st) PTR_SZ); [exact PRF| | | | |]; unfold K_PTRARR_COMMIT, PTR_SZ in *; lia.
    - unfold K_PTRARR_COMMIT. lia.
    - unfold vroomL. rewrite (W_same (ch :: pc) pb st st1) by reflexivity. rewrite W_cons. unfold ch. cbn [chunk_size]. lia. }
  intros z2 mo2 Hpost2. cbn [apost] in Hpost2.
  assert (Hpz : (a_ptr_array st =? 0) = false) by (apply Z.eqb_neq; lia). rewrite Hpz in Hpost2. destruct Hpost2 as [-> ->].
  rewrite fixed_answer_ok_self. cbn [negb]. rewrite is_err_small by (unfold TWO64, ACEIL, KHIGH, PTR_SZ in *; lia).
  apply Hk; [| right; reflexivity].
  assert (ML2 : mmap_len K_PTRARR_COMMIT = K_PTRARR_COMMIT) by reflexivity. rewrite ML2.
  destruct HI1 as [HA1 HM1]. split.
  - unfold AINV in *. destruct HA1 as (HC & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
    unfold st1 in *. cbn [a_qloc_bytes a_qloc a_qglob_bytes a_qglob a_nsec a_nres a_live a_next a_space_beg a_ptr_array set_nsec set_nres a_cinit] in *.
    change (all_chunks (ch :: pc) pb (set_nres (0 + K_CHUNKS_BLOCK) (set_nsec (a_nsec st + 1) st))) with (all_chunks (ch :: pc) pb (set_nsec (a_nsec st + 1) st)).
    change (qbatches pb (set_nres (0 + K_CHUNKS_BLOCK) (set_nsec (a_nsec st + 1) st))) with (qbatches pb (set_nsec (a_nsec st + 1) st)).
    change (CH (ch :: pc) pb (set_nres (0 + K_CHUNKS_BLOCK) (set_nsec (a_nsec st + 1) st))) with (CH (ch :: pc) pb (set_nsec (a_nsec st + 1) st)).
    split. { intros c Hc. pose proof (HC c Hc) as X. unfold cls_inv in *. unfold get_cls, max_count in *. cbn [a_cls a_cinit set_nsec set_nres] in *. exact X. }
    repeat (split; [assumption|]). split; [right; lia|]. split; [exact H8|]. unfold live_budget, live_chunks in *. cbn [a_live set_nsec set_nres] in *. exact H9.
  - change (CH (ch :: pc) pb (set_nres (0 + K_CHUNKS_BLOCK) st1)) with (CH (ch :: pc) pb st1).
    apply (AMI_commit _ st1 _ _ (went (a_ptr_array st, PTR_SZ))); auto; try lia.
    + rewrite HB1, HS1. unfold K_PTRARR_COMMIT, PTR_SZ. lia.
    + unfold K_PTRARR_COMMIT. lia.
    + unfold st1, commit_bytes, csum, get_cls. cbn. unfold K_CHUNKS_BLOCK, K_PTRARR_COMMIT. lia.
Qed.

Definition mkch (n mb ms : Z) : achunk := if is_primary n then CPrim (class_id (needed_size n)) n else CSec mb ms n.

Definition csig (ch : achunk) : Z + Z := match ch with CPrim c _ => inl c | CSec _ _ n => inr n end.
Lemma live_budget_list_sig : forall ch ch' L, csig ch = csig ch' -> live_budget_list (ch :: L) -> live_budget_list (ch' :: L).
Proof using . ltac2:(PinC.pin_clear []).
  intros ch ch' L Hs (B1 & B2 & B3). unfold live_budget_list.
  destruct ch as [c n|mb ms n], ch' as [c' n'|mb' ms' n']; cbn in Hs; try discriminate; injection Hs as E; subst.
  - split; [|split; assumption]. intros c Hc. specialize (B1 c Hc). rewrite cntP_cons in *. cbn [is_prim_of] in *. exact B1.
  - split; [|split]. { intros c Hc. specialize (B1 c Hc). rewrite cntP_cons in *. cbn [is_prim_of] in *. exact B1. }
    { rewrite secs_cons, zlen_app in *. cbn [sec_of] in *. unfold zlen in *. cbn [length] in *. lia. }
    { cbn [secbytes] in *. lia. }
Qed.

Lemma sec_map_size_ge : forall n, 64512 < n -> n + 8192 <= sec_map_size n.
Proof using . ltac2:(PinC.pin_clear []).
  intros n Hn. unfold sec_map_size, needed_size. rewrite large_not_primary by lia. unfold needed0, rounded_size.
  assert (Hr : rz_size n = 2048) by (unfold rz_size, rz_log; repeat (rewrite (proj2 (Z.leb_gt _ _)) by lia); reflexivity). rewrite Hr.
  pose proof (rup_ge (Z.max n 8) 8 ltac:(lia)). pose proof (rup_ge (rup (Z.max n 8) 8 + 2048 + 2048) PG ltac:(unfold PG; lia)). unfold PG in *. lia.
Qed.

Lemma not_primary_large : forall n, 0 <= n -> is_primary n = false -> 64512 < n.
Proof using . ltac2:(PinC.pin_clear []).
  intros n Hn Hp. destruct (Z_lt_dec 64512 n); [lia|]. rewrite is_primary_iff in Hp by lia. apply Z.leb_gt in Hp. lia.
Qed.

Definition malloc_post (st : astate) (n : Z) (r : astate * option AsanCtrl.aptr) (mo' : Model) : Prop :=
  exists ch, snd r = Some (a_next st) /\ INV [] [] (fst r) mo' /\ a_live (fst r) = <[a_next st := ch]> (a_live st)
  /\ (a_live st) !! (a_next st) = None /\ chunk_size ch = n
  /\ a_qloc_bytes (fst r) = a_qloc_bytes st /\ a_qglob_bytes (fst r) = a_qglob_bytes st /\ a_qloc (fst r) = a_qloc st /\ a_qglob (fst r) = a_qglob st.

Theorem amalloc_core : forall st mo n,
  INV [] [] st mo -> a_qloc_bytes st <= Q_CACHE -> a_qglob_bytes st <= Q_MAX -> 0 <= n <= 2^29 ->
  (forall mb ms, live_budget_list (mkch n mb ms :: live_chunks st)) ->
  W [] [] st + 2 * n + 128 <= WCAP ->
  vroom [] [] st ->
  atot (amalloc ATOP RESV st n) mo (malloc_post st n).
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros st mo n HI Hql Hqg Hn HLB HWR HVR.
  pose proof HI as [HA HM].
  assert (Hnone : (a_live st) !! (a_next st) = None).
  { destruct ((a_live st) !! (a_next st)) as [ch0|] eqn:E; [|reflexivity]. exfalso.
    destruct HA as (_ & _ & _ & _ & _ & _ & _ & Hid & _). specialize (Hid _ _ E). lia. }
  assert (HQB : bsum (qbatches [] st) <= 2^28 + 2^22).
  { unfold qbatches. cbn [app]. rewrite bsum_app. destruct HA as (_ & _ & _ & Hq1 & Hq2 & _). unfold Q_CACHE, Q_MAX in *. lia. }
  destruct (CH_bounds [] [] st HA ltac:(lia) ltac:(unfold zlen; cbn; lia) ltac:(cbn; lia)) as [HCL HCS].
  assert (HCL2 : zlen (CH [] [] st) <= 5330).
  { destruct (CH_bounds_gen [] [] st (2^28 + 2^22) HA HQB ltac:(lia) ltac:(unfold zlen; cbn; lia) ltac:(cbn; lia)) as [X _]. lia. }
  assert (Hns : needed_size n <= 2^40).
  { unfold needed_size, needed0, rounded_size. pose proof (rup_le (Z.max n 8) 8 ltac:(lia)).
    pose proof (rz_log_range n) as Hrl.
    assert (0 <= rz_size n <= 2048).
    { unfold rz_size. rewrite Z.shiftl_mul_pow2 by lia. change 2048 with (16 * 2^7).
      split. apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg; lia]. apply Z.mul_le_mono_nonneg_l; [lia|apply Z.pow_le_mono_r; lia]. }
    destruct (is_primary n); lia. }
  unfold amalloc. destruct (Z.ltb_spec (2^40) n); [lia|]. destruct (Z.ltb_spec (2^40) (needed_size n)); [lia|]. cbn [orb].
  destruct (is_primary n) eqn:Hp.
  -
    pose proof (primary_class_facts n ltac:(lia) Hp) as F. cbv zeta in F. destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
    set (c := class_id (needed_size n)) in *.
    apply (cache_alloc_ok _ _ [] [] st c n _ mo HI ltac:(lia) Hp eq_refl).
    + eapply room_of_AINV; eauto; try lia. unfold cntP, zlen. cbn. lia.
    + exact HVR.
    + intros st' mo' HI' HSB'.
      assert (HF : a_live st' = a_live st /\ a_next st' = a_next st /\ a_qloc_bytes st' = a_qloc_bytes st /\ a_qglob_bytes st' = a_qglob_bytes st /\ a_qloc st' = a_qloc st /\ a_qglob st' = a_qglob st).
      { destruct HSB' as [X|X]; destruct X as (_&_&_&_&_&Hl&Hnx&Hq1&Hqb1&Hq2&Hqb2&_); [repeat split; assumption|].
        unfold init_cache in *; destruct (a_cinit st); cbn in *; repeat split; assumption. }
      destruct HF as (E1 & E2 & E3 & E4 & E5 & E6).
      cbv beta iota. apply atotal_ret. exists (CPrim c n). cbn [fst snd]. rewrite E2, E1.
      split; [reflexivity|]. split.
      { rewrite <- E1, <- E2. apply INV_hand_to_live; [exact HI'|]. unfold live_chunks. rewrite E1. specialize (HLB 0 0). unfold mkch in HLB. rewrite Hp in HLB. exact HLB. }
      repeat split; auto.
  -
    pose proof (not_primary_large n ltac:(lia) Hp) as Hbig. pose proof (sec_map_size_bounds n ltac:(lia)) as SB. pose proof (sec_map_size_ge n Hbig) as SG.
    apply (large_alloc_ok _ _ [] [] st n _ mo HI ltac:(lia) ltac:(lia) HCL2).
    intros st' mo' mb HI' Hst'.
    assert (HF : a_live st' = a_live st /\ a_next st' = a_next st /\ a_qloc_bytes st' = a_qloc_bytes st /\ a_qglob_bytes st' = a_qglob_bytes st /\ a_qloc st' = a_qloc st /\ a_qglob st' = a_qglob st).
    { destruct Hst' as [-> | ->]; repeat split; reflexivity. }
    destruct HF as (E1 & E2 & E3 & E4 & E5 & E6).
    cbv beta iota. cbn [chunk_user_beg].
    pose proof HI' as [HA' HM']. pose proof HA' as (_ & HW' & _). rewrite all_chunks_cons in HW'. apply Forall_cons_iff in HW' as [Hwf _].
    cbn in Hwf. destruct Hwf as (_ & _ & Hal & Hmb & Hrange).
    assert (Hland : 0 <= Z.land n (Z.lnot 7) <= n).
    { rewrite <- Z.ldiff_land. change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
      rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. pose proof (Z.div_mod n (2^3) ltac:(lia)). pose proof (Z.mod_pos_bound n (2^3) ltac:(lia)). lia. }
    assert (Hrz : rz_size n = 2048) by (unfold rz_size, rz_log; repeat (rewrite (proj2 (Z.leb_gt _ _)) by lia); reflexivity).
    rewrite Hrz. unfold PG.
    apply (poison0_ok _ _ [CSec mb (sec_map_size n) n] [] st' _ mo'); auto; try lia.
    + rewrite CH_cons. cbn [sec_of app zsum2 snd].
      replace (CH [] [] st') with (CH [] [] st) by (unfold CH, all_chunks, live_chunks, qbatches; rewrite E1, E5, E6; reflexivity). lia.
    + intros mo'' HI''. apply atotal_ret. exists (CSec mb (sec_map_size n) n). cbn [fst snd]. rewrite E2, E1.
      split; [reflexivity|]. split.
      { rewrite <- E1, <- E2. apply INV_hand_to_live; [exact HI''|]. unfold live_chunks. rewrite E1. specialize (HLB mb (sec_map_size n)). unfold mkch in HLB. rewrite Hp in HLB. exact HLB. }
      repeat split; auto.
Qed.

End WithResv.
End AsanTotal.

Module AsanFree.
(* AsanFree: free of the ASan allocator is total.  [afree_core]: from a state in which the invariant [INV] holds,
   with room in the quarantine, the free of a live block ends with the block gone from the live ones and the invariant
   again ([free_post]). *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import AcctCore.
Import BackingAlgebra.
Import STree AsanCtrl AsanCtrlProps SizeHist Gap AsanInv AsanModel.AsanBudget.
Import AsanTotalCore AsanNodeSem AsanTotal.
Import AsanModel.AsanVol.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section WithResv.
Context {RESV : list (Z * Z)} {ATOP : Z}.
Local Notation INV := (AsanInv.INV RESV ATOP).
Local Notation AMI := (AsanInv.AMI RESV ATOP).
Local Notation AINV := (AsanInv.AINV ATOP).
Local Notation aok := (AsanNodeSem.aok ATOP).
Local Notation apost := (AsanNodeSem.apost ATOP).
Local Notation atot := (atotal aok apost).
Local Notation chunk_wf := (AsanInv.chunk_wf ATOP).

Local Ltac cproj := cbn [c_mapped_user c_allocated_user c_num_freed c_mapped_free_array c_count
                         cls_set_allocated_user cls_set_num_freed cls_set_mapped_free_array cls_set_mapped_user cls_set_count negb].

Definition nq (st : astate) : Z := zlen (qchunks (a_qloc st ++ a_qglob st)).

Definition qframe (st st' : astate) : Prop :=
  a_live st' = a_live st /\ a_next st' = a_next st /\ a_qloc st' = a_qloc st /\ a_qloc_bytes st' = a_qloc_bytes st
  /\ a_qglob st' = a_qglob st /\ a_qglob_bytes st' = a_qglob_bytes st /\ a_space_beg st' = a_space_beg st /\ a_ptr_array st' = a_ptr_array st.
Lemma qframe_refl : forall st, qframe st st. Proof using . ltac2:(PinC.pin_clear []). intros. unfold qframe. repeat
  split; reflexivity. Qed.
Lemma qframe_trans : forall a b c, qframe a b -> qframe b c -> qframe a c.
Proof using . ltac2:(PinC.pin_clear []). intros a b c (A1&A2&A3&A4&A5&A6&A7&A8) (B1&B2&B3&B4&B5&B6&B7&B8). unfold
  qframe. repeat split; congruence. Qed.
Lemma qframe_same_but : forall c st st', same_but c st st' -> qframe st st'.
Proof using . ltac2:(PinC.pin_clear []). intros c st st' (H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12). unfold qframe. repeat
  split; assumption. Qed.
Lemma qframe_init_cache : forall st, qframe st (init_cache st).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold qframe, init_cache. destruct (a_cinit st); repeat split;
  reflexivity. Qed.
Lemma qframe_lists : forall pc pb st st', qframe st st' ->
  all_chunks pc pb st' = all_chunks pc pb st /\ qbatches pb st' = qbatches pb st /\ CH pc pb st' = CH pc pb st.
Proof using . ltac2:(PinC.pin_clear []). intros pc pb st st' (H1&H2&H3&H4&H5&H6&_). unfold CH, all_chunks, qbatches,
  live_chunks. rewrite H1, H3, H5. repeat split; reflexivity. Qed.


Lemma large_dealloc_ok : forall R (P : R -> Model -> Prop) pc pb st mb ms n (k : astate -> AM R) mo,
  INV (CSec mb ms n :: pc) pb st mo ->
  zsum2 (CH (CSec mb ms n :: pc) pb st) <= 2^35 ->
  (forall mo', INV pc pb (set_nsec (a_nsec st - 1) st) mo' -> atot (k (set_nsec (a_nsec st - 1) st)) mo' P) ->
  atot (large_dealloc st mb ms k) mo P.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros R P pc pb st mb ms n k mo HI HSB Hk.
  destruct (INV_atop _ _ _ _ HI) as [[AT1 AT2] AT3]. unfold ACEIL, ATOP_MAX in AT1, AT2.
  pose proof HI as [HA HM]. pose proof HA as (_ & HW & _). rewrite all_chunks_cons in HW. apply Forall_cons_iff in HW as [Hwf _].
  cbn in Hwf. destruct Hwf as (Hn & -> & Hal & Hmb & Hrange).
  pose proof (sec_map_size_bounds n ltac:(lia)) as SB.
  assert (MSA : sec_map_size n mod 4096 = 0).
  { unfold sec_map_size, rup, PG. match goal with |- ?x mod 4096 = 0 => replace x with ((((needed_size n + 4096 - 1) / 4096) + 1) * 4096) by lia end. apply Z_mod_mult. }
  unfold large_dealloc.
  apply (poison0_ok _ _ (CSec mb (sec_map_size n) n :: pc) pb st _ mo mb (sec_map_size n) HI ltac:(lia) ltac:(lia) Hrange HSB).
  intros mo1 HI1. unfold ev. apply atotal_vis.
  { apply (INV_munmap_aok _ _ _ _ mb (sec_map_size n) HI1); try lia.
    - rewrite CH_cons. cbn. left. reflexivity.
    - unfold LS_LO, ACEIL in *. lia. }
  intros z mo2 Hpost. cbn [apost] in Hpost. destruct Hpost as [-> ->]. rewrite Z.eqb_refl.
  apply Hk.
  assert (ML : mmap_len (sec_map_size n) = sec_map_size n) by (apply mmap_len_id; lia). rewrite ML.
  destruct HI1 as [HA1 HM1]. split.
  - unfold AINV in *. destruct HA1 as (HC & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
    cbn [a_qloc_bytes a_qloc a_qglob_bytes a_qglob a_nsec a_nres a_live a_next a_space_beg a_ptr_array set_nsec a_cinit] in *.
    rewrite all_chunks_set_nsec. change (qbatches pb (set_nsec (a_nsec st - 1) st)) with (qbatches pb st).
    change (CH pc pb (set_nsec (a_nsec st - 1) st)) with (CH pc pb st).
    rewrite all_chunks_cons in *. rewrite CH_cons in H6. cbn [sec_of app] in H6. rewrite zlen_cons in H6.
    split. { intros c Hc. pose proof (HC c Hc) as X. unfold cls_inv in *. unfold get_cls, max_count in *. cbn [a_cls a_cinit set_nsec] in *.
             rewrite all_chunks_set_nsec. rewrite all_chunks_cons, cntP_cons in X. cbn [is_prim_of] in X.
             change (qbatches pb (set_nsec (a_nsec st - 1) st)) with (qbatches pb st). rewrite Z.add_0_l in X. exact X. }
    split. { apply Forall_cons_iff in H2 as [_ H2]. exact H2. }
    split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [lia|]. split; [exact H7|]. split; [exact H8|].
    unfold live_budget, live_chunks in *. cbn [a_live set_nsec]. exact H9.
  - change (CH pc pb (set_nsec (a_nsec st - 1) st)) with (CH pc pb st).
    rewrite CH_cons in HM1. cbn [sec_of app] in HM1.
    apply (AMI_munmap [] (CH pc pb st) st); auto; try lia; try (unfold LS_LO, ACEIL in *; lia).
    unfold commit_bytes, csum, get_cls. cbn. lia.
Qed.


Lemma zsum2_perm : forall l l', Permutation l l' -> zsum2 l = zsum2 l'.
Proof using . ltac2:(PinC.pin_clear []). intros l l' HP. induction HP; cbn; lia. Qed.

Lemma AINV_requeue : forall pc pb pb' st ql lb qg gb,
  AINV pc pb st ->
  Permutation (qchunks (pb' ++ ql ++ qg)) (qchunks (qbatches pb st)) ->
  zlen (pb' ++ ql ++ qg) = zlen (qbatches pb st) ->
  Forall batch_wf (pb' ++ ql ++ qg) -> lb = bsum ql -> gb = bsum qg ->
  AINV pc pb' (set_qglob qg gb (set_qloc ql lb st)).
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pb pb' st ql lb qg gb HA HP HL HB Hlb Hgb. unfold AINV in *.
  destruct HA as (HC & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13).
  cbn [a_qloc_bytes a_qloc a_qglob_bytes a_qglob a_nsec a_nres a_live a_next a_space_beg a_ptr_array set_qglob set_qloc a_cinit] in *.
  assert (Hq : qbatches pb' (set_qglob qg gb (set_qloc ql lb st)) = pb' ++ ql ++ qg) by reflexivity.
  assert (HPa : Permutation (all_chunks pc pb' (set_qglob qg gb (set_qloc ql lb st))) (all_chunks pc pb st)).
  { unfold all_chunks. rewrite Hq. unfold live_chunks. cbn [a_live set_qglob set_qloc]. apply Permutation_app_head. apply Permutation_app_head. exact HP. }
  rewrite Hq.
  split. { intros c Hc. pose proof (HC c Hc) as X. unfold cls_inv in *. unfold get_cls, max_count in *. cbn [a_cls a_cinit set_qglob set_qloc] in *.
           rewrite Hq. rewrite (cntP_perm c _ _ HPa). unfold nbatch in *. rewrite HL. exact X. }
  split. { eapply Permutation_Forall; [apply Permutation_sym; exact HPa| exact H2]. }
  split; [exact HB|]. split; [exact Hlb|]. split; [exact Hgb|].
  split. { rewrite H6. unfold CH, zlen. f_equal. apply Permutation_length. apply secs_perm. apply Permutation_sym. exact HPa. }
  split; [exact H7|]. split; [exact H8|]. split; [exact H9|]. split; [exact H10|]. split; [exact H11|]. split; [exact H12|].
  unfold live_budget, live_chunks in *. cbn [a_live set_qglob set_qloc]. exact H13.
Qed.

Lemma INV_requeue : forall pc pb pb' st ql lb qg gb mo,
  INV pc pb st mo ->
  Permutation (qchunks (pb' ++ ql ++ qg)) (qchunks (qbatches pb st)) ->
  zlen (pb' ++ ql ++ qg) = zlen (qbatches pb st) ->
  Forall batch_wf (pb' ++ ql ++ qg) -> lb = bsum ql -> gb = bsum qg ->
  INV pc pb' (set_qglob qg gb (set_qloc ql lb st)) mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pb pb' st ql lb qg gb mo [HA HM] HP HL HB Hlb Hgb. split; [eapply AINV_requeue; eauto|].
  apply (AMI_perm (CH pc pb st)).
  - unfold CH. apply secs_perm. unfold all_chunks. change (qbatches pb' (set_qglob qg gb (set_qloc ql lb st))) with (pb' ++ ql ++ qg).
    unfold live_chunks. cbn [a_live set_qglob set_qloc]. apply Permutation_app_head. apply Permutation_app_head. apply Permutation_sym. exact HP.
  - apply (AMI_mono _ st); auto. unfold commit_bytes, csum, get_cls. cbn. lia.
Qed.

Definition shell : achunk := CPrim K_BATCH_CLASS 7000.
Lemma shell_class : class_id (needed_size 7000) = K_BATCH_CLASS. Proof using . ltac2:(PinC.pin_clear []). vm_compute.
  reflexivity. Qed.
Lemma shell_wf : chunk_wf shell. Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]). cbn -[class_id needed_size]. split;
  [lia|]. symmetry. exact shell_class. Qed.

Lemma INV_open_batch : forall pc b pb st mo,
  INV pc (b :: pb) st mo -> INV (rev (b_chunks b) ++ shell :: pc) pb st mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc b pb st mo [HA HM].
  assert (HPa : Permutation (all_chunks (rev (b_chunks b) ++ shell :: pc) pb st) (shell :: all_chunks pc (b :: pb) st)).
  { unfold all_chunks. rewrite qbatches_cons, qchunks_cons. rewrite <- !app_assoc. cbn [app].
    eapply Permutation_trans. { apply Permutation_app_tail. apply Permutation_sym. apply Permutation_rev. }
    rewrite (app_assoc pc). rewrite (app_assoc pc (live_chunks st)).
    eapply Permutation_trans; [apply Permutation_sym; apply Permutation_middle|]. apply perm_skip.
    apply Permutation_app_swap_app. }
  split.
  - unfold AINV in *. destruct HA as (HC & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
    rewrite qbatches_cons in *.
    split. { intros c Hc. pose proof (HC c Hc) as X. unfold cls_inv in *. rewrite (cntP_perm c _ _ HPa), cntP_cons. cbn [is_prim_of shell].
             unfold nbatch in *. rewrite qbatches_cons, zlen_cons in X.
             destruct (Z.eqb_spec c K_BATCH_CLASS) as [->|Hne].
             { replace (K_BATCH_CLASS =? K_BATCH_CLASS) with true by reflexivity. lia. }
             replace (K_BATCH_CLASS =? c) with false by (symmetry; apply Z.eqb_neq; lia). lia. }
    split. { eapply Permutation_Forall; [apply Permutation_sym; exact HPa|]. constructor; [apply shell_wf| exact H2]. }
    split. { apply Forall_cons_iff in H3 as [_ H3]. exact H3. }
    split; [exact H4|]. split; [exact H5|].
    split. { rewrite H6. unfold CH, zlen. f_equal. symmetry. etransitivity. { apply Permutation_length. apply secs_perm. exact HPa. } reflexivity. }
    exact (conj H7 (conj H8 H9)).
  - apply (AMI_perm (CH pc (b :: pb) st)); [| exact HM]. unfold CH. etransitivity; [| apply secs_perm; apply Permutation_sym; exact HPa]. cbn. apply Permutation_refl.
Qed.


Lemma merge_batches_spec : forall rest cur,
  Forall batch_wf (cur :: rest) ->
  let '(l, ex, exb) := merge_batches cur rest in
  Permutation (qchunks (l ++ ex)) (qchunks (cur :: rest)) /\ zlen (l ++ ex) = zlen (cur :: rest)
  /\ bsum l + exb = bsum (cur :: rest) /\ bsum ex = exb /\ Forall batch_wf (l ++ ex) /\ 0 <= exb.
Proof using . ltac2:(PinC.pin_clear []).
  induction rest as [|nx rest IH]; intros cur HB.
  - cbn [merge_batches]. rewrite app_nil_r. cbn [bsum]. rewrite zlen_cons, zlen_nil. repeat split; auto; lia.
  - cbn [merge_batches]. apply Forall_cons_iff in HB as [Hc HB]. pose proof HB as HB0. apply Forall_cons_iff in HB as [Hn HB].
    destruct (Z.leb_spec (b_count cur + b_count nx) Q_BATCH) as [Hle|Hgt].
    + set (cur' := mkABatch (b_count cur + b_count nx) (b_size cur + (b_size nx - Q_BATCH_BYTES)) (b_chunks nx ++ b_chunks cur)).
      assert (Hc' : batch_wf cur').
      { destruct Hc as (C1 & C2 & C3 & C4). destruct Hn as (N1 & N2 & N3 & N4). unfold batch_wf, cur'. cbn [b_count b_size b_chunks].
        rewrite zlen_app, zsumc_app. repeat split; try lia. apply Forall_app; split; assumption. }
      specialize (IH cur' ltac:(constructor; assumption)). destruct (merge_batches cur' rest) as [[l ex] exb]. destruct IH as (I1 & I2 & I3 & I4 & I5 & I6).
      split; [|split; [|split; [|split; [|split]]]].
      * rewrite !qchunks_app in *. rewrite qchunks_cons. cbn [b_chunks app]. rewrite !qchunks_cons.
        eapply Permutation_trans. { rewrite app_nil_l || idtac. exact I1. }
        rewrite qchunks_cons. unfold cur'. cbn [b_chunks]. rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_swap_app|]. rewrite app_assoc. apply Permutation_refl.
      * rewrite !zlen_app, !zlen_cons in *. lia.
      * cbn [bsum] in *. unfold cur' in I3. cbn [b_size] in I3. lia.
      * cbn [bsum b_size]. lia.
      * apply Forall_app in I5 as [I5a I5b]. apply Forall_app. split; [exact I5a|]. constructor; [|exact I5b].
        unfold batch_wf. cbn. unfold Q_BATCH, Q_BATCH_BYTES. repeat split; try lia. constructor.
      * unfold Q_BATCH_BYTES. lia.
    + specialize (IH nx HB0). destruct (merge_batches nx rest) as [[l ex] exb]. destruct IH as (I1 & I2 & I3 & I4 & I5 & I6).
      split; [|split; [|split; [|split; [|split]]]].
      * cbn [app]. rewrite !qchunks_cons. apply Permutation_app_head. exact I1.
      * cbn [app]. rewrite !zlen_cons in *. lia.
      * cbn [bsum] in *. lia.
      * exact I4.
      * cbn [app]. constructor; assumption.
      * exact I6.
Qed.

Lemma dequeue_while_spec : forall l bytes mn,
  let '(taken, rest, bytes') := dequeue_while l bytes mn in
  taken ++ rest = l /\ bytes' = bytes - bsum taken /\ (bytes' <= mn \/ rest = []).
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|b l IH]; intros bytes mn; cbn [dequeue_while].
  - repeat split; auto. cbn. lia.
  - destruct (Z.ltb_spec mn bytes).
    + specialize (IH (bytes - b_size b) mn). destruct (dequeue_while l (bytes - b_size b) mn) as [[taken rest] bytes'].
      destruct IH as (I1 & I2 & I3). cbn [app bsum]. rewrite I1. repeat split; auto. lia.
    + repeat split; auto. cbn. lia.
Qed.

Lemma set_qloc_eta : forall st, set_qloc (a_qloc st) (a_qloc_bytes st) st = st.
Proof using . ltac2:(PinC.pin_clear []). intros st. destruct st; reflexivity. Qed.
Lemma set_qglob_eta : forall st, set_qglob (a_qglob st) (a_qglob_bytes st) st = st.
Proof using . ltac2:(PinC.pin_clear []). intros st. destruct st; reflexivity. Qed.

Lemma INV_pc_perm : forall pc pc' pb st mo, Permutation pc pc' -> INV pc pb st mo -> INV pc' pb st mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc pc' pb st mo HP [HA HM].
  assert (HPa : Permutation (all_chunks pc' pb st) (all_chunks pc pb st)) by (unfold all_chunks; apply Permutation_app_tail; apply Permutation_sym; exact HP).
  split.
  - unfold AINV in *. destruct HA as (HC & H2 & H3 & H4 & H5 & H6 & H7).
    split. { intros c Hc. pose proof (HC c Hc) as X. unfold cls_inv in *. rewrite (cntP_perm c _ _ HPa). exact X. }
    split. { eapply Permutation_Forall; [apply Permutation_sym; exact HPa| exact H2]. }
    split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
    split. { rewrite H6. unfold CH, zlen. f_equal. apply Permutation_length. apply secs_perm. apply Permutation_sym. exact HPa. }
    exact H7.
  - apply (AMI_perm (CH pc pb st)); [| exact HM]. unfold CH. apply secs_perm. apply Permutation_sym. exact HPa.
Qed.

Lemma INV_close_batch : forall pc b pb st mo,
  INV (rev (b_chunks b) ++ shell :: pc) pb st mo -> batch_wf b -> INV pc (b :: pb) st mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros pc b pb st mo [HA HM] Hb.
  assert (HPa : Permutation (all_chunks (rev (b_chunks b) ++ shell :: pc) pb st) (shell :: all_chunks pc (b :: pb) st)).
  { unfold all_chunks. rewrite qbatches_cons, qchunks_cons. rewrite <- !app_assoc. cbn [app].
    eapply Permutation_trans. { apply Permutation_app_tail. apply Permutation_sym. apply Permutation_rev. }
    rewrite (app_assoc pc). rewrite (app_assoc pc (live_chunks st)).
    eapply Permutation_trans; [apply Permutation_sym; apply Permutation_middle|]. apply perm_skip.
    apply Permutation_app_swap_app. }
  split.
  - unfold AINV in *. destruct HA as (HC & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
    rewrite qbatches_cons in *.
    split. { intros c Hc. pose proof (HC c Hc) as X. unfold cls_inv in *. rewrite (cntP_perm c _ _ HPa), cntP_cons in X. cbn [is_prim_of shell] in X.
             unfold nbatch in *. rewrite qbatches_cons, zlen_cons.
             destruct (Z.eqb_spec c K_BATCH_CLASS) as [->|Hne].
             { replace (K_BATCH_CLASS =? K_BATCH_CLASS) with true in X by reflexivity. lia. }
             replace (K_BATCH_CLASS =? c) with false in X by (symmetry; apply Z.eqb_neq; lia). lia. }
    split. { pose proof (Permutation_Forall HPa H2) as X. apply Forall_cons_iff in X as [_ X]. exact X. }
    split. { constructor; assumption. }
    split; [exact H4|]. split; [exact H5|].
    split. { rewrite H6. unfold CH, zlen. f_equal. etransitivity. { apply Permutation_length. apply secs_perm. exact HPa. } reflexivity. }
    exact (conj H7 (conj H8 H9)).
  - apply (AMI_perm (CH (rev (b_chunks b) ++ shell :: pc) pb st)); [| exact HM]. unfold CH. etransitivity; [apply secs_perm; exact HPa|]. cbn. apply Permutation_refl.
Qed.


Lemma bsum_nonneg : forall bs, Forall batch_wf bs -> 0 <= bsum bs.
Proof using . ltac2:(PinC.pin_clear []).
  induction bs as [|b bs IH]; intros HB; [cbn; lia|]. apply Forall_cons_iff in HB as [(B1&B2&B3&B4) HB]. cbn. specialize (IH HB).
  assert (0 <= zsumc (b_chunks b)) by (apply zsumc_nonneg; eapply Forall_impl; [|exact B4]; cbv beta; intros; lia). unfold Q_BATCH_BYTES in B3. lia.
Qed.

Lemma drain_ok : forall R (P : R -> Model -> Prop) st (k : astate -> AM R) mo,
  INV [] [] st mo -> a_qloc_bytes st + a_qglob_bytes st <= Q_MAX ->
  (forall st' mo', INV [] [] st' mo' -> a_live st' = a_live st -> a_next st' = a_next st -> a_qloc st' = [] -> a_qloc_bytes st' = 0 ->
     0 <= a_qglob_bytes st' <= Q_MAX -> a_qglob_bytes st' = a_qglob_bytes st + a_qloc_bytes st -> nq st' = nq st -> atot (k st') mo' P) ->
  atot (drain st k) mo P.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros R P st k mo HI HQ Hk. pose proof HI as [HA HM]. pose proof HA as (_ & _ & HBW & Hb1 & Hb2 & _).
  unfold drain. cbv zeta. cbn [a_qglob a_qglob_bytes a_qloc a_qloc_bytes set_qloc].
  set (st1 := set_qglob (a_qglob st ++ a_qloc st) (a_qglob_bytes st + a_qloc_bytes st) (set_qloc [] 0 st)).
  assert (HI1 : INV [] [] st1 mo).
  { unfold st1. apply (INV_requeue [] [] [] st [] 0 _ _ mo HI).
    - unfold qbatches. cbn [app]. rewrite !qchunks_app. apply Permutation_app_comm.
    - unfold qbatches. cbn [app]. rewrite !zlen_app. lia.
    - unfold qbatches in HBW. cbn [app] in *. apply Forall_app in HBW as [X Y]. apply Forall_app; split; assumption.
    - reflexivity.
    - rewrite bsum_app. lia. }
  assert (HBq : 0 <= bsum (a_qglob st) /\ 0 <= bsum (a_qloc st)).
  { unfold qbatches in HBW. cbn [app] in HBW. apply Forall_app in HBW as [X Y]. split; apply bsum_nonneg; assumption. }
  change (a_qglob_bytes st1) with (a_qglob_bytes st + a_qloc_bytes st).
  destruct (Z.ltb_spec Q_MAX (a_qglob_bytes st + a_qloc_bytes st)) as [Hbig|Hsmall].
  - exfalso. lia.
  - assert (Hnq : nq st1 = nq st).
    { unfold nq, st1. cbn [a_qloc a_qglob set_qglob set_qloc app]. rewrite !qchunks_app, !zlen_app. lia. }
    apply Hk; auto; unfold st1; cbn; try reflexivity. lia.
Qed.

Lemma is_primary_7000 : is_primary 7000 = true. Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma enqueue_ok : forall R (P : R -> Model -> Prop) st ch n (k : astate -> AM R) mo,
  INV [ch] [] st mo -> chunk_size ch = n -> 0 <= n <= Q_MAX ->
  a_qloc_bytes st <= Q_CACHE -> a_qglob_bytes st <= Q_MAX ->
  vroom [ch] [] st ->
  (forall st' mo', INV [] [] st' mo' -> a_live st' = a_live st -> a_next st' = a_next st ->
     a_qglob_bytes st' = a_qglob_bytes st ->
     a_qloc_bytes st <= a_qloc_bytes st' <= a_qloc_bytes st + n + Q_BATCH_BYTES -> nq st' = nq st + 1 -> atot (k st') mo' P) ->
  atot (enqueue st ch k) mo P.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros R P st ch n k mo HI Hsz Hn Hql Hqg HV Hk.
  pose proof HI as [HA HM]. pose proof HA as (_ & HW & HBW & Hb1 & Hb2 & _).
  rewrite all_chunks_cons in HW. apply Forall_cons_iff in HW as [Hwf HW].
  assert (Hchsz : Forall (fun c => 0 <= chunk_size c <= Q_MAX) [ch]) by (constructor; [rewrite Hsz; lia| constructor]).
  assert (NEWB : forall st0, INV [ch] [] st0 mo -> a_live st0 = a_live st -> a_next st0 = a_next st -> a_qloc st0 = a_qloc st -> a_qloc_bytes st0 = a_qloc_bytes st ->
            a_qglob st0 = a_qglob st -> a_qglob_bytes st0 = a_qglob_bytes st ->
            atot (cache_alloc st0 K_BATCH_CLASS (fun st1 ok =>
                     if negb ok then aundef_ USpin (k st1)
                     else k (set_qloc (a_qloc st1 ++ [mkABatch 1 (n + Q_BATCH_BYTES) [ch]]) (a_qloc_bytes st1 + n + Q_BATCH_BYTES) st1))) mo P).
  { intros st0 HI0 E1 E2 E3 E4 E5 E6. pose proof HI0 as [HA0 HM0].
    apply (cache_alloc_ok R P [ch] [] st0 K_BATCH_CLASS 7000 _ mo HI0 ltac:(lia) is_primary_7000 (eq_sym shell_class)).
    - apply (room_of_AINV (ATOP:=ATOP)); auto; [unfold K_BATCH_CLASS; lia | vm_compute; congruence | vm_compute; congruence | |].
      + unfold qbatches. cbn [app]. rewrite bsum_app. destruct HA0 as (_ & _ & _ & B1 & B2 & _). rewrite <- B1, <- B2, E4, E6. unfold Q_CACHE, Q_MAX in *. lia.
      + change (size_of_class K_BATCH_CLASS) with 8192. rewrite cntP_cons, cntP_nil. destruct (is_prim_of K_BATCH_CLASS ch); lia.
    - unfold vroom. rewrite (W_same [ch] [] st st0); [exact HV| |]; unfold all_chunks, qbatches, live_chunks; rewrite ?E1, ?E3, ?E5; reflexivity.
    - intros st1 mo1 HI1 HSB1. cbn [negb].
      assert (F : a_live st1 = a_live st /\ a_next st1 = a_next st /\ a_qloc st1 = a_qloc st /\ a_qloc_bytes st1 = a_qloc_bytes st /\ a_qglob st1 = a_qglob st /\ a_qglob_bytes st1 = a_qglob_bytes st).
      { destruct HSB1 as [X|X]; destruct X as (_&_&_&_&_&L1&L2&L3&L4&L5&L6&_); [| unfold init_cache in *; destruct (a_cinit st0); cbn in *]; repeat split; congruence. }
      destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
      apply Hk; [| cbn [a_live set_qloc]; congruence| cbn [a_next set_qloc]; congruence| cbn [a_qglob_bytes set_qloc]; congruence| cbn [a_qloc_bytes set_qloc]; rewrite F4; unfold Q_BATCH_BYTES; lia
                 | unfold nq; cbn [a_qloc a_qglob set_qloc]; rewrite F3, F5, !qchunks_app, !zlen_app; cbn [qchunks flat_map b_chunks app]; rewrite zlen_cons, zlen_nil; lia].
      set (nb := mkABatch 1 (n + Q_BATCH_BYTES) [ch]).
      assert (Hnb : batch_wf nb).
      { unfold batch_wf, nb. cbn. unfold zlen. cbn. rewrite Hsz. unfold Q_BATCH. repeat split; try lia. exact Hchsz. }
      assert (HI2 : INV [] [nb] st1 mo1).
      { apply INV_close_batch; [|exact Hnb]. unfold nb. cbn [b_chunks rev app]. apply (INV_pc_perm [shell; ch]); [apply perm_swap| exact HI1]. }
      replace (set_qloc (a_qloc st1 ++ [nb]) (a_qloc_bytes st1 + n + Q_BATCH_BYTES) st1)
        with (set_qglob (a_qglob st1) (a_qglob_bytes st1) (set_qloc (a_qloc st1 ++ [nb]) (a_qloc_bytes st1 + n + Q_BATCH_BYTES) st1)) by (destruct st1; reflexivity).
      apply (INV_requeue [] [nb] [] st1 _ _ _ _ mo1 HI2).
      + unfold qbatches. cbn [app]. rewrite !qchunks_app. cbn. fold (qchunks (a_qloc st1 ++ a_qglob st1)). rewrite qchunks_app.
        eapply Permutation_trans; [apply Permutation_app_tail; apply Permutation_app_comm|]. cbn. apply Permutation_refl.
      + unfold qbatches. cbn [app]. rewrite !zlen_app, !zlen_cons, !zlen_nil, ?zlen_app. lia.
      + destruct HI2 as [(_ & _ & HB2 & _) _]. unfold qbatches in HB2. cbn [app] in *. apply Forall_cons_iff in HB2 as [X Y]. apply Forall_app in Y as [Y1 Y2].
        apply Forall_app; split; [apply Forall_app; split; [exact Y1| constructor; [exact X| constructor]]| exact Y2].
      + destruct HI2 as [(_ & _ & _ & B1 & _) _]. cbn in B1. rewrite bsum_app, <- B1. cbn. lia.
      + destruct HI2 as [(_ & _ & _ & _ & B2 & _) _]. exact B2. }
  unfold enqueue. rewrite Hsz. cbv zeta.
  destruct (rev (a_qloc st)) as [|b rl] eqn:Hrev.
  - apply NEWB; auto.
  - destruct (Z.eqb_spec (b_count b) Q_BATCH) as [|Hne]; [apply NEWB; auto|].
    assert (Hql' : a_qloc st = rev rl ++ [b]) by (rewrite <- (rev_involutive (a_qloc st)), Hrev; reflexivity).
    assert (Hb : batch_wf b).
    { unfold qbatches in HBW. rewrite Hql' in HBW. cbn [app] in HBW. apply Forall_app in HBW as [X _]. apply Forall_app in X as [_ X]. apply Forall_cons_iff in X as [X _]. exact X. }
    set (b' := mkABatch (b_count b + 1) (b_size b + n) (ch :: b_chunks b)).
    assert (Hb' : batch_wf b').
    { destruct Hb as (B1&B2&B3&B4). unfold batch_wf, b'. cbn. rewrite zlen_cons, Hsz. repeat split; try lia. constructor; [rewrite Hsz; lia| exact B4]. }
    apply Hk; [| reflexivity| reflexivity| reflexivity| cbn [a_qloc_bytes set_qloc]; unfold Q_BATCH_BYTES; lia
               | unfold nq; cbn [a_qloc a_qglob set_qloc rev]; rewrite Hql', !qchunks_app, !zlen_app; unfold b'; cbn [qchunks flat_map b_chunks app];
                 rewrite !app_nil_r, zlen_cons; lia].
    assert (HI1 : INV [ch] [b] (set_qglob (a_qglob st) (a_qglob_bytes st) (set_qloc (rev rl) (a_qloc_bytes st - b_size b) st)) mo).
    { apply (INV_requeue [ch] [] [b] st); auto.
      - unfold qbatches. rewrite Hql'. cbn [app]. rewrite !qchunks_app. cbn. rewrite app_nil_r. fold (qchunks (rev rl ++ a_qglob st)). rewrite qchunks_app.
        rewrite <- app_assoc. apply Permutation_app_swap_app.
      - unfold qbatches. rewrite Hql'. cbn [app]. rewrite !zlen_app, !zlen_cons, !zlen_nil, ?zlen_app. lia.
      - unfold qbatches in *. rewrite Hql' in HBW. cbn [app] in *. apply Forall_app in HBW as [X Y]. apply Forall_app in X as [X1 X2]. apply Forall_cons_iff in X2 as [X2 _].
        constructor; [exact X2|]. apply Forall_app; split; assumption.
      - rewrite Hb1, Hql', bsum_app. cbn. lia. }
    pose proof (INV_open_batch _ _ _ _ _ HI1) as HI2.
    assert (HI3 : INV [] [b'] (set_qglob (a_qglob st) (a_qglob_bytes st) (set_qloc (rev rl) (a_qloc_bytes st - b_size b) st)) mo).
    { apply INV_close_batch; [|exact Hb']. unfold b'. cbn [b_chunks]. cbn [rev]. rewrite <- app_assoc. cbn [app].
      apply (INV_pc_perm (rev (b_chunks b) ++ [shell; ch])); [| exact HI2].
      apply Permutation_app_head. apply perm_swap. }
    replace (set_qloc (rev (b' :: rl)) (a_qloc_bytes st + n) st)
      with (set_qglob (a_qglob st) (a_qglob_bytes st) (set_qloc (rev rl ++ [b']) (a_qloc_bytes st - b_size b + b_size b') (set_qglob (a_qglob st) (a_qglob_bytes st) (set_qloc (rev rl) (a_qloc_bytes st - b_size b) st)))).
    2:{ destruct st; cbn. unfold b', set_qloc, set_qglob. cbn. f_equal. lia. }
    apply (INV_requeue [] [b'] [] _ _ _ _ _ mo HI3).
    + unfold qbatches. cbn [app a_qloc a_qglob set_qglob set_qloc]. rewrite !qchunks_app. cbn. fold (qchunks (rev rl ++ a_qglob st)). rewrite qchunks_app.
      rewrite app_nil_r. rewrite <- app_assoc. rewrite (app_comm_cons). apply (Permutation_app_swap_app (qchunks (rev rl)) (ch :: b_chunks b)).
    + unfold qbatches. cbn [app a_qloc a_qglob set_qglob set_qloc]. rewrite !zlen_app, !zlen_cons, !zlen_nil, ?zlen_app. lia.
    + destruct HI3 as [(_ & _ & HB3 & _) _]. unfold qbatches in HB3 |- *. cbn [app a_qloc a_qglob set_qglob set_qloc] in *. apply Forall_cons_iff in HB3 as [X Y]. apply Forall_app in Y as [Y1 Y2].
      apply Forall_app; split; [apply Forall_app; split; [exact Y1| constructor; [exact X| constructor]]| exact Y2].
    + rewrite Hb1, Hql'. rewrite !bsum_app. unfold b'. cbn [bsum b_size]. lia.
    + exact Hb2.
Qed.

Lemma size_of_class_nonneg : forall c, 1 <= c <= 31 -> 0 <= size_of_class c.
Proof using . ltac2:(PinC.pin_clear []).
  intros c Hc. destruct (Z_le_dec 3 c); [apply budget_chk_ok; lia|].
  assert (c = 1 \/ c = 2) as [-> | ->] by lia; [change (size_of_class 1) with 32| change (size_of_class 2) with 64]; lia.
Qed.

Lemma INV_live_to_hand : forall st id ch mo,
  INV [] [] st mo -> (a_live st) !! id = Some ch ->
  INV [ch] [] (set_live (delete id (a_live st)) st) mo.
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros st id ch mo [HA HM] Hl. pose proof HA as (_ & HW0 & _).
  pose proof (live_chunks_delete st id ch Hl) as HPl.
  assert (HPa : Permutation (all_chunks [ch] [] (set_next (a_next st) (set_live (delete id (a_live st)) st))) (all_chunks [] [] st)).
  { unfold all_chunks. cbn [app]. unfold live_chunks in *. cbn [a_live set_next set_live] in *.
    change (qbatches [] (set_next (a_next st) (set_live (delete id (a_live st)) st))) with (qbatches [] st).
    eapply Permutation_trans. 2:{ apply Permutation_app_tail. apply Permutation_sym. exact HPl. } cbn. apply Permutation_refl. }
  assert (E : set_live (delete id (a_live st)) st = set_next (a_next st) (set_live (delete id (a_live st)) st)) by (destruct st; reflexivity).
  rewrite E. split.
  - apply (AINV_live_perm []); auto.
    + intros id' ch' Hl'. destruct HA as (_ & _ & _ & _ & _ & _ & _ & Hid & _). apply (Hid id' ch').
      destruct (N.eq_dec id' id) as [->|Hne]; [rewrite lookup_delete_eq in Hl'; discriminate|]. rewrite lookup_delete_ne in Hl' by congruence. exact Hl'.
    + destruct HA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HLB). apply live_budget_list_iff in HLB. apply live_budget_list_iff.
      unfold live_chunks in *. cbn [a_live set_next set_live] in *.
      destruct HLB as (B1 & B2 & B3). unfold live_chunks in B1, B2, B3 |- *. cbn [a_live set_next set_live] in B1, B2, B3 |- *. split; [|split].
      * intros c Hc. specialize (B1 c Hc). rewrite (cntP_perm c _ _ HPl), cntP_cons in B1. pose proof (cntP_nonneg c (map snd (map_to_list (delete id (a_live st))))).
        pose proof (size_of_class_nonneg c Hc). destruct (is_prim_of c ch); nia.
      * unfold zlen in *. rewrite (Permutation_length (secs_perm _ _ HPl)) in B2. rewrite secs_cons, length_app in B2. lia.
      * assert (EB : forall l l', Permutation l l' -> secbytes l = secbytes l') by (intros l l' P0; induction P0; cbn; try lia; [destruct x; lia| destruct x, y; lia]).
        rewrite (EB _ _ HPl) in B3. cbn in B3. destruct ch; cbn in B3; try lia.
        unfold all_chunks, live_chunks in HW0. cbn [app] in HW0. apply Forall_app in HW0 as [HW0 _].
        pose proof (Permutation_Forall HPl HW0) as X. apply Forall_cons_iff in X as [X _]. cbn in X. lia.
  - apply (AMI_perm (CH [] [] st)).
    + unfold CH. apply secs_perm. apply Permutation_sym. exact HPa.
    + apply (AMI_mono _ st); auto. unfold commit_bytes, csum, get_cls. cbn. lia.
Qed.

Lemma W_live_to_hand : forall st id ch, (a_live st) !! id = Some ch -> W [ch] [] (set_live (delete id (a_live st)) st) = W [] [] st.
Proof using . ltac2:(PinC.pin_clear []).
  intros st id ch Hl. pose proof (live_chunks_delete st id ch Hl) as HPl.
  assert (HPa : Permutation (all_chunks [ch] [] (set_live (delete id (a_live st)) st)) (all_chunks [] [] st)).
  { unfold all_chunks. cbn [app].
    change (qbatches [] (set_live (delete id (a_live st)) st)) with (qbatches [] st).
    eapply Permutation_trans. 2:{ apply Permutation_app_tail. apply Permutation_sym. exact HPl. } cbn. apply Permutation_refl. }
  unfold W. rewrite (zsumc_perm _ _ HPa). unfold zlen at 1 3. rewrite (Permutation_length HPa).
  change (qbatches [] (set_live (delete id (a_live st)) st)) with (qbatches [] st). reflexivity.
Qed.

Definition free_post (st : astate) (id : AsanCtrl.aptr) (st' : astate) (mo' : Model) : Prop :=
  INV [] [] st' mo' /\ a_live st' = delete id (a_live st) /\ a_next st' = a_next st
  /\ a_qloc_bytes st' <= Q_CACHE /\ a_qglob_bytes st' <= Q_MAX
  /\ (forall ch, (a_live st) !! id = Some ch ->
        a_qloc_bytes st' + a_qglob_bytes st' <= a_qloc_bytes st + a_qglob_bytes st + chunk_size ch + Q_BATCH_BYTES)
  /\ nq st' = nq st + 1.

Theorem afree_core : forall st mo id ch,
  INV [] [] st mo -> a_qloc_bytes st <= Q_CACHE -> a_qglob_bytes st <= Q_MAX -> (a_live st) !! id = Some ch ->
  a_qloc_bytes st + a_qglob_bytes st + chunk_size ch + Q_BATCH_BYTES <= Q_MAX ->
  vroom [] [] st ->
  atot (afree st (Some id)) mo (free_post st id).
Proof using RESV ATOP. ltac2:(PinC.pin_clear [@RESV; @ATOP]).
  intros st mo id ch HI Hql Hqg Hl HROOM HV.
  pose proof HI as [HA HM]. pose proof HA as (_ & HW & HBW & Hb1 & Hb2 & _).
  pose proof (INV_live_to_hand st id ch mo HI Hl) as HI1.
  set (st1 := set_live (delete id (a_live st)) st) in *.
  assert (Hwf : chunk_wf ch).
  { destruct HI1 as [HA1 _]. destruct HA1 as (_ & HW1 & _). rewrite all_chunks_cons in HW1. apply Forall_cons_iff in HW1 as [X _]. exact X. }
  assert (Hszb : 0 <= chunk_size ch <= 2^30) by (destruct ch; cbn in Hwf |- *; lia).
  assert (HQB : 0 <= bsum (a_qloc st) /\ 0 <= bsum (a_qglob st)).
  { unfold qbatches in HBW. cbn [app] in HBW. apply Forall_app in HBW as [X Y]. split; apply bsum_nonneg; assumption. }
  unfold afree. rewrite Hl. fold st1. cbv zeta.
  assert (AFTER : forall st2 mo2, INV [] [] st2 mo2 -> a_live st2 = a_live st1 -> a_next st2 = a_next st1 ->
            0 <= a_qloc_bytes st2 -> a_qglob_bytes st2 = a_qglob_bytes st ->
            a_qloc_bytes st2 <= a_qloc_bytes st + chunk_size ch + Q_BATCH_BYTES -> nq st2 = nq st + 1 ->
            atot (if Q_CACHE <? a_qloc_bytes st2 then drain st2 (fun st3 => aret st3) else aret st2) mo2 (free_post st id)).
  { intros st2 mo2 HI2 E1 E2 Hq0 Eg Hq1 Hn2. destruct (Z.ltb_spec Q_CACHE (a_qloc_bytes st2)) as [Hbig|Hsmall].
    - apply (drain_ok _ _ st2 _ mo2 HI2 ltac:(lia)). intros st3 mo3 HI3 F1 F2 F3 F4 F5 F6 F7. apply atotal_ret. unfold free_post.
      rewrite F1, F2, E1, E2, F4. unfold st1. cbn. split; [exact HI3|]. split; [reflexivity|]. split; [reflexivity|]. split; [unfold Q_CACHE; lia|]. split; [lia|].
      split; [| lia]. intros ch' Hl'. rewrite Hl in Hl'. injection Hl' as <-. lia.
    - apply atotal_ret. unfold free_post. rewrite E1, E2. unfold st1. cbn. split; [exact HI2|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [| exact Hn2]. intros ch' Hl'. rewrite Hl in Hl'. injection Hl' as <-. lia. }
  destruct (Z.leb_spec (chunk_size ch) Q_MAX) as [Hsmall|Hbig].
  -
    apply (enqueue_ok _ _ st1 ch (chunk_size ch) _ mo HI1 eq_refl ltac:(lia)); try (unfold st1; cbn; assumption).
    { unfold vroom. eapply Z.le_trans; [| exact HV]. apply Z.eq_le_incl. exact (W_live_to_hand st id ch Hl). }
    intros st2 mo2 HI2 E1 E2 E3 E4 E5. unfold st1 in E1, E2, E3, E4. cbn [a_live a_next a_qglob_bytes a_qloc_bytes set_live] in E1, E2, E3, E4.
    change (nq st1) with (nq st) in E5.
    apply AFTER; auto; rewrite <- ?Hb1 in E4; unfold Q_CACHE, Q_MAX, Q_BATCH_BYTES in *; lia.
  -
    exfalso. rewrite <- Hb1, <- Hb2 in HQB. unfold Q_BATCH_BYTES in *. lia.
Qed.

End WithResv.

Definition round_up64 (x : Z) : Z := (x + 63) / 64 * 64.

Definition round_dn64 (x : Z) : Z := x / 64 * 64.
End AsanFree.
