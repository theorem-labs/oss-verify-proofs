(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanOK.v (lines 18, 200-234, 305-331,
   333-346, 348-360, 364-366, 377-398: atot, aannotate_core, acost_malloc, lcost_delete, acost_free, acost_room,
   halted_with_fds, mat_with_tid, halted_with_tid, asan_ok_MI2; its Local Notation atot here a Local Abbreviation) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanVolOK.v (lines 11-18: VOLCAP,
   VOL_cost), both at theorem-labs/oss-verify-proofs@07c9dc0b0c67, word for word; the abbreviations AI, AI_perm, AI_so,
   AI_model and AI_fds name ck/PAAsan's AIa items, which are AsanOK's with AI renamed AIa; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(** * ck/PTCostItems: facts about the ASan allocator's cost and volume for the model's safety (the PTsafe modules)

    What a malloc and a free do to [PAAsan.acost]; how much room a cost within the bound leaves; the volume bound
    [VOL_cost]; that an annotation keeps the invariant ([aannotate_core]) and that the nodes of [PTProgItems.io_node]
    keep the model's ([asan_ok_MI2]).

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require AcctCore
  AsanMachineSteps_MmapAnswers NodesA.
Import AcctCore AsanMachineSteps_MmapAnswers.ModelX AsanMachineSteps_MmapAnswers.MmXfer NodesA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import BackingAlgebra.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad STree Stdio
  AsanCtrl AsanCtrlProps SizeHist Gap AsanEmbed AsanProgDeps AsanInv AsanModel.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree Stdio AsanCtrl
  AsanCtrlProps SizeHist Gap AsanEmbed AsanProgDeps AsanInv AsanModel.AsanBudget.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AsanTotalCore ModelSafety_Progress.
Import AsanTotalCore ModelSafety_Progress.AsanNodeSem ModelSafety_Progress.AsanTotal ModelSafety_Progress.AsanFree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import StepB.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PATot.
Import AsanModel.AsanVol.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PAAsan PTProgItems.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Abbreviation atot a := (atotal (aok a) (apost a)) (only parsing).

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Abbreviation AI := AIa.
Abbreviation AI_perm := AIa_perm.
Abbreviation AI_so := AIa_so.
Abbreviation AI_model := AIa_model.
Abbreviation AI_fds := AIa_fds.

Theorem aannotate_core : forall RESV ATOP st mo p cap old new ch,
  INV RESV ATOP [] [] st mo -> a_qloc_bytes st <= Q_CACHE -> a_qglob_bytes st <= Q_MAX ->
  (a_live st) !! p = Some ch -> chunk_size ch = cap ->
  0 <= old <= cap -> 0 <= new <= cap -> (old = 0 \/ new = 0) ->
  atot ATOP (aannotate st p cap old new) mo (fun st' mo' => st' = st /\ INV RESV ATOP [] [] st mo').
Proof.
  intros RESV ATOP st mo p cap old new ch HI Hq1 Hq2 Hl Hsz Hold Hnew Hmin.
  pose proof HI as [HA HM]. pose proof HA as (_ & HW & _).
  assert (Hwf : chunk_wf ATOP ch).
  { unfold all_chunks in HW. cbn [app] in HW. apply Forall_app in HW as [HWl _]. unfold live_chunks in HWl.
    rewrite Forall_forall in HWl. apply HWl. apply in_map_iff. exists (p, ch). split; [reflexivity|].
    apply list_elem_of_In. apply elem_of_map_to_list. exact Hl. }
  assert (Hcap : 0 <= cap <= 2^30) by (subst cap; destruct ch; cbn in Hwf |- *; lia).
  unfold aannotate. rewrite Hl.
  replace (negb ((0 <=? old) && (old <=? cap) && (0 <=? new) && (new <=? cap))) with false.
  2:{ symmetry. rewrite (proj2 (Z.leb_le 0 old)), (proj2 (Z.leb_le old cap)), (proj2 (Z.leb_le 0 new)), (proj2 (Z.leb_le new cap)) by lia. reflexivity. }
  destruct (Z.ltb_spec (2^40) cap); [lia|].
  destruct (Z.eqb_spec old new) as [|Hne]; [apply atotal_ret; auto|].
  assert (Hrdn : 0 <= rdn cap 8) by (unfold rdn; apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia| lia]).
  replace (rdn cap 8 <? Z.min old new) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r.
  destruct (Z.ltb_spec old new) as [Hlt|]; [|apply atotal_ret; auto].
  destruct ch as [c n|mb ms n]; [apply atotal_ret; auto|]. cbv zeta. cbn [chunk_user_beg].
  pose proof (rdn_le old 8 ltac:(lia)) as R1. pose proof (rdn_le new 8 ltac:(lia)) as R2.
  assert (R0 : 0 <= rdn old 8) by (unfold rdn; apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia| lia]).
  destruct (Z.ltb_spec (rdn old 8) (rdn new 8)) as [Hab|]; [|apply atotal_ret; auto].
  cbn in Hwf. destruct Hwf as (Hn & -> & Hal & Hmb & Hrange). cbn in Hsz. subst cap.
  pose proof (sec_map_size_ge n ltac:(lia)) as SG.
  assert (Hrz : rz_size n = 2048) by (unfold rz_size, rz_log; repeat (rewrite (proj2 (Z.leb_gt _ _)) by lia); reflexivity). rewrite Hrz. unfold PG.
  destruct (CH_bounds [] [] st HA) as [_ HCS].
  { unfold qbatches. cbn [app]. rewrite bsum_app. destruct HA as (_ & _ & _ & Hb1 & Hb2 & _). unfold Q_CACHE, Q_MAX in *. lia. }
  { unfold zlen; cbn; lia. } { cbn; lia. }
  apply (@poison0_ok RESV ATOP _ _ [] [] st _ mo); auto; try lia.
  all: try (destruct Hrange as [Hlo|[Hh1 Hh2]]; [left; lia| right; lia]).
  intros mo' HI'. apply atotal_ret. auto.
Qed.

Lemma acost_malloc : forall st st' n ch,
  a_live st' = <[a_next st := ch]> (a_live st) -> (a_live st) !! (a_next st) = None -> chunk_size ch = n ->
  a_qloc_bytes st' = a_qloc_bytes st -> a_qglob_bytes st' = a_qglob_bytes st ->
  a_qloc st' = a_qloc st -> a_qglob st' = a_qglob st -> 0 <= n ->
  acost st' <= acost st + n + Q_BATCH_BYTES.
Proof.
  intros st st' n ch Hlive Hnone Hsz Eq1 Eq2 Eq3 Eq4 Hn0.
  assert (HPL : Permutation ((a_next st, n) :: live_pairs st) (live_pairs st')).
  { unfold live_pairs. rewrite Hlive.
    eapply Permutation_trans; [| apply Permutation_map; apply Permutation_sym; apply map_to_list_insert; exact Hnone].
    cbn [map fst snd]. rewrite Hsz. apply Permutation_refl. }
  unfold acost, acost0, nch, nq. rewrite Eq1, Eq2, Eq3, Eq4, <- (lcost_perm _ _ HPL), <- (zlen_perm (A:=(AsanCtrl.aptr * Z)%type) _ _ HPL), zlen_cons.
  cbn [lcost snd]. unfold Q_BATCH_BYTES. max_le.
Qed.

Lemma lcost_delete : forall st q ch, (a_live st) !! q = Some ch ->
  lcost (live_pairs st) = chunk_size ch + Q_BATCH_BYTES
                          + lcost (map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st)))).
Proof.
  intros st q ch Hl.
  assert (HPD : Permutation ((q, chunk_size ch) :: map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st)))) (live_pairs st)).
  { unfold live_pairs.
    change ((q, chunk_size ch) :: map (fun kc => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st))))
      with (map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) ((q, ch) :: map_to_list (delete q (a_live st)))).
    apply Permutation_map. apply map_to_list_delete. exact Hl. }
  rewrite <- (lcost_perm _ _ HPD). reflexivity.
Qed.

Lemma acost_free : forall st q ch st', (a_live st) !! q = Some ch -> a_live st' = delete q (a_live st) ->
  a_qloc_bytes st' + a_qglob_bytes st' <= a_qloc_bytes st + a_qglob_bytes st + chunk_size ch + Q_BATCH_BYTES ->
  nq st' = nq st + 1 ->
  acost st' <= acost st.
Proof.
  intros st q ch st' Hl Hlive HG HNQ.
  assert (HPD : Permutation ((q, chunk_size ch) :: live_pairs st') (live_pairs st)).
  { unfold live_pairs. rewrite Hlive.
    change ((q, chunk_size ch) :: map (fun kc => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st))))
      with (map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) ((q, ch) :: map_to_list (delete q (a_live st)))).
    apply Permutation_map. apply map_to_list_delete. exact Hl. }
  unfold acost, acost0, nch. rewrite HNQ, <- (lcost_perm _ _ HPD), <- (zlen_perm (A:=(AsanCtrl.aptr * Z)%type) _ _ HPD), zlen_cons. cbn [lcost snd]. unfold Q_BATCH_BYTES in *.
  max_le.
Qed.

Lemma acost_room : forall RESV ATOP st mo q ch, INV RESV ATOP [] [] st mo -> (a_live st) !! q = Some ch -> acost st <= Q_MAX ->
  a_qloc_bytes st + a_qglob_bytes st + chunk_size ch + Q_BATCH_BYTES <= Q_MAX.
Proof.
  intros RESV ATOP st mo q ch HI Hl HC. pose proof (acost_ge0 st) as HC0. unfold acost0 in HC0. rewrite (lcost_delete st q ch Hl) in HC0.
  pose proof (live_pairs_nonneg _ _ _ _ HI) as HNN.
  assert (HPD : Permutation ((q, chunk_size ch) :: map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st)))) (live_pairs st)).
  { unfold live_pairs.
    change ((q, chunk_size ch) :: map (fun kc => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st))))
      with (map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) ((q, ch) :: map_to_list (delete q (a_live st)))).
    apply Permutation_map. apply map_to_list_delete. exact Hl. }
  pose proof (Permutation_Forall (Permutation_sym HPD) HNN) as X. apply Forall_cons_iff in X as [_ X].
  pose proof (lcost_nonneg _ X). lia.
Qed.

Lemma halted_with_fds : forall x m, m_halted (with_fds x m) = m_halted m. Proof. reflexivity. Qed.
Lemma mat_with_tid : forall x m, m_vm_materialized (with_tid x m) = m_vm_materialized m. Proof. reflexivity. Qed.
Lemma halted_with_tid : forall x m, m_halted (with_tid x m) = m_halted m. Proof. reflexivity. Qed.

Theorem asan_ok_MI2 : forall n mo rsp mo' evs,
  nstep n mo rsp mo' evs -> io_node n -> minvA mo -> m_halted mo = None -> minvA mo' /\ m_halted mo' = None.
Proof.
  intros n mo rsp mo' evs Hst Hio [Hmi Hmat] Hh.
  assert (Hsh : m_halted (strip mo) = None) by (rewrite m_halted_strip; exact Hh).
  destruct n as [fd bs|fd bufs|path|fd buf count|fd|fd req| |code|req|a l p f|a l|a l p]; cbn [io_node] in Hio; try contradiction.
  - destruct Hst as (k & _ & _ & -> & _). split; [split|]; assumption.
  - destruct Hst as [-> _]. split; [split|]; assumption.
  - pose proof (minv_preserved _ _ _ _ _ Hmi Hsh (nstep_open_strip _ _ _ _ _ Hst)) as [Hh' Hmi']. rewrite m_halted_strip in Hh'.
    split; [split; [exact Hmi'|]| exact Hh'].
    destruct (nstep_open_shape _ _ _ _ _ Hst) as [-> | (x & ->)]; [exact Hmat| rewrite mat_with_fds; exact Hmat].
  - pose proof (minv_preserved _ _ _ _ _ Hmi Hsh (nstep_read_strip _ _ _ _ _ _ _ Hst)) as [Hh' Hmi']. rewrite m_halted_strip in Hh'.
    split; [split; [exact Hmi'|]| exact Hh'].
    destruct (nstep_read_shape _ _ _ _ _ _ _ Hst) as [(E & _) | (x & ->)]; [rewrite E; exact Hmat| rewrite mat_with_fds; exact Hmat].
  - destruct (nstep_close_strip _ _ _ _ _ Hst) as [Hs Hsh2].
    pose proof (minv_preserved _ _ _ _ _ Hmi Hsh Hs) as [Hh' Hmi']. rewrite m_halted_strip in Hh'.
    split; [split; [exact Hmi'|]| exact Hh'].
    destruct Hsh2 as [-> | (x & ->)]; [exact Hmat| rewrite mat_with_fds; exact Hmat].
  - destruct Hst as (_ & _ & ->). split; [split|]; assumption.
  - destruct Hst as (_ & t & _ & H). destruct (m_tid mo); destruct H as [_ ->]; [split; [split|]; assumption|].
    split; [split; [rewrite strip_with_tid; exact Hmi| rewrite mat_with_tid; exact Hmat]| rewrite halted_with_tid; exact Hh].
Qed.

Definition VOLCAP : Z := 2^30.

Theorem VOL_cost : forall RESV ATOP st mo, INV RESV ATOP [] [] st mo -> acost st <= Q_MAX ->
  commit_bytes st + zsum2 (CH [] [] st) <= VOLCAP.
Proof.
  intros RESV ATOP st mo HI HC. pose proof HI as [HA _]. pose proof (VOL_W ATOP [] [] st HA) as V. pose proof (W_cost _ _ _ _ HI) as WC.
  rewrite VOL_CONST_val in V. unfold VOLCAP, Q_MAX in *. change (2 ^ 30) with 1073741824. lia.
Qed.
