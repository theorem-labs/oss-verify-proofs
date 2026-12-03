(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudKeepD GzRunsKeepD SysOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokCapsSA MokPrimSA MokTickSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk GzipPositionTable GzipPositionRange
  GzipPositionReads GzipPositionWrites GzipPositionInputs GzipPositionQueries.
Local Open Scope Z_scope.
#[local] Abbreviation positions := GzRunsKeepD.RUN.
Lemma empty_positions t : positions t (DslBytes.repeatN (DslState.DSL_HANDLES DslZlib.Lz) DslState.h_empty).
Proof.
  intros i g E. rewrite KitFacts.nthN_nth in E.
  assert (Eq : forall n l, Forall (fun e : DslState.handle DslZlibS.zobj => e=DslState.h_empty) l ->
              nth n l DslState.h_empty = DslState.h_empty).
  { intros n l P. revert n. induction P; intros [|n]; cbn; auto. }
  rewrite Eq in E; [discriminate|apply MokRunBSA.Forall_repeatN; reflexivity].
Qed.
Section Walk.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc : Z).
  Local Ltac from_table idx law :=
    eapply BudKeepD.dT_conseq; [apply law with (s:=idx)|intros d [Q _]; exact (proj1 Q)|];
    intros a d T; eapply GzRunsKeepD.RUN_mono; [|exact T]; lia.
  Local Ltac from_file idx law := eapply BudKeepD.dT_conseq; [apply law with (s:=idx); assumption|intros d [Q _]; exact Q|auto].
  Lemma operations k s : (k<59)%N -> 1<=s<=GzipPositionRange.limit ->
    BudKeepD.dT (GzipPositionInputs.QS s) (DriverWalk.arm resv sc k) (fun _ d => positions s (d_h d)).
  Proof.
    intros K S. destruct (N.le_gt_cases k 34) as [B|B].
    { eapply BudKeepD.dT_conseq; [exact (GzipPositionTable.low resv k (s-1) sc B)|intros d [Q _]; exact (proj1 Q)|].
      intros a d T. eapply GzRunsKeepD.RUN_mono; [|exact T]; lia. }
    assert (K' : (35 <= N.to_nat k < 59)%nat) by lia. rewrite <- (N2Nat.id k).
    generalize dependent (N.to_nat k). clear k K B. intros n K'. do 35 (destruct n as [|n]; [lia|]).
    destruct n as [|n]; [from_file s GzipPositionReads.grow_35|].
    destruct n as [|n]; [from_file s GzipPositionReads.grow_36|].
    destruct n as [|n]; [from_file s GzipPositionReads.grow_37|].
    destruct n as [|n]; [from_file s GzipPositionReads.grow_38|].
    destruct n as [|n]; [from_file s GzipPositionReads.grow_39|].
    destruct n as [|n]; [from_file s GzipPositionReads.grow_40|].
    destruct n as [|n]; [from_file s GzipPositionReads.grow_41|].
    destruct n as [|n]; [from_file s GzipPositionReads.grow_42|].
    destruct n as [|n]; [from_file s GzipPositionReads.grow_43|].
    destruct n as [|n]; [apply GzipPositionWrites.KRG_44; exact S|].
    destruct n as [|n]; [apply GzipPositionWrites.KRG_45; exact S|].
    destruct n as [|n]; [from_file s GzipPositionQueries.KRG_46|].
    destruct n as [|n]; [apply GzipPositionWrites.KRG_47; exact S|].
    destruct n as [|n]; [apply GzipPositionWrites.KRG_48; exact S|].
    destruct n as [|n]; [from_file s GzipPositionQueries.KRG_49|].
    destruct n as [|n]; [apply GzipPositionWrites.KRG_50; exact S|].
    destruct n as [|n]; [from_file s GzipPositionQueries.KRG_51|].
    destruct n as [|n]; [from_table s GzipPositionQueries.KRG_52|].
    destruct n as [|n]; [from_table s GzipPositionQueries.KRG_53|].
    destruct n as [|n]; [from_table s GzipPositionQueries.KRG_54|].
    destruct n as [|n]; [from_file s GzipPositionQueries.KRG_55|].
    destruct n as [|n]; [from_file s GzipPositionQueries.KRG_56|].
    destruct n as [|n]; [from_table s GzipPositionQueries.KRG_57|].
    destruct n as [|n]; [from_table s GzipPositionQueries.KRG_58|].
    lia.
  Qed.
  Lemma advance k t X : (k<59)%N -> 0<=t -> t+64<2^31 ->
    BudKeepD.dT (fun d => MokCapsSA.CAPS X d /\ SysOkD.sys_ok (DslZlibS.zt_sys (d_t d)) /\ positions t (d_h d))
      (DriverWalk.arm resv sc k) (fun _ d => positions (t+64) (d_h d)).
  Proof.
    intros K T L. eapply BudKeepD.dT_conseq; [apply (operations k (t+1) K); unfold GzipPositionRange.limit; lia| |].
    - intros d (C & [W _] & R). split; [split; [replace (t+1-1) with t by lia; exact R|split; [|exact W]]|].
      + intros i g E. exact (MokPrimSA.okh_slot_OI _ _ _ (MokCapsSA.cp_okh _ _ _ C) E).
      + exact (conj (MokCapsSA.cp_bytes _ _ _ C) (MokCapsSA.cp_prog _ _ _ C)).
    - intros a d R. eapply GzRunsKeepD.RUN_mono; [|exact R]; lia.
  Qed.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  Lemma attach k : (k<59)%N -> DriverWalk.framed resv sc B6 L6 B8 NL0 NA0 N0 Y0 k ->
    DriverWalk.positioned resv sc B6 L6 B8 NL0 NA0 N0 Y0 positions k.
  Proof.
    intros K F X kb t d st mo R A n [B T]. pose proof B as (D & [[Cap M] W] & _ & _ & N & L & _).
    pose proof (advance k t X K ltac:(lia) L d st (conj Cap (conj W T))) as G.
    eapply tsafeQ_epost_mono; [eapply MokTickSA.tsafeQ_tall; [exact (F X kb t d st mo R A n B)|exact G]|].
    intros [[x d'] st'] R' A' mo' _ [(n' & E & P) T']. exists n'. exact (conj E (conj P T')).
  Qed.
End Walk.
