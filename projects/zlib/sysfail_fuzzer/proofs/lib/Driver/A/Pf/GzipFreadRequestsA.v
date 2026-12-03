(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk RunConst MState PropExec ZBridge Image Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame RTlsA ArmStmtSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadFinishA GzipFreadReturnA GzipFreadOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadEarlyA GzipFreadZeroA GzipFreadDriverA GzipFreadSeriousA GzipFreadCallA GzipGetcCallerA GzErrorCallA GzRdOpsNrLeafPfA GzipFreadSetupA GzipFreadOperationA GzipFreadWrongModeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA ArmGzLeafRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A04_cur.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA ShadowA ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAS.f_dsl_step+off)).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation buf := AddrAS.d_sc_io.
Local Notation what := (DslBytes.s "  data"%string).
Local Notation image := psegsAS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Module Finish := GzipFreadFinishA.
Module Continuation := GzipFreadReturnA.
Module Output := GzipFreadOutputA.
Module Call := GzipFreadCallA.
Module Native := GzRdOpsNrLeafPfA.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA.
Module Op := GzipFreadOperationA.
Module Setup := GzipFreadSetupA.
Module Slot := Setup.Slot.
Module Driver := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverOperationsA.
Module Public := GzipFreadDriverA.
Module Early := GzipFreadEarlyA.
Section Arm.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition active g size items :=
  gz_mode g=GZ_READ /\ ~Early.stopped g /\ (gz_again g<>0 \/ 0<size*items).
Theorem active_when (domain:actxA->DS->(word->option byte)->gzst->Z->Z->Prop)
    (native:Public.callee_when resv (fun F d m g size items=>domain F d m g size items /\ active g size items)) :
  Public.callee_when resv domain.
Proof.
  intros F FB R d s m c sv idx e g p ov size items a4 a5 a6 a7 rr re t0 t1 t2 t3 t4 t5 t6 fr fc
    ok top block fp len mem frame fake inv src form owned shape spills.
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [read|wrong];
    [|eapply GzipFreadWrongModeA.read;eassumption].
  assert (cases:Early.stopped g \/ ~Early.stopped g).
  { unfold Early.stopped. destruct (GzReadM.gz_serious g),(Z.eq_dec (gz_again g) 0),(Z.eq_dec (gz_have g) 0);
      intuition congruence. }
  destruct cases as [(serious & again & have)|available];[eapply GzipFreadSeriousA.read;eassumption|].
  assert (bounds:0<=size<2^64 /\ 0<=items<2^64) by (destruct ov;lia).
  destruct (Z.eq_dec (gz_again g) 0) as [again|retry];[|eapply native;try eassumption;unfold active;tauto].
  destruct (Z.eq_dec (size*items) 0) as [empty|positive].
  - eapply GzipFreadZeroA.read;try solve [eassumption|lia].
  - eapply native;try eassumption. split;[exact owned|]. unfold active;repeat split;try assumption;right;nia.
Qed.
Theorem fread (native:Public.callee_for resv active) : Driver.operation resv 40%N.
Proof.
  apply Public.fread_from_callee,active_when. intros until fc.
  intros ok top block fp len mem frame fake inv src form [_ selected] shape spills.
  eapply native;eassumption.
Qed.
End Arm.
