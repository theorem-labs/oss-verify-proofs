(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CloseForgetA ClosePathA CloseReturnA CloseTailWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CloseSelection.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A37_proof.
Module W:=ClosePathA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
Section Forget.
 Context {rc:runConstT}.
 Lemma clear F FB R (d:DS) s m c sv lo mid la lbl i n pv rcw s7 s8 s9 s10
    (Q:machine_state->Prop) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> CloseReturnA.pending (arm_ctxA F FB) R d s m c la lbl i ->
  dframeA F FB lo mid sv m -> dfkA FB m -> 0<zlength(d_prog d) -> 0<=pv<2^64 -> CloseSelection.selected c i n pv -> (i<16)%N ->
  (forall mx c' ry y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7 y3 y4 y5 y6,
    MemInvAc lr hp AI (arm_ctxA F FB) R (ArmSpecSA.hclr i d) s mx c' ->
    dframeA F FB lo mid sv mx -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx ->
    ExecF.evtF psegsAS R Q (MS (arm_regsSA F FB rcw ry (wz (ac_gp F)) (wz RATP_A) y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7
       (wz 1) s7 s8 s9 s10 (wz SHB) y3 y4 y5 y6) FR (wz CloseTailWalkA.count) fc None mx (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS R Q (MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
        (wz pv) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6) FR (wz W.before_forget) fc None m (seg_rom psegsAS)).
 Proof.
  intros OK ESP BK LEN FP PN DF DK PL PR SEL IR K.
  unfold arm_regsSA in *. eapply (CloseForgetA.forget F FB R d s m c la lbl lo mid sv i n pv Q FR fc);
       [exact OK|exact FP|exact ESP|exact BK|exact PN|exact LEN|exact DF|exact DK|exact PR|exact SEL|exact IR|].
  intros mx cx ry y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7 y3 y4 y5 y6 MF DFx DKx PM.
  apply W.forgotten. eapply K; eassumption.
 Qed.
End Forget.
