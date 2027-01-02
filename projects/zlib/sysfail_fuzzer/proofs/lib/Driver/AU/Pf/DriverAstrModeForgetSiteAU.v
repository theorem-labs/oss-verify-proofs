(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrModeForgetAU DriverAstrModeReturnAU DriverAstrRepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CloseForgetAU ClosePathAU CloseReturnAU CloseTailWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CloseSelection.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferContractAU.
Module W:=ClosePathAU.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
Section Forget.
 Context {rc:runConstT}.
 Lemma clear F FB R (d:DS) s m c sv lo mid la lbl i n pv rcw s7 s8 s9 s10
    (Q:machine_state->Prop) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> DriverAstrModeReturnAU.pending (arm_ctxA F FB) R d s m c la lbl i ->
  dframeA F FB lo mid sv m -> dfkA FB m -> 0<zlength(d_prog d) -> 0<=pv<2^64 -> CloseSelection.selected c i n pv -> (i<16)%N ->
  (forall mx c' ry y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7 y3 y4 y5 y6,
    MemInvAc lr hp AI (arm_ctxA F FB) R (ArmSpecSA.hclr i d) s mx c' ->
    dframeA F FB lo mid sv mx -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    ExecF.evtF psegsAUS R Q (MS (arm_regsSAU F FB rcw ry (wz (ac_gp F)) (wz RATP_A) y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7
       (wz 1) s7 s8 s9 s10 (wz (V_A F)) y3 y4 y5 y6) FR (wz CloseTailWalkAU.count) fc None mx (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q (MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
        (wz pv) s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) FR (wz W.before_forget) fc None m (seg_rom psegsAUS)).
 Proof.
  intros OK ESP BK LEN FP PN DF DK PL PR SEL IR K.
  unfold arm_regsSAU in *. apply W.setup.
  eapply DriverAstrModeForgetAU.call with (F:=F) (FB:=FB) (d:=d) (s:=s) (c:=c) (slot:=i) (tag:=n) (LA0:=la) (LBL0:=lbl);
    [exact OK|exact ESP|exact BK|exact LEN|exact FP|exact PN|exact DF|exact DK|exact PL|exact PR|exact SEL|exact IR|].
  intros mx cx MF DFx DKx PM y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7 y3 y4.
  replace (ret_pc _) with (wz W.after_forget) by (apply bv_eq;vm_compute;reflexivity).
  apply W.forgotten. eapply K; eassumption.
 Qed.
End Forget.
