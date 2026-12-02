(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrInputAU DriverAstrRepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ArmInputAU CloseReadWalkAU ClosePathAU RealHandleEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation DS:= (dstate AsanCtrl.aptr zt zobj).
Section Input.
 Context {rc:runConstT}.
 Lemma read F FB R (d:DS) s m c sv pv w (Q:machine_state->Prop)
    (rcw ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  rw_cells psegsAUS m (ac_s1 F+112) [C8 w] -> 0<zlength(d_prog d) -> 0<=pv<2^64 ->
  let b:=U_u8.u8_val c (to_bytes(d_prog d)) in let pc:=U_u8.u8_pc c in
  (forall mx x21 ry y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7 y3 y4 y5 y6,
    (pv<>0 -> x21=wz (b mod 3)) -> MemInvAc lr hp AI (arm_ctxA F FB) R (sd_pc d pc) s mx (set_pc c pc) ->
    (exists lo mid,dframeA F FB lo mid sv mx) -> dfkA FB mx -> rw_cells psegsAUS mx (ac_s1 F+112) [C8 w] ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    ExecF.evtF psegsAUS R Q (MS (arm_regsSAU F FB x21 ry (wz (ac_gp F)) (wz RATP_A) y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7
       (wz pv) s7 s8 s9 s10 (wz (V_A F)) y3 y4 y5 y6) FR (wz (if pv=?0 then ClosePathAU.skip else ClosePathAU.dispatch)) fc None mx (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q (MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) FR (wz (RealHandleEntryAU.resume RealHandleEntryAU.CloseGzip)) fc None m (seg_rom psegsAUS)).
 Proof.
  intros OK ESP BK LEN FP MC (lo & mid & DF) DK CELL PL PR b pc K.
  unfold arm_regsSAU in *. apply CloseReadWalkAU.prepare.
  eapply ExecF.evtF_cut.
  - eapply (DriverAstrInputAU.read false F FB R d s m c sv w);[exact OK|exact ESP|exact BK|exact FP|exact LEN|exact MC|now exists lo,mid|exact DK|exact CELL|exact PL].
  - intros ms (ry & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & PC & BR & MQ & DQ & KQ & CW & PRES).
    replace (ret_pc _) with (wz 0x8cfdc) by (apply bv_eq;vm_compute;reflexivity).
    eapply CloseReadWalkAU.after;[exact PR|exact BR|]. intros x21 y0 y1 y2 VALUE.
    eapply K;[exact VALUE|exact MQ|exact DQ|exact KQ|exact CW|exact PRES].
 Qed.
End Input.
