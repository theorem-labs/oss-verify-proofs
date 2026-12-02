(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInputAU RealOutFrameAU FileReadWalkAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation DS:= (dstate AsanCtrl.aptr zt zobj).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Local Open Scope Z_scope.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Local Open Scope Z_scope.
Local Notation pc off := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)) (only parsing).
Section Input.
 Context {rc:runConstT}.
 Lemma read F FB R (d:DS) s m c sv (Q:machine_state->Prop)
    (rcw ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> 0<zlength(d_prog d) ->
  let b:=U_u8.u8_val c (to_bytes(d_prog d)) in let next:=U_u8.u8_pc c in
  (forall mx ry y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7 y3 y4 y5 y6,
    MemInvAc lr hp AI (arm_ctxA F FB) R (sd_pc d next) s mx (set_pc c next) ->
    (exists lo mid,dframeA F FB lo mid sv mx) -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    ExecF.evtF psegsAUS R Q (MS (arm_regsSAU F FB (wz (b mod 2+1)) ry (wz (ac_gp F)) (wz RATP_A) y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7
       s6 s7 s8 s9 s10 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileReadWalkAU.vm11 F) y3 y4 y5 y6) FR (wz (pc 0x23d8)) fc None mx (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q (MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 s10 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileReadWalkAU.vm11 F) t3 t4 t5 t6) FR (wz (SAU_ARM_ENTRY 30)) fc None m (seg_rom psegsAUS)).
 Proof.
  intros OK ESP BK LEN FP MC DF DK PL b next K.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.open_frame F FB sv m DF) as (w & l & j & front & cell & back).
  change (SAU_ARM_ENTRY 30) with (pc 0x23c8). unfold arm_regsSAU,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileReadWalkAU.vm11 in *. do 2 zstep.
  eapply ExecF.evtF_cut.
  - eapply (DriverAstrInputAU.read false F FB R d s m c sv w);[exact OK|exact ESP|exact BK|exact FP|exact LEN|exact MC|exact DF|exact DK|exact cell|exact PL].
  - intros ms (ry & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & pos & byte & inv & frame & fk & cell' & pres).
    replace (ret_pc _) with (wz (pc 0x23d0)) by (apply bv_eq;vm_compute;reflexivity).
    cbn [DriverAstrInputAU.value DriverAstrInputAU.cursor] in byte,inv |- *. fold b in byte |- *. fold next in inv.
    do 2 zstep.
    assert (mask:Z.land b 1=b mod 2) by (change (Z.land b (Z.ones 1)=b mod 2);rewrite Z.land_ones by lia;reflexivity).
    rewrite mask.
    eapply K;[exact inv|exact frame|exact fk|exact pres].
 Qed.
End Input.
