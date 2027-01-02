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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CloseOperandA CloseReadWalkA ClosePathA RealHandleEntryA SA_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA LocalCursorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation DS:= (dstate AsanCtrl.aptr zt zobj).
Section Input.
 Context {rc:runConstT}.
 Lemma read F FB R (d:DS) s m c sv pv w (Q:machine_state->Prop)
    (rcw ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  rw_cells psegsAS m (ac_s1 F+112) [C8 w] -> 0<zlength(d_prog d) -> 0<=pv<2^64 ->
  let b:=U_u8.u8_val c (to_bytes(d_prog d)) in let pc:=U_u8.u8_pc c in
  (forall mx x21 ry y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7 y3 y4 y5 y6,
    (pv<>0 -> x21=wz (b mod 3)) -> MemInvAc lr hp AI (arm_ctxA F FB) R (sd_pc d pc) s mx (set_pc c pc) ->
    (exists lo mid,dframeA F FB lo mid sv mx) -> dfkA FB mx -> rw_cells psegsAS mx (ac_s1 F+112) [C8 w] ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx ->
    ExecF.evtF psegsAS R Q (MS (arm_regsSA F FB x21 ry (wz (ac_gp F)) (wz RATP_A) y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7
       (wz pv) s7 s8 s9 s10 (wz SHB) y3 y4 y5 y6) FR (wz (if pv=?0 then ClosePathA.skip else ClosePathA.dispatch)) fc None mx (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS R Q (MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6) FR (wz (RealHandleEntryA.resume RealHandleEntryA.CloseGzip)) fc None m (seg_rom psegsAS)).
 Proof.
  intros OK ESP BK LEN FP MC (lo & mid & DF) DK CELL PL PR b pc K.
  destruct (ProgramInputA.available lr hp AI F FB R d s m c OK ESP BK FP MC PL) as
    (V & PAY & MI & PRE & _ & _ & _ & _ & _ & LP & _ & VSH & PSH & VA & PA & _ & _ & _ & RV & RS & RP & RHS & REL & WF).
  pose proof REL as (_ & _ & CP & _ & FE & _). pose proof (vw_cur _ WF) as CU.
  assert (P1:d_pc d<=pc<=d_fe d) by (unfold pc;rewrite <-CP,<-FE;apply U_u8.u8_pc_mono;lia).
  unfold arm_regsSA in *. eapply (CloseOperandA.read _ R (V_A F) c (to_bytes(d_prog d)) m);
    [exact V|exact PAY|exact MI|exact PRE|exact LP|exact VSH|exact PSH|exact VA|exact PA|exact RV|exact RS|exact RP|exact RHS|].
  intros mx y10 y11 y12 y13 VT PP MIx VSHx PSHx MU WM.
  destruct (LocalCursorA.advance lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
    F FB R d s m mx c sv lo mid pc 0 OK ESP BK LEN MC DF DK ltac:(lia) P1 VT
    ltac:(intros a OUT;apply MU;unfold LocalCursorA.writes in OUT;cbn [outside] in *;tauto) WM MIx) as (MCx & DFx & DKx & PRx).
  eapply CloseReadWalkA.after;[exact PR|]. eapply K;[reflexivity|exact MCx|now exists lo,mid|exact DKx| |exact PRx].
  eapply rw_cells_transport;[exact CELL|exact MU|exact WM|].
  pose proof (SA_A54_cl.v_below_s1_54 F OK ESP) as VB. cbn [disjoint_from cells_size csize];intuition lia.
 Qed.
End Input.
