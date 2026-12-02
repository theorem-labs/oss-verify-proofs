(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS AFpZoneSAU LawsGlueA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ProgramInputA LocalCursorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl BoundedReadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Section Input.
Context {rc:runConstT}.
Lemma read (cap:Z) F FB R (d:DS) s m c sv hw ra (x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) FR fc :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
 MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
 rw_cells psegsAUS m (ac_s1 F+112) [C8 hw] -> 0<zlength (d_prog d) -> 0<=cap<=65536 ->
 let bs:=to_bytes (d_prog d) in let p:=H_u16.u16_pc c bs in let v:=(H_u16.u16_val c bs) mod (cap+1) in
 ExecF.evtF psegsAUS R (fun ms' => exists (u1 u11 u12 u13 u14 u15 u16 u17:word) mx,
 ms'=MS (mkR u1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz v) u11 u12 u13 u14 u15 u16 u17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
    FR (ret_pc ra) fc None mx (seg_rom psegsAUS) /\
 d_pc d<=p<=d_fe d /\ 0<=v<=cap /\
 MemInvAc librep hp AI (arm_ctxA F FB) R (sd_pc d p) s mx (set_pc c p) /\
 (exists lo mid,dframeA F FB lo mid sv mx) /\ dfkA FB mx /\
 rw_cells psegsAUS mx (ac_s1 F+112) [C8 hw] /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx)
 (MS (mkR ra (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) (wz cap) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
 FR (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)).
Proof.
 intros OK ESP BK FP LEN MC (lo & mid & DF) DK C LP cap_ok. cbv zeta.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available librep hp AI F FB R d s m c OK ESP BK FP MC LP)
    as (V & P & MI & PRE & ST & DEP & ATP & SEP & END & PL & SB & SV & PS & VR & PR & VI & RS & RI & FV & FVS & RPL & RPS & REL & WF).
 pose proof REL as (_ & _ & PC & _ & FE & _).
 pose proof (vw_cur _ WF) as CUR. set (bs:=to_bytes (d_prog d)) in *.
 pose proof (SAU_A54_cl.v_below_s1_54 F OK ESP) as VB.
 pose proof (QueryStackAU.v_belowA F (actx_okA_site F OK)) as VLO.
 pose proof OK as (_ & _ & ROOM & _). unfold ARM_STACK_A in ROOM. unfold SAU_DS_FRAME in ESP.
 assert (D48:ac_lo F+48<=ac_s1 F) by lia.
 assert (E48:ac_s1 F<=V_A F \/ V_A F+VSIZE<=ac_s1 F-48) by (right;unfold VSIZE,SAU_V_SIZE in *;lia).
 eapply ExecF.evtF_cut;[eapply (BoundedReadAU.bounded_read_full R (ac_s1 F) (V_A F) cap c bs (ac_lo F) m FR fc);assumption|].
   intros ms (u1 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & mx & -> & MU & WM & MIx & VT & _).
   pose proof (H_u16.u16_bounds (mv_frame_end c) bs (mv_pc c) ltac:(lia)) as (RANGE & PROG).
   change (0<=H_u16.u16_val c bs<65536) in RANGE.
   assert (PC':d_pc d<=H_u16.u16_pc c bs<=d_fe d) by (unfold H_u16.u16_pc;lia).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.advance librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
     ltac:(operation_cell) ltac:(operation_cell) F FB R d s m mx c sv lo mid (H_u16.u16_pc c bs) 48 OK ESP BK LEN MC DF DK ltac:(lia) PC' VT MU WM MIx)
      as (MCx & DFx & DKx & PRx).
   apply ExecF.evtF_done. exists u1,u11,u12,u13,u14,u15,u16,u17,mx.
   split;[reflexivity|]. split;[exact PC'|]. split;[pose proof (Z.mod_pos_bound (H_u16.u16_val c bs) (cap+1) ltac:(lia));lia|]. split;[exact MCx|]. split;[now exists lo,mid|]. split;[exact DKx|].
   split;[|exact PRx]. eapply rw_cells_transport;[exact C|exact MU|exact WM|]. cbn [disjoint_from cells_size csize].  repeat split;try exact I;lia.
Qed.
End Input.
