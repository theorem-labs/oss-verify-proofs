(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA StackA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA LibRepA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ReadShortAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Module U8:=U_u8.
Local Open Scope Z_scope.
Definition value (wide:bool) c bs := if wide then H_u16.u16_val c bs else U8.u8_val c bs.
Definition cursor (wide:bool) c bs := if wide then H_u16.u16_pc c bs else U8.u8_pc c.
Definition entry (wide:bool) : Z := if wide then AddrAUS.f_dsl_u16 else AddrAUS.f_dsl_u8.
Section Input.
Context {rc:runConstT}.
Lemma read_frame_writes (wide:bool) F FB R (d:DS) s m c sv lo mid ra (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) FR fc :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
 MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
 0<zlength (d_prog d) ->
 let bs:=to_bytes (d_prog d) in let p:=cursor wide c bs in let v:=value wide c bs in
 ExecF.evtF psegsAUS R (fun ms' => exists (u1 u11 u12 u13 u14 u15 u16 u17:word) mx,
 ms'=MS (mkR u1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz v) u11 u12 u13 u14 u15 u16 u17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
    FR (ret_pc ra) fc None mx (seg_rom psegsAUS) /\
 d_pc d<=p<=d_fe d /\ 0<=v<(if wide then 65536 else 256) /\
 MemInvAc librep hp AI (arm_ctxA F FB) R (sd_pc d p) s mx (set_pc c p) /\
 dframeA F FB lo mid sv mx /\ dfkA FB mx /\
 munch [(V_A F+16,V_A F+24);(ac_s1 F-(if wide then 48 else 16),ac_s1 F)] m mx /\
 wmono psegsAUS m mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx)
 (MS (mkR ra (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
 FR (wz (entry wide)) fc None m (seg_rom psegsAUS)).
Proof.
 intros OK ESP BK FP LEN MC DF DK LP. cbv zeta.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available librep hp AI F FB R d s m c OK ESP BK FP MC LP)
    as (V & P & MI & PRE & ST & DEP & ATP & SEP & END & PL & SB & SV & PS & VR & PR & VI & RS & RI & FV & FVS & RPL & RPS & REL & WF).
 pose proof REL as (_ & _ & PC & _ & FE & _).
 pose proof (vw_cur _ WF) as CUR. set (bs:=to_bytes (d_prog d)) in *.

 pose proof (QueryStackAU.v_belowA F (actx_okA_site F OK)) as VLO.
 pose proof OK as (_ & _ & ROOM & _). unfold ARM_STACK_A in ROOM. unfold SAU_DS_FRAME in ESP.
 assert (VB:V_A F+24<=ac_s1 F-64) by (unfold SAU_V_SIZE in VLO;lia).
 assert (D48:ac_lo F+48<=ac_s1 F) by lia.
 assert (E48:ac_s1 F<=V_A F \/ V_A F+VSIZE<=ac_s1 F-48) by (right;unfold VSIZE,SAU_V_SIZE in *;lia).
 destruct wide;cbn [cursor value entry].
 - eapply ExecF.evtF_cut;[eapply (ReadShortAU.short_read R (ac_s1 F) (V_A F) c bs (ac_lo F) m FR fc);assumption|].
   intros ms (u1 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & mx & -> & MU & WM & MIx & VT & _).
   pose proof (H_u16.u16_bounds (mv_frame_end c) bs (mv_pc c) ltac:(lia)) as (RANGE & PROG).
   change (0<=H_u16.u16_val c bs<65536) in RANGE.
   assert (PC':d_pc d<=H_u16.u16_pc c bs<=d_fe d) by (unfold H_u16.u16_pc;lia).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.advance librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
     ltac:(operation_cell) ltac:(operation_cell) F FB R d s m mx c sv lo mid (H_u16.u16_pc c bs) 48 OK ESP BK LEN MC DF DK ltac:(lia) PC' VT MU WM MIx)
      as (MCx & DFx & DKx & PRx).
   apply ExecF.evtF_done. exists u1,u11,u12,u13,u14,u15,u16,u17,mx.
   split;[reflexivity|]. split;[exact PC'|]. split;[exact RANGE|]. split;[exact MCx|]. split;[exact DFx|]. split;[exact DKx|].
   exact (conj MU (conj WM PRx)).
 - eapply ExecF.evtF_cut;[eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof R (ac_s1 F) (V_A F) c bs (ac_lo F) m);assumption|].
   intros ms (u1 & u11 & u12 & u13 & u14 & u15 & mx & -> & MU & WM & MIx & VT & _).
   assert (PC':d_pc d<=U8.u8_pc c<=d_fe d) by (unfold U8.u8_pc;destruct (Z.ltb_spec (mv_pc c) (mv_frame_end c));lia).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.advance librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
     ltac:(operation_cell) ltac:(operation_cell) F FB R d s m mx c sv lo mid (U8.u8_pc c) 16 OK ESP BK LEN MC DF DK ltac:(lia) PC' VT MU WM MIx)
      as (MCx & DFx & DKx & PRx).
   apply ExecF.evtF_done. exists u1,u11,u12,u13,u14,u15,x16,x17,mx.
   split;[reflexivity|]. split;[exact PC'|]. split;[apply U8.u8_val_range|]. split;[exact MCx|]. split;[exact DFx|]. split;[exact DKx|].
   exact (conj MU (conj WM PRx)).
Qed.
Lemma read_frame (wide:bool) F FB R (d:DS) s m c sv lo mid ra (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) FR fc :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
 MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
 0<zlength (d_prog d) ->
 let bs:=to_bytes (d_prog d) in let p:=cursor wide c bs in let v:=value wide c bs in
 ExecF.evtF psegsAUS R (fun ms' => exists (u1 u11 u12 u13 u14 u15 u16 u17:word) mx,
 ms'=MS (mkR u1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz v) u11 u12 u13 u14 u15 u16 u17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
    FR (ret_pc ra) fc None mx (seg_rom psegsAUS) /\
 d_pc d<=p<=d_fe d /\ 0<=v<(if wide then 65536 else 256) /\
 MemInvAc librep hp AI (arm_ctxA F FB) R (sd_pc d p) s mx (set_pc c p) /\
 dframeA F FB lo mid sv mx /\ dfkA FB mx /\
 (forall B cs,ac_s1 F<=B -> rw_cells psegsAUS m B cs -> rw_cells psegsAUS mx B cs) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx)
 (MS (mkR ra (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
 FR (wz (entry wide)) fc None m (seg_rom psegsAUS)).
Proof.
 intros OK ESP BK FP LEN MC DF DK LP. cbv zeta.
 eapply ExecF.evtF_mono.
 { eapply (read_frame_writes wide F FB R d s m c sv lo mid); eassumption. }
 intros ms (r & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & PC & val & MX & FX & KX & writes & mono & pres).
 exists r,b1,b2,b3,b4,b5,b6,b7,mx. split; [reflexivity|]. split; [exact PC|]. split; [exact val|].
 split; [exact MX|]. split; [exact FX|]. split; [exact KX|]. split; [|exact pres].
 intros B cs lower cells.
 pose proof (QueryStackAU.v_belowA F (actx_okA_site F OK)) as below.
 pose proof OK as (_ & _ & room & _).
 unfold ARM_STACK_A in room. unfold SAU_DS_FRAME in ESP.
 eapply rw_cells_transport; [exact cells|exact writes|exact mono|].
 cbn [disjoint_from cells_size csize]. unfold SAU_V_SIZE in below.
 destruct wide; repeat split; try exact I; lia.
Qed.
Lemma read (wide:bool) F FB R (d:DS) s m c sv hw ra (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) FR fc :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
 MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
 rw_cells psegsAUS m (ac_s1 F+112) [C8 hw] -> 0<zlength (d_prog d) ->
 let bs:=to_bytes (d_prog d) in let p:=cursor wide c bs in let v:=value wide c bs in
 ExecF.evtF psegsAUS R (fun ms' => exists (u1 u11 u12 u13 u14 u15 u16 u17:word) mx,
 ms'=MS (mkR u1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz v) u11 u12 u13 u14 u15 u16 u17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
    FR (ret_pc ra) fc None mx (seg_rom psegsAUS) /\
 d_pc d<=p<=d_fe d /\ 0<=v<(if wide then 65536 else 256) /\
 MemInvAc librep hp AI (arm_ctxA F FB) R (sd_pc d p) s mx (set_pc c p) /\
 (exists lo mid,dframeA F FB lo mid sv mx) /\ dfkA FB mx /\
 rw_cells psegsAUS mx (ac_s1 F+112) [C8 hw] /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx)
 (MS (mkR ra (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
 FR (wz (entry wide)) fc None m (seg_rom psegsAUS)).
Proof.
 intros ok top fake fp len inv (lo & mid & df) fk cell live. cbv zeta.
 eapply ExecF.evtF_cut;[eapply (read_frame wide F FB R d s m c sv lo mid ra);eassumption|].
 intros ms (r1 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & mx & -> & bound & value_bound & inv' & df' & fk' & saved & pres).
 apply ExecF.evtF_done. exists r1,r11,r12,r13,r14,r15,r16,r17,mx. split;[reflexivity|].
 split;[exact bound|]. split;[exact value_bound|]. split;[exact inv'|]. split;[now exists lo,mid|].
 split;[exact fk'|]. split;[apply saved;[lia|exact cell]|exact pres].
Qed.
End Input.
