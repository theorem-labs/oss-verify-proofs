(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
Import ListNotations.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation librep := DriverAstrRepAU.rep.
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.

Local Open Scope Z_scope.

Section Input.
Context {rc:runConstT}.
Variables (F : actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
 (sv:list word) (lo mid:list BvBase.byte).
Hypotheses (ok:actx_okA F) (sp:ac_sp F=ac_s1 F+SAU_DS_FRAME) (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024)) (len:length sv=13%nat)
 (inv:MemInvAc librep hp AI (arm_ctxA F FB) R d s m c) (df:dframeA F FB lo mid sv m) (fk:dfkA FB m).

Definition state d' c' m' := MemInvAc librep hp AI (arm_ctxA F FB) R d' s m' c' /\
 dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
Lemma spill depth m' : 0<=depth<=64 -> munch [(ac_s1 F-depth,ac_s1 F)] m m' ->
 wmono psegsAUS m m' -> mem_inv psegsAUS m' -> state d c m'.
Proof.
 intros dep mu mono mi. apply MemInvAc_iff in inv as (LA & LBL & er & opened).
 pose proof opened as (vat & rel & wf & _).
 pose proof (QueryStackAU.v_belowA F (actx_okA_site F ok)) as vlow.
 pose proof ok as (_&_&room&_). unfold ARM_STACK_A in room. unfold SAU_DS_FRAME in sp.
 assert (vat' : VAT psegsAUS m' (V_A F) c).
 { eapply rw_cells_transport;[exact vat|exact mu|exact mono|]. rewrite vcells_size. cbn [disjoint_from]. unfold VSIZE,SAU_V_SIZE in *;repeat split;lia. }
 assert (writes:munch (LocalCursorA.operand_writes F 64) m m') by
  (eapply munch_weaken;[|exact mu];intros a outside_;cbn [LocalCursorA.operand_writes outside] in *;intuition lia).
 destruct (LocalCursorA.operand_open librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
     ltac:(DriverAstrCallsAU.operation_frame) ltac:(CoreCallsAU.operation_cell) ltac:(CoreCallsAU.operation_cell)
     F FB R d d s m m' c c sv lo mid 64 LA LBL er ok sp fake len opened df fk ltac:(lia)
     vat' rel wf eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl writes mono mi) as (inv' & more).
 split;[apply MemInvAc_iff;now exists LA,LBL,er|exact more].
Qed.

Lemma operand m' : VAT psegsAUS m' (V_A F) (set_pc c (u8_pc c)) ->
 munch (LocalCursorA.writes F 64) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
 state (sd_pc d (u8_pc c)) (set_pc c (u8_pc c)) m'.
Proof.
 intros cell mu mono mi. pose proof inv as copy. apply MemInvAc_iff in copy as (LA & LBL & er & _ & rel & wf & _).
 pose proof rel as (_&_&pc&_&fe&_). pose proof (vw_cur _ wf) as cur.
 assert (progress:d_pc d<=u8_pc c<=d_fe d) by (unfold u8_pc;destruct (Z.ltb_spec (mv_pc c) (mv_frame_end c));lia).
 exact (LocalCursorA.advance librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
     ltac:(DriverAstrCallsAU.operation_frame) ltac:(CoreCallsAU.operation_cell) ltac:(CoreCallsAU.operation_cell)
     F FB R d s m m' c sv lo mid (u8_pc c) 64 ok sp fake len inv df fk ltac:(lia) progress cell mu mono mi).
Qed.
End Input.
