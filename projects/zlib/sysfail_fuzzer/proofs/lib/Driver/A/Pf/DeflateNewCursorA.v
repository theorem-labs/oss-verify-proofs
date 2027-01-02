(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA StackA ShadowA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA LocalCursorA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewReadsA DeflateNewWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
Import ListNotations.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation librep := LibRepFullA.librepFullA.
#[local] Abbreviation hp := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel DeflateNewOperands.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Module O := DeflateNewOperands.
Local Open Scope Z_scope.
Section Reads.
Context {rc:runConstT}.
Lemma run (Q:machine_state->Prop) F FB R (d:DS) s m c sv lo mid (FR:bvmap 5 word) (fc:bv 32)
(x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
 actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> ABase.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
 MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> 0<zlength (d_prog d) ->
 let P:=to_bytes (d_prog d) in let c5:=O.after 5 c in let d5:=sd_pc d (mv_pc c5) in
 (forall m5 u10 u11 u12 u13 u14 u15,
    MemInvAc librep hp AI (arm_ctxA F FB) R d5 s m5 c5 -> dframeA F FB lo mid sv m5 -> dfkA FB m5 ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m m5 -> DeflateNewModel.read5 d=(O.args c P,d5) ->
    ExecF.evtF psegsAS R Q (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 u10 u11 u12 u13 u14 u15 x16 x17 x18 x19 (wz (V_A F)) x21 (wz (O.value 0 c P mod 12-2)) (wz (O.value 1 c P mod 11)) (wz (O.value 2 c P mod 6)) x25 (wz (DeflateNewModel.width (O.value 3 c P mod 8) (O.value 4 c P mod 3))) (wz (SHB)) x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x3810))) fc None m5 (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS R Q (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (V_A F)) x21 x22 x23 x24 x25 x26 (wz (SHB)) x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_step+0x14f8))) fc None m (seg_rom psegsAS)).
Proof.
 intros ctx top fake fp len inv df fk live. cbv zeta. intros done.
 destruct (ProgramInputA.available librep hp AI F FB R d s m c ctx top fake fp inv live) as
    (vat & payload & mi & pre & stk & room & high & apart & pend & plen & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
 destruct (O.read5 _ _ _ d c rel wf) as (args & rel5 & wf5).
 pose proof rel as (_ & _ & pc & _ & fe & _).
 pose proof (vw_cur _ wf) as old.
 pose proof (O.cursor_bounds 5 c ltac:(lia)) as bounds.
 eapply (DeflateNewReadsA.run Q R m (V_A F) c (to_bytes (d_prog d)) FR fc);
   [exact vat|exact payload|exact mi|exact pre|exact plen|exact shv|exact shp|exact vr|exact pr|exact vf|exact vs|exact pf|exact ps|].
 intros m5 u10 u11 u12 u13 u14 u15 vat5 writes mono mi5.
 assert (wide:munch (LocalCursorA.writes F 0) m m5) by (eapply munch_weaken;[|exact writes];intros x off;exact (conj (proj1 off) I)).
 pose proof (O.state_after 5 c) as cell.
 destruct (LocalCursorA.advance librep hp AI ltac:(operation_frame) ltac:(operation_frame)
   ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) F FB R d s m m5 c sv lo mid (mv_pc (O.after 5 c)) 0
   ctx top fake len inv df fk ltac:(lia) ltac:(lia) ltac:(rewrite <-cell; exact vat5) wide mono mi5)
   as (inv5 & df5 & fk5 & kept).
 rewrite <-cell in inv5. exact (done m5 u10 u11 u12 u13 u14 u15 inv5 df5 fk5 kept args).
Qed.
End Reads.
