(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrDropInputAU DriverAstrRepAU.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DropInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DropStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA ArmStmtSAU.
Section Reader.
Context {rc:runConstT}.
Lemma start Q F FB R d s m c sv lo mid kind FR fc ra x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
 MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m -> 0<zlength (d_prog d) ->
 let b:=u8_val c (to_bytes (d_prog d)) in let pc:=u8_pc c in
 (forall m' y1 y12, MemInvAc librep hp AI (arm_ctxA F FB) R (sd_pc d pc) s m' (set_pc c pc) ->
      dframeA F FB lo mid sv m' -> dfkA FB m' -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' ->
      DropStackAU.saved (ac_s1 F) ra x8 x9 x18 m' -> ExecF.evtF psegsAUS R Q (MS (mkR y1 (wz (ac_s1 F-32)) x3 x4 x5 x6 x7 (wz kind) (wz (V_A F)) (wz b) (wz 0) y12 (wz (V_A F+192)) (wz (18446744073709551615-(V_A F+192))) (wz 16) x16 x17 (wz SHB) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_hdrop+0x40))) fc None m' (seg_rom psegsAUS))) ->
 ExecF.evtF psegsAUS R Q (MS (mkR ra (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hdrop) fc None m (seg_rom psegsAUS)).
Proof.
 intros ok top fake fp len inv df fk live. cbv zeta. intro next.
 destruct (ProgramInputA.available librep hp AI F FB R d s m c ok top fake fp inv live) as
   (vat & pay & mi & pre & stack & depth & high & apart & pend & plen & base & vsh & psh & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
 pose proof ok as (_ & low & long & ab & ab47 & _). pose proof top as sp. unfold SAU_DS_FRAME in sp. unfold ARM_STACK_A in long.
 pose proof (QueryStackAU.v_belowA F (actx_okA_site F ok)) as vlow. unfold SAU_V_SIZE in vlow. pose proof (@ATOP_lo rc) as al.
 eapply DropStackAU.enter;[exact stack|exact mi|exact base|exact sr|exact ir|exact high|lia|lia|].
 intros m1 saved_tmp saved1 st1 mi1 mu1 wm1.
 destruct (DriverAstrDropInputAU.spill F FB R d s m c sv lo mid ok top fake len inv df fk 32 m1 ltac:(lia) mu1 wm1 mi1) as (inv1 & df1 & fk1 & pres1).
 destruct (ProgramInputA.available librep hp AI F FB R d s m1 c ok top fake fp inv1 live) as
    (v1 & p1 & mi1a & pre1 & stack1 & dep1 & high1 & apart1 & end1 & plen1 & base1 & shv1 & shp1 & vr1 & pr1 & img1 & sr1 & ir1 & vf1 & vs1 & pf1 & ps1 & rel1 & wf1).
 assert (space:ac_lo F+16 <= ac_s1 F - 32) by lia.
 assert (sep:ac_s1 F-32<=V_A F \/ V_A F+VSIZE<=ac_s1 F-32-16) by (right;unfold VSIZE;lia).
 assert (rs:ExecF.rng R (ac_lo F) (ac_s1 F-32-ac_lo F)) by (eapply ExecF.rng_sub';[exact sr|lia]).
 eapply ExecF.evtF_cut;[eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof R (ac_s1 F-32) (V_A F) c (to_bytes (d_prog d)) (ac_lo F));assumption|].
 intros ms (b1 & b11 & b12 & b13 & b14 & b15 & m2 & -> & mu2 & wm2 & mi2 & v2 & _).
 eapply DropStackAU.after_byte;[unfold amem_rng,SHB,HIGHMEM_LO in vr;lia|lia|exact (proj1 (proj2 pre))|].
 assert (mu:munch (LocalCursorA.writes F 64) m m2).
 { eapply munch_trans;[eapply munch_weaken;[|exact mu1]|eapply munch_weaken;[|exact mu2]];
     intros a outside_;cbn [LocalCursorA.writes outside] in *;intuition lia. }
 destruct (DriverAstrDropInputAU.operand F FB R d s m c sv lo mid ok top fake len inv df fk m2 v2 mu (wmono_trans _ _ _ _ wm1 wm2) mi2)
   as (inv2 & df2 & fk2 & pres2). eapply next;[exact inv2|exact df2|exact fk2|exact pres2|].
 unfold DropStackAU.saved in *.  eapply rw_cells_transport;[exact saved1|exact mu2|exact wm2|].
 cbn [disjoint_from cells_size csize]. repeat split;try exact I;lia.
Qed.
End Reader.
