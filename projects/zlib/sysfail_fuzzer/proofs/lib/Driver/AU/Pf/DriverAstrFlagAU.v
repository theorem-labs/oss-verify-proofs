(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA StackA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA LibRepA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require NativeFlagAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_flag_spec_r2.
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
Definition changes F := [(V_A F + 16,V_A F + 24);(V_A F + 576,V_A F + 584);(ac_s1 F - 64,ac_s1 F)].
Section Operand.
Context {rc:runConstT}.
Lemma open_scoped LA LBL er F FB R d s m c sv lo mid FR fc ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :
 actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
 length sv = 13%nat -> MemInvAo librep hp AI (arm_ctxA F FB) R d s m c LA LBL er ->
 dframeA F FB lo mid sv m -> 0 < zlength (d_prog d) ->
 let result := FlagModel.flagD d in let cell := flag_vmc c (to_bytes (d_prog d)) in
 ExecF.evtF psegsAUS R
 (fun ms => exists x1' x5' x11' x12' x13' x14' x15' x16' x17' m',
    ms = MS (mkR x1' (wz (ac_s1 F)) x3 x4 x5' x6 x7 x8 x9 (wz (Z.b2z (fst result))) x11' x12' x13' x14' x15' x16' x17'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc ra) fc None m' (seg_rom psegsAUS) /\
    MemInvAo librep hp AI (arm_ctxA F FB) R (snd result) s m' cell LA LBL er /\
    dframeA F FB lo mid sv m' /\ (dfkA FB m -> dfkA FB m') /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' /\
    munch (changes F) m m' /\ wmono psegsAUS m m')
 (MS (mkR ra (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_flag) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx sp fake fp len opened df live. cbv zeta.
 assert (inv:MemInvAc librep hp AI (arm_ctxA F FB) R d s m c) by (apply MemInvAc_iff;now exists LA,LBL,er).
 destruct (ProgramInputA.available librep hp AI F FB R d s m c ctx sp fake fp inv live) as
    (vat & payload & mi & pre & stk & room & high & apart & pend & plen & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
 pose proof (FlagModel.ready hp _ _ d c rel wf) as ready.
 pose proof (FlagModel.flag_sim hp _ _ d c rel wf) as (value & rel' & wf' & stay).
 pose proof stay as (prog & cfg & fe & handles & table & arena & blocks & sched & alloc & _).
 pose proof (QueryStackAU.v_belowA F (actx_okA_site F ctx)) as vlow.
 pose proof ctx as (_ & _ & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in sp.
 assert (space : ac_lo F+64 <= ac_s1 F) by lia.
 assert (sep : ac_s1 F <= V_A F \/ V_A F + VSIZE <= ac_s1 F-64) by (right;unfold VSIZE,SAU_V_SIZE in *;lia).
 eapply ExecF.evtF_cut.
 - eapply (NativeFlagAU.flag R (ac_s1 F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
     assumption.
 - intros ms (a1 & a5 & a11 & a12 & a13 & a14 & a15 & a16 & a17 & m' & -> & mu & wm & mi' & cell & _).
   assert (writes : munch (LocalCursorA.operand_writes F 64) m m').
   { eapply munch_weaken; [|exact mu]. intros a outside_. cbn [LocalCursorA.operand_writes outside] in *.
     unfold SAU_V_SIZE in outside_. intuition lia. }
   destruct (LocalCursorA.operand_state librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
      ltac:(operation_cell) ltac:(operation_cell) F FB R d (snd (FlagModel.flagD d)) s m m' c _ sv lo mid 64 LA LBL er
      ctx sp fake len opened df ltac:(lia) cell rel' wf' eq_refl eq_refl arena handles table blocks prog cfg sched alloc
      (FlagModel.steps d) writes wm mi') as (opened' & df' & area & shadow & kept).
   apply ExecF.evtF_done. exists a1,a5,a11,a12,a13,a14,a15,a16,a17,m'. split;[now rewrite value|].
   split;[exact opened'|].
   split;[exact df'|]. split;[intros fk;exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dfkA_keepSA FB m m' _ fk writes wm area shadow)|].
   exact (conj kept (conj mu wm)).
Qed.
Lemma open_call LA LBL er F FB R d s m c sv lo mid FR fc ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :
 actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
 length sv = 13%nat -> MemInvAo librep hp AI (arm_ctxA F FB) R d s m c LA LBL er ->
 dframeA F FB lo mid sv m -> dfkA FB m -> 0 < zlength (d_prog d) ->
 let result := FlagModel.flagD d in let cell := flag_vmc c (to_bytes (d_prog d)) in
 ExecF.evtF psegsAUS R
 (fun ms => exists x1' x5' x11' x12' x13' x14' x15' x16' x17' m',
    ms = MS (mkR x1' (wz (ac_s1 F)) x3 x4 x5' x6 x7 x8 x9 (wz (Z.b2z (fst result))) x11' x12' x13' x14' x15' x16' x17'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc ra) fc None m' (seg_rom psegsAUS) /\
    MemInvAo librep hp AI (arm_ctxA F FB) R (snd result) s m' cell LA LBL er /\
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\
    munch (changes F) m m' /\ wmono psegsAUS m m')
 (MS (mkR ra (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_flag) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx sp fake fp len opened df fk live. cbv zeta.
 eapply ExecF.evtF_mono.
 - eapply (open_scoped LA LBL er);[exact ctx|exact sp|exact fake|exact fp|exact len|exact opened|exact df|exact live].
 - intros ms (a1 & a5 & a11 & a12 & a13 & a14 & a15 & a16 & a17 & mx & regs & inv & df' & close & pres & mu & wm).
   exists a1,a5,a11,a12,a13,a14,a15,a16,a17,mx. split;[exact regs|]. split;[exact inv|]. split;[exact df'|].
   split;[exact (close fk)|]. split;[|exact (conj mu wm)].
   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres]. intros x inside;now right.
Qed.
Lemma call F FB R d s m c sv lo mid FR fc ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :
 actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
 length sv = 13%nat -> MemInvAc librep hp AI (arm_ctxA F FB) R d s m c ->
 dframeA F FB lo mid sv m -> dfkA FB m -> 0 < zlength (d_prog d) ->
 let result := FlagModel.flagD d in let cell := flag_vmc c (to_bytes (d_prog d)) in
 ExecF.evtF psegsAUS R
 (fun ms => exists x1' x5' x11' x12' x13' x14' x15' x16' x17' m',
    ms = MS (mkR x1' (wz (ac_s1 F)) x3 x4 x5' x6 x7 x8 x9 (wz (Z.b2z (fst result))) x11' x12' x13' x14' x15' x16' x17'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc ra) fc None m' (seg_rom psegsAUS) /\
    MemInvAc librep hp AI (arm_ctxA F FB) R (snd result) s m' cell /\
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\
    munch (changes F) m m' /\ wmono psegsAUS m m')
 (MS (mkR ra (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_flag) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake fp len closed df fk live. apply MemInvAc_iff in closed as (LA & LBL & er & opened).
 cbv zeta. eapply ExecF.evtF_mono.
 - eapply (open_call LA LBL er);[exact ctx|exact top|exact fake|exact fp|exact len|exact opened|exact df|exact fk|exact live].
 - intros ms (a1 & a5 & a11 & a12 & a13 & a14 & a15 & a16 & a17 & mx & regs & inv & rest).
   exists a1,a5,a11,a12,a13,a14,a15,a16,a17,mx. split;[exact regs|]. split;[apply MemInvAc_iff;now exists LA,LBL,er|exact rest].
Qed.
End Operand.
