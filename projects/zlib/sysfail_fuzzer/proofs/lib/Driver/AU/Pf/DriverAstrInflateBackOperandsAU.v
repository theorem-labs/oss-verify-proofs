(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFlagAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA ProgramInputA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU DriverAstrInflateBackFrameAU DriverAstrInflateBackKeepAU DriverAstrFlagAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
Import ListNotations.
Local Open Scope Z_scope.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module Back := DriverAstrInflateBackFrameAU.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Operand.
Context {rc : runConstT}.
Variables (F : actxA) (FB : Z) (sv : list word) (cl : list cell).
Hypotheses (ctx : actx_okA F) (top : ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024))
 (len : length sv=13%nat) (size : Z.of_nat (cells_size cl)=192).

Lemma finish R d d' s m mx c c' tag depth :
 Back.frame F FB R d s m c sv cl tag -> 0<=depth<=32768 ->
 VAT psegsAUS mx (V_A F) c' -> vm_rel HP (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
 mv_arena c'=mv_arena c -> mv_h c'=mv_h c ->
 d_arena d'=d_arena d -> d_h d'=d_h d -> d_t d'=d_t d -> d_blocks d'=d_blocks d ->
 d_prog d'=d_prog d -> d_cfg d'=d_cfg d -> d_sched32 d'=d_sched32 d -> d_alloc_n d'=d_alloc_n d ->
 d_steps d'=d_steps d -> munch (C.operand_writes F depth) m mx -> wmono psegsAUS m mx ->
 mem_inv psegsAUS mx ->
 Back.frame F FB R d' s mx c' sv cl tag /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m mx.
Proof.
 intros slot dep vat rel wf ca ch da dh dt db dp dc ds dn steps mu wm mi.
 pose proof slot as (fp & inv & (lo & mid & df) & _).
 apply MemInvAc_iff in inv as (LA & LBL & er & opened).
 destruct (C.operand_state LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
   ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
   F FB R d d' s m mx c c' sv lo mid depth LA LBL er ctx top block len opened df dep vat rel wf
   ca ch da dh dt db dp dc ds dn steps mu wm mi) as (opened' & df' & data & shadow & pres).
 split; [|exact pres]. eapply DriverAstrInflateBackKeepAU.preserve; [exact size|exact slot|exact fp| |now exists lo,mid|exact mu|exact wm|exact data|exact shadow].
 apply MemInvAc_iff; now exists LA,LBL,er.
Qed.

Lemma finish_byte R d s m mx c tag :
 Back.frame F FB R d s m c sv cl tag -> d_pc d<=u8_pc c<=d_fe d ->
 VAT psegsAUS mx (V_A F) (set_pc c (u8_pc c)) ->
 munch (C.writes F 16) m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 Back.frame F FB R (sd_pc d (u8_pc c)) s mx (set_pc c (u8_pc c)) sv cl tag /\
 presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m mx.
Proof.
 intros slot pc vat mu wm mi. pose proof slot as (_ & inv & _).
 apply MemInvAc_iff in inv as (LA & LBL & er & _ & rel & wf & _).
 eapply (finish _ _ _ _ _ _ _ _ _ 16);[exact slot|lia|exact vat| | |reflexivity ..| |exact wm|exact mi].
 - vm_rel_fromA rel.
 - destruct wf; constructor; dvcbnA; try assumption;lia.
 - eapply munch_weaken;[|exact mu]. intros a outside_. cbn [C.operand_writes C.writes outside] in *.
   unfold SAU_V_SIZE in outside_. intuition lia.
Qed.
Lemma flag R d s m c tag FR fc ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :
 Back.frame F FB R d s m c sv cl tag -> 0<zlength (d_prog d) ->
 let result := FlagModel.flagD d in let cell := flag_vmc c (to_bytes (d_prog d)) in
 evtF psegsAUS R (fun ms => exists x1' x5' x11' x12' x13' x14' x15' x16' x17' mx,
  ms = MS (mkR x1' (wz (ac_s1 F)) x3 x4 x5' x6 x7 x8 x9 (wz (Z.b2z (fst result)))
    x11' x12' x13' x14' x15' x16' x17' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
    FR (ret_pc ra) fc None mx (seg_rom psegsAUS) /\
  Back.frame F FB R (snd result) s mx cell sv cl tag /\
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m mx)
 (MS (mkR ra (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
     FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_flag) fc None m (seg_rom psegsAUS)).
Proof.
 intros slot live. cbv zeta. pose proof slot as (fp & inv & (lo & mid & df) & _).
 apply MemInvAc_iff in inv as (LA & LBL & er & opened).
 pose proof opened as (_ & rel & wf & _).
 destruct (FlagModel.flag_sim HP _ _ d c rel wf) as (_ & rel' & wf' & dp & dc & fe & dh & dt & da & db & ds & dn & _).
 eapply evtF_mono.
 - eapply (DriverAstrFlagAU.open_scoped LA LBL er);eassumption.
 - intros ms (r1 & r5 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & mx & regs & after & _ & _ & _ & mu & wm).
   pose proof after as (vat & _).
   assert (mi : mem_inv psegsAUS mx).
   { clear -after. unfold MemInvAo in after. repeat match type of after with _ /\ _ => destruct after as [? after] end; assumption. }
   exists r1,r5,r11,r12,r13,r14,r15,r16,r17,mx. split;[exact regs|].
   eapply (finish _ _ _ _ _ _ _ _ _ 64);
     [exact slot|lia|exact vat|exact rel'|exact wf'|reflexivity|reflexivity|exact da|exact dh|exact dt|exact db|exact dp|exact dc|exact ds|exact dn|apply FlagModel.steps| |exact wm|exact mi].
   eapply munch_weaken;[|exact mu]. intros a outside_. cbn [C.operand_writes DriverAstrFlagAU.changes outside] in *.
   unfold SAU_V_SIZE in outside_. intuition lia.
Qed.
End Operand.
