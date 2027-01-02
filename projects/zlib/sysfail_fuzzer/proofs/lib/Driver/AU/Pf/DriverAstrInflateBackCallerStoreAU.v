(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackKeepAU DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackOpenLocalAU DriverAstrInflateBackPendingAU DriverAstrInflateBackStoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Mem Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA ArmFrameKitSA ArmLocalKitSA ASpPresSAU LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A16_sites CoreCallsAU DriverAstrInflateBackFrameAU
  DriverAstrInflateBackNativeFrameAU DriverAstrInflateBackKeepAU DriverAstrInflateBackStoreAU DriverAstrInflateBackOpenLocalAU DriverAstrInflateBackPendingAU.
Import ListNotations.
Local Open Scope Z_scope.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module B := DriverAstrInflateBackFrameAU.
Module N := DriverAstrInflateBackNativeFrameAU.
Module Store := DriverAstrInflateBackStoreAU.
Module P := DriverAstrInflateBackPendingAU.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Section CallerStore.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024))
 (len:length sv=13%nat).
Variable rep:mem->DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj->list Z->list (AsanCtrl.aptr*Z*Z)%type->list (AsanCtrl.aptr*Z*Z)%type->Prop.
Hypotheses (frame_law:P.frame_law rep) (vm_law:P.vm_law rep).
#[local] Abbreviation G := (arm_ctxA F fb).
#[local] Abbreviation sp := (ac_s1 F).
Lemma mutate R d s m mx c la lbl er cl cl' tag :
 cells_size cl=192%nat -> cells_size cl'=192%nat -> N.frame F fb sv rep R d s m c cl tag ->
 M.MemInvAo rep HP AI G R d s m c la lbl er ->
 munch [(sp-2224,sp);(fb+544,fb+736)] m mx -> wmono psegsAUS m mx ->
 mem_inv psegsAUS mx -> rw_cells psegsAUS mx (fb+544) cl' ->
 N.frame F fb sv rep R d s mx c cl' tag /\ M.MemInvAo rep HP AI G R d s mx c la lbl er /\
 presFA AI G (winArmSAU F fb) m mx.
Proof.
 intros sz sz' slot inv mu mono mi updated.
 pose proof slot as (fp & closed & _). pose proof (FrameAlignment.AU.arm_frame_aligned rep HP F fb R d s m c closed) as align.
 assert (mi0:mem_inv psegsAUS m).
 { clear -inv. unfold M.MemInvAo in inv. repeat match type of inv with _ /\ _ => destruct inv as [? inv] end;assumption. }
 set (mid:=Store.local_memory fb m mx).
 destruct (Store.split_writes F fb m mx cl' sz' mi0 mu mono mi updated) as (loc & stack & wm1 & wm2 & mi1 & cells1).
 pose proof (DriverAstrInflateBackOpenLocalAU.store_with F fb ctx block rep frame_law vm_law R d s m mid c la lbl er inv loc wm1 mi1) as exact1.
 assert (only_local:munch [(fb+544,fb+544+Z.of_nat (cells_size cl))] m mid) by (rewrite sz;replace (fb+544+Z.of_nat 192) with (fb+736) by lia;exact loc).
 destruct (K.arm_slot_locA rep HP AI frame_law vm_law ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
  ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
  F fb R d s m mid c sv 544 68 cl cl' (B.shadow tag) ctx top block align len
  ltac:(rewrite sz;exact B.slot_size) slot only_local wm1 mi1 cells1 ltac:(congruence)) as [slot1 pres1].
 pose proof exact1 as (cell & rel & wf & _). pose proof slot1 as (_ & _ & (lo & gap & real) & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A16_sites.v_below16 F (actx_okA_site F ctx)) as vm_top.
 pose proof ctx as (_ & _ & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
 assert (cell':VAT psegsAUS mx (V_A F) c).
 { eapply rw_cells_transport;[exact cell|exact stack|exact wm2|].
   cbn [disjoint_from]. rewrite vcells_size. unfold VSIZE,SAU_V_SIZE in *;intuition lia. }
 assert (writes:munch (Cursor.operand_writes F 2224) mid mx).
 { eapply munch_weaken;[|exact stack];intros a away;cbn [Cursor.operand_writes outside] in *;tauto. }
 destruct (Cursor.operand_state rep HP AI frame_law vm_law ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
  ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
  F fb R d d s mid mx c c sv lo gap 2224 la lbl er ctx top block len exact1 real ltac:(lia) cell' rel wf
  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl writes wm2 mi)
 as (exact2 & real2 & data & shadow & pres2).
 split.
 - eapply DriverAstrInflateBackKeepAU.preserve;[rewrite sz';reflexivity|exact slot1|exact fp|now exists la,lbl,er|
     now exists lo,gap|exact writes|exact wm2|exact data|exact shadow].
 - split;[exact exact2|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact pres1|].
   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres2]. intros a included;now right.
Qed.
End CallerStore.
