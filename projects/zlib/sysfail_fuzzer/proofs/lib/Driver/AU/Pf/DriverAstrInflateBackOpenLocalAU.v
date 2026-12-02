(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA StdioFilesA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmFrameKitSA ASpPresSAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU DriverAstrInflateBackPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require OpenFrameAU.
Import ListNotations.
Local Open Scope Z_scope.
Module LF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module AP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.
Module MI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Section Open.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z).
Hypotheses (ctx:actx_okA F) (block:Block.ablk fb (fb+1024)).
#[local] Abbreviation G := (arm_ctxA F fb).
#[local] Abbreviation W := [(fb+544,fb+736)].
Section Library.
Variable rep:mem->DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj->list Z->list (AsanCtrl.aptr*Z*Z)%type->list (AsanCtrl.aptr*Z*Z)%type->Prop.
Hypotheses (frame_law:DriverAstrInflateBackPendingAU.frame_law rep) (vm_law:DriverAstrInflateBackPendingAU.vm_law rep).
Lemma store_with R d s m mx c la lbl err :
 MI.MemInvAo rep HP AI G R d s m c la lbl err -> munch W m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 MI.MemInvAo rep HP AI G R d s mx c la lbl err.
Proof.
 intros inv mu wm mi. pose proof inv as (vat & rel & wf & _ & scratch & heap & _ & _ & stdout & _ & _ & _ & _ & _ & _ & _ & _ & stack & _ & _ & shstack & _ & _ & _ & _ & _ & _ & sys & buffers & gzip).
 pose proof (AF.arm_site_ofSA F fb ctx block) as (site & in_fake).
 pose proof (AF.arm_fb_apartSA rep HP AI F fb R d s m c la lbl err ctx inv) as (different & v_apart).
 assert (closed : MemInvAc rep HP AI G R d s m c) by (exists la,lbl,err;exact inv).
 pose proof (FrameAlignment.AU.arm_frame_aligned rep HP F fb R d s m c closed) as aligned.
 pose proof (Block.ablk_lin _ _ block) as (above & flo & fh & fhi).
 pose proof ctx as (_ & floor & depth & _). unfold ARM_STACK_A in depth. unfold Block.AIMG_HI in above.
 assert (area:LF.slot_winA fb (fb+544) (fb+736)) by (left;unfold SAU_DS_LOC,SAU_DS_FKN;lia).
 assert (warm:MI.warmLA G fb W []).
 { apply MI.warmLA_cons_loc;[unfold SAU_DS_LOC;lia|unfold SAU_DS_FKN;lia|apply MI.warmLA_nil]. }
 assert (st':stk psegsAUS mx (ac_lo F) (ac_sp F)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA;[exact stack|lia|exact wm]).
 assert (so':stdout_file mx (psa_so s)) by (eapply AP.stdout_file_munchA;[exact stdout|exact mu|cbn [disjoint_from];intuition lia|cbn [disjoint_from];intuition lia]).
 assert (sv':stk_shz0 psegsAUS mx (ac_sp F) ARM_STACK_A).
 { unfold stk_shz0 in *. eapply AP.shz0_munchA;[exact shstack|exact mu|].
   pose proof (LF.slot_stksh_apartA F fb _ _ ctx block area) as apart. cbn [disjoint_from];intuition lia. }
 assert (sc':scratch_okA mx d la).
 { eapply (scratch_okA_munchD W m mx d d la);[exact scratch|reflexivity|exact mu|cbn [disjoint_from];intuition lia ..|].
   intros b member. assert (has:In b (ac_lb G++la++lbl)) by (apply in_or_app;right;apply in_or_app;left;exact member).
   pose proof (LF.slot_blk_apartA AI F fb R (psa_m s) la lbl m b _ _ heap has block area) as apart. cbn [disjoint_from];intuition lia. }
 assert (v':VAT psegsAUS mx (V_A F) c).
 { eapply rw_cells_transport;[exact vat|exact mu|exact wm|]. rewrite vcells_size.
   pose proof (LF.slot_V_apartA F fb _ _ ctx block area v_apart) as apart. cbn [disjoint_from];intuition lia. }
 assert (outside_image:forall x,0<=x<Block.AIMG_HI->outside W x) by (intros x bound;unfold Block.AIMG_HI in bound;cbn [outside];intuition lia).
 destruct (AF.statics_keepSA m mx W _ mu wm outside_image sys buffers) as [sys' buffers'].
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.OpenFrameAU.minvo_close_armGA rep HP AI frame_law vm_law
   ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
   true G fb R d d s s m mx W [] c c la lbl err);
 [exact inv|exact site| |exact mu|exact wm|exact warm|intros iv []|exact mi|exact st'|exact so'|reflexivity|exact sv'|exact sc'|
  exact v'|exact rel|exact wf|reflexivity ..|exact sys'|exact buffers'|exact gzip].
 intros _. split;[left;reflexivity|]. split;[Z.div_mod_to_equations;lia|exact different].
Qed.
End Library.
Lemma store R d s m mx c la lbl err :
 MI.MemInvAo LR HP AI G R d s m c la lbl err -> munch W m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 MI.MemInvAo LR HP AI G R d s mx c la lbl err.
Proof. exact (store_with LR (DriverAstrRepAU.frame) (DriverAstrRepAU.vm)
 R d s m mx c la lbl err). Qed.
End Open.
