(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_hsiteS RuntimeInsertionA DriverRuntimeKitA DriverCloseSiteA
 DriverCloseDepthA SpillFrameAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferOutcomeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Section Frame.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:dstate AsanCtrl.aptr zt zobj) (s:PStateA) (m m':mem) (c:vmc).
Variable rep:mem->dstate AsanCtrl.aptr zt zobj->list Z->list (AsanCtrl.aptr*Z*Z)->list (AsanCtrl.aptr*Z*Z)->Prop.
#[local] Abbreviation G := (arm_ctxA F FB).
Definition above := forall B cs, ac_s1 F<=B -> B+Z.of_nat (cells_size cs)<=2^47 -> rw_cells psegsAUS m B cs -> rw_cells psegsAUS m' B cs.
Lemma keep lo mid sv : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 MemInvAc rep hp AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
 above -> presFA AI G (winVA G) m m' ->
 dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSAU F FB) m m'.
Proof.
 intros ctx top fake len closed cells fk saved pres.
 apply MemInvAc_iff in closed as (la & lbl & er & inv).
 pose proof ctx as (_ & _ & _ & high & ceil & _). unfold SAU_DS_FRAME in top.
 split.
 - apply (saved (ac_s1 F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferOutcomeAU.frame FB lo mid sv));[lia|rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferOutcomeAU.frame_size by exact len;lia|exact cells].
 - split.
   + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dfkA_presSA AI F FB);[eapply (proj2 (arm_fb_apartSA _ _ _ F FB R d s m c la lbl er ctx inv))| |exact fk|exact pres].
     exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake))).
   + eapply presFA_weakenSA;[|exact pres];intros x H;now right.
Qed.
End Frame.
