(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_hsiteS RuntimeInsertionA DriverRuntimeKitA DriverCloseSiteA
 DriverCloseDepthA ArmSpillKitSA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferOutcomeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Section Frame.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:dstate AsanCtrl.aptr zt zobj) (s:PStateA) (m m':mem) (c:vmc).
Variable rep:mem->dstate AsanCtrl.aptr zt zobj->list Z->list (AsanCtrl.aptr*Z*Z)->list (AsanCtrl.aptr*Z*Z)->Prop.
#[local] Abbreviation G := (arm_ctxA F FB).
Definition above := forall B cs, ac_s1 F<=B -> B+Z.of_nat (cells_size cs)<=2^47 -> rw_cells psegsAS m B cs -> rw_cells psegsAS m' B cs.
Lemma keep lo mid sv : actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 MemInvAc rep hp AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
 above -> presFA AI G (winVA G) m m' ->
 dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSA F FB) m m'.
Proof.
 intros ctx top fake len closed cells fk saved pres.
 apply MemInvAc_iff in closed as (la & lbl & er & inv).
 pose proof ctx as (_ & _ & _ & high & ceil & _). unfold SA_DS_FRAME in top.
 split.
 - apply (saved (ac_s1 F) (BufferOutcomeA.frame FB lo mid sv));[lia|rewrite BufferOutcomeA.frame_size by exact len;lia|exact cells].
 - split.
   + eapply (ArmSpillKitSA.dfkA_presSA AI F FB);[eapply (proj2 (arm_fb_apartSA _ _ _ F FB R d s m c la lbl er ctx inv))| |exact fk|exact pres].
     exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ fake))).
   + eapply presFA_weakenSA;[|exact pres];intros x H;now right.
Qed.
End Frame.
