(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA SASpFrame StackA StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA ArmReadLemA A_minvA ASpKitSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA A_zsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA ArmStmtSAx kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA A_hinsPfA ASpKitTDSA DropClearRelA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverDispatchA ArmSpillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DropStackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Section Restore.
Context {rc:runConstT}.
Lemma keep F FB R d s m0 m m' c LA LBL er sv lo mid sp ra s0 s1 s2 :
 actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 MemInvAo LR HP AI (arm_ctxA F FB) R d s m0 c LA LBL er ->
 dframeA F FB lo mid sv m -> dfkA FB m -> DropStackA.saved (ac_s1 F) ra s0 s1 s2 m ->
 presFA AI (arm_ctxA F FB) (fun _=>False) m m' ->
 sp<=ac_s1 F-16 -> (forall a,sp<=a<2^47 -> m' (Mem.wa a)=m (Mem.wa a)) ->
 dframeA F FB lo mid sv m' /\ dfkA FB m' /\ DropStackA.saved (ac_s1 F) ra s0 s1 s2 m' /\
 presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
Proof.
 intros ok top fake len inv df fk saved pres cut same.
 pose proof ok as (_ & _ & _ & hi & limit & _). unfold SA_DS_FRAME in top.
 assert (cells:forall B cs, sp<=B -> B+Z.of_nat (cells_size cs)<=2^47 -> rw_cells psegsAS m B cs -> rw_cells psegsAS m' B cs).
 { intros B cs lower upper prev. eapply A_hinsPfA.rw_cells_agreeA;[exact prev|]. intros;apply same;lia. }
 assert (size:forall xs:list word,length xs=13%nat -> cells_size (CB 88 lo :: C8 (Z_to_bv 64 FB) :: C8 (Z_to_bv 64 FB) :: CB 16 mid ::map C8 xs)=224%nat).
 { intros xs l. do 13 (destruct xs as [|? xs];[discriminate l|]);destruct xs;[reflexivity|discriminate l]. }
 split;[eapply cells;[lia|rewrite size by exact len;lia|exact df]|].
 split;[eapply (ArmSpillKitSA.dfkA_presSA AI F FB);[eapply (proj2 (arm_fb_apartSA LR HP AI F FB R d s m0 c LA LBL er ok inv))|
     exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ fake)))|exact fk|eapply ASpPresSA.presFA_weaken;[exact pres|intros a []]]|].
 split;[unfold DropStackA.saved in *;destruct saved as (junk & saved);exists junk;eapply cells;[lia|cbn [cells_size csize Nat.add];lia|exact saved]|].
 eapply ASpPresSA.presFA_weaken;[exact pres|intros a []].
Qed.

Lemma locale F W i pv R d s m m' c LA LBL : DriverRuntimeKitA.kit m -> presFA AI F W m m' ->
 ArmStmtSAx.MemInvKcA LR HP AI F R i pv d s m' c LA LBL -> kill_stmtSA.LOCALE_OK_SA m'.
Proof.
 intros kit pres inv.
 assert (kit':DriverRuntimeKitA.kit m').
 { eapply DriverDispatchA.exit_kit_keep;[exact kit|exact pres|]. clear - inv.
   destruct inv as (er & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & glob & _);exact glob. }
 exact (proj2 (proj2 (proj1 (DriverRuntimeKitA.original _ kit')))).
Qed.
End Restore.
