(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_sitesA SpillFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferKeepWalkAU.
Section Frame.
Context {rc : runConstT}.
Variables (F : actxA) (FB : Z) (R : ExecF.footprint) (d : DS) (s s' : PStateA) (m m' : mem) (c : vmc).
Variables (LA LBL : list (AsanCtrl.aptr * Z * Z)) (er : word).
Variable file:bool.
Variables (ra s0 s1 s2 s3 s4 : word) (lo mid : list BvBase.byte) (sv : list word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation save m_ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.save file m_ sp ra s0 s1 s2 s3 s4).
Lemma from_above rep : actx_okA F -> ac_sp F = sp + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  MemInvAo rep HP AI G R d s m c LA LBL er -> (forall B cs, rw_cells psegsAUS m B cs -> sp-48<=B -> B+Z.of_nat (cells_size cs)<=2^47 -> rw_cells psegsAUS m' B cs) -> presFA AI G (winVA G) m m' ->
  save m -> dframeA F FB lo mid sv m ->
  save m' /\ dframeA F FB lo mid sv m' /\ presFA AI G (winVA G) m m'.
Proof.
  intros ctx top fake len inv above pres (j & shape & saved) df.
  pose proof ctx as (_ & _ & _ & high & ceiling & _). unfold SAU_DS_FRAME in top.
  split; [exists j;split;[exact shape|]|].
  - eapply above;[exact saved|lia|]. destruct file;[destruct shape as (bs & ->)|subst j];cbn [cells_size csize Nat.add];lia.
  - split.
    + eapply above;[exact df|lia|]. assert (size : forall xs : list word, length xs = 13%nat ->
      cells_size (CB 96 lo :: C8 (wz FB) :: CB 16 mid :: map C8 xs) = 224%nat).
    { intros xs l. do 13 (destruct xs as [|? xs];[discriminate l|]);destruct xs;[reflexivity|discriminate l]. }
    rewrite size by exact len. lia.
    + exact pres.
Qed.
Lemma keep : actx_okA F -> ac_sp F = sp + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  MemInvAo LR HP AI G R d s m c LA LBL er -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zsite_commonA AI G s s' d LA LBL (sp + -48) m m' er ->
  save m -> dframeA F FB lo mid sv m ->
  save m' /\ dframeA F FB lo mid sv m' /\ presFA AI G (winVA G) m m'.
Proof. intros ctx top fake len inv (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & above & pres & _);apply (from_above LR ctx top fake len inv above pres). Qed.
End Frame.
