(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_wantinfWA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA SASpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA ASpPresSA A_zsiteSA ArmSpillKitSA A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Frame.
Context {rc : runConstT}.
Variables (F : actxA) (FB : Z) (R : ExecF.footprint) (d : DS) (s s' : PStateA) (m m' : mem) (c : vmc).
Variables (LA LBL : list (AsanCtrl.aptr * Z * Z)) (er : word).
Variables (ra s0 s1 s2 s3 s4 s5 nw : word) (lo mid : list BvBase.byte) (sv : list word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation save m_ := (A_wantinfWA.wi_frameA ra s0 s1 s2 s3 s4 s5 sp m_ nw).
Variable rep : mem -> DS -> list Z -> list (AsanCtrl.aptr*Z*Z) -> list (AsanCtrl.aptr*Z*Z) -> Prop.
Definition above := forall B cs, sp + -64 <= B -> B+Z.of_nat (cells_size cs)<=2^47 ->
  rw_cells psegsAS m B cs -> rw_cells psegsAS m' B cs.
Lemma keep : actx_okA F -> ac_sp F = sp + SA_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  MemInvAo rep HP AI G R d s m c LA LBL er -> above -> presFA AI G (winVA G) m m' ->
  save m -> dframeA F FB lo mid sv m -> dfkA FB m ->
  save m' /\ dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSA F FB) m m'.
Proof.
  intros ctx top fake len inv kept pres saved df fk.
  assert (cells : forall B cs, rw_cells psegsAS m B cs -> sp + -64<=B -> B+Z.of_nat (cells_size cs)<=2^47 -> rw_cells psegsAS m' B cs)
    by (intros;now apply kept).
  pose proof ctx as (_ & _ & _ & high & ceiling & _). unfold SA_DS_FRAME in top.
  split; [eapply cells;[exact saved|lia|unfold A_wantinfWA.wi_frameA;cbn [cells_size csize Nat.add];lia]|].
  split.
  - eapply cells;[exact df|lia|]. assert (size : forall xs : list word, length xs = 13%nat ->
      cells_size (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 xs) = 224%nat).
    { intros xs l. do 13 (destruct xs as [|? xs];[discriminate l|]);destruct xs;[reflexivity|discriminate l]. }
    rewrite size by exact len. lia.
  - split.
    + eapply (ArmSpillKitSA.dfkA_presSA AI F FB); [eapply (proj2 (arm_fb_apartSA rep HP AI F FB R d s m c LA LBL er ctx inv))| |exact fk|exact pres].
      exact (proj1 (proj2 (ABase.ablk_lin _ _ fake))).
    + eapply ASpPresSA.presFA_weaken; [exact pres|]. intros x H;right;exact H.
Qed.
Lemma of_munch W : munch W m m' -> wmono psegsAS m m' -> (forall B cs, sp + -64<=B -> B+Z.of_nat (cells_size cs)<=2^47 -> disjoint_from W B (Z.of_nat (cells_size cs))) -> above.
Proof. intros mu mono separate B cs lower upper src. eapply rw_cells_transport;[exact src|exact mu|exact mono|now apply separate]. Qed.
Lemma of_bytes : (forall a, sp + -64<=a<2^64 -> m' (Mem.wa a)=m (Mem.wa a)) -> above.
Proof. intros same B cs lower upper src. eapply A_hinsPfA.rw_cells_agreeA;[exact src|]. intros;apply same;lia. Qed.
End Frame.
