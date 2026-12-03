(* SPDX-License-Identifier: MIT *)
(*         (               )             the ASan start-up certificates of the lps          launch block
   (AsanStartupCertNA / NC / N2f / N2t, over the hole-state chains AsanHSChains, both CONFIG_RSEQ values r) in the
   form AsanBoot.seg_sound consumes: check over ASEGS, source_alloc_limit, XNS ASEGS ASAN nx source_alloc_limit,
   AsanStartup.XE0 / XB0 and the fuels 0 /        / 3000; plus itab_sound ASEGS of the five decode tables and the
   bounds NX0 <= nx of the five stages.
   The bridge is definitional: AHS.chk (AsanHoleStates) is check over AHS.SEGS, AHS.LIM, AHS.XNSc nx, AHS.XE and
   AHS.XB, and these are ASEGS, source_alloc_limit, XNS ASEGS ASAN nx source_alloc_limit, XE0 and XB0 by unfolding
   (AHS.XNSc is a copy of AsanNodesWJoin.XNS). No vm_compute here: each certificate is the cert file's lemma, moved
   by rewriting with cb_chk. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_asan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan AsanPlanSound AsanPlanImages AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import StartupPlanAsan StartupPlan2Asan AsanHoleStates AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import AsanStartupCertNA AsanStartupCertNC AsanStartupCertN2f AsanStartupCertN2t.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require AsanInit AsanStartup.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(* the bridge equalities: each holds by unfolding *)
Lemma cb_SEGS : AHS.SEGS = ASEGS.
Proof. reflexivity. Qed.
Lemma cb_LIM : AHS.LIM = source_alloc_limit.
Proof. reflexivity. Qed.
Lemma cb_LIM_init : AHS.LIM = AsanInit.LIMIT.
Proof. reflexivity. Qed.
Lemma cb_XE : AHS.XE = AsanStartup.XE0.
Proof. reflexivity. Qed.
Lemma cb_XB : AHS.XB = AsanStartup.XB0.
Proof. reflexivity. Qed.
Lemma cb_XNS : forall nx, AHS.XNSc nx = XNS ASEGS ASAN nx source_alloc_limit.
Proof. intros nx. reflexivity. Qed.

Lemma cb_chk : forall IT nx HS start p,
  AHS.chk IT nx HS start p
  = check ASEGS IT ASAN nx source_alloc_limit (XNS ASEGS ASAN nx source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
      HS 0 400048 3000 None start p.
Proof.
  intros IT nx HS start p. unfold AHS.chk.
  rewrite (cb_XNS nx), cb_SEGS, cb_LIM, cb_XE, cb_XB. reflexivity.
Qed.

(* the five stage certificates, for both CONFIG_RSEQ values *)
Lemma cb_certA : forall r : bool,
  check ASEGS AHS.IT0n ASAN NX0 source_alloc_limit (XNS ASEGS ASAN NX0 source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSA r) 0 400048 3000 None (asan_init r) startup_plan = COk shapeA.
Proof. intros r. rewrite <- cb_chk. exact (certA r). Qed.

Lemma cb_certB : forall r : bool,
  check ASEGS AHS.ITBn ASAN 207 source_alloc_limit (XNS ASEGS ASAN 207 source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSB r) 0 400048 3000 None (AHC.stB r) startup_plan_segA = COk shapeB.
Proof. intros r. rewrite <- cb_chk. exact (certB r). Qed.

Lemma cb_certC : forall r : bool,
  check ASEGS AHS.ITCn ASAN 344 source_alloc_limit (XNS ASEGS ASAN 344 source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSC r) 0 400048 3000 None (AHC.stC r) startup_plan_segB = COk shapeC.
Proof. intros r. rewrite <- cb_chk. exact (certC r). Qed.

Lemma cb_certD : forall r : bool,
  check ASEGS AHS.ITDn ASAN 394 source_alloc_limit (XNS ASEGS ASAN 394 source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HSD r) 0 400048 3000 None (AHC.stD r) startup_plan_segC = COk shapeD.
Proof. intros r. rewrite <- cb_chk. exact (certD r). Qed.

(* stage 2: cert2_f proves COk shape2 and cert2_t proves COk shape2t, the same shape text *)
Lemma cb_shape2t : shape2t = shape2.
Proof. reflexivity. Qed.

Lemma cb_cert2 : forall r : bool,
  check ASEGS AHS.IT2n ASAN 453 source_alloc_limit (XNS ASEGS ASAN 453 source_alloc_limit) AsanStartup.XE0 AsanStartup.XB0
    (AHC.HS2 r) 0 400048 3000 None (AHC.st2 r) startup2_plan = COk shape2.
Proof.
  intros [|]; rewrite <- cb_chk.
  - rewrite <- cb_shape2t. exact cert2_t.
  - exact cert2_f.
Qed.

(* the five decode tables are sound over ASEGS *)
Lemma cb_IT0n_ok : itab_sound ASEGS AHS.IT0n.
Proof. unfold AHS.IT0n. rewrite cb_SEGS. apply APS.mk_itab_ranges_sound. Qed.
Lemma cb_ITBn_ok : itab_sound ASEGS AHS.ITBn.
Proof. unfold AHS.ITBn. rewrite cb_SEGS. apply APS.mk_itab_ranges_sound. Qed.
Lemma cb_ITCn_ok : itab_sound ASEGS AHS.ITCn.
Proof. unfold AHS.ITCn. rewrite cb_SEGS. apply APS.mk_itab_ranges_sound. Qed.
Lemma cb_ITDn_ok : itab_sound ASEGS AHS.ITDn.
Proof. unfold AHS.ITDn. rewrite cb_SEGS. apply APS.mk_itab_ranges_sound. Qed.
Lemma cb_IT2n_ok : itab_sound ASEGS AHS.IT2n.
Proof. unfold AHS.IT2n. rewrite cb_SEGS. apply APS.mk_itab_ranges_sound. Qed.

(* the stage counters are at least NX0 (seg_sound's Hnx) *)
Lemma cb_nxA : (NX0 <= NX0)%nat.
Proof. apply le_n. Qed.
Lemma cb_nxB : (NX0 <= 207)%nat.
Proof. apply Nat.leb_le. reflexivity. Qed.
Lemma cb_nxC : (NX0 <= 344)%nat.
Proof. apply Nat.leb_le. reflexivity. Qed.
Lemma cb_nxD : (NX0 <= 394)%nat.
Proof. apply Nat.leb_le. reflexivity. Qed.
Lemma cb_nx2 : (NX0 <= 453)%nat.
Proof. apply Nat.leb_le. reflexivity. Qed.
