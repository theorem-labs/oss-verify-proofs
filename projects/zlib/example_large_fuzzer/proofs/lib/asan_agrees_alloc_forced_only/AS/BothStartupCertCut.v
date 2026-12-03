(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from AS/BothStartupCert.v. *)
(* BothStartupCertCut -- startup_cert's statement, from the prefix and the 6 leaves.
   By AsanCheckSplit.lstate_check and tree_cert.
   Generated from BothStartupCert.v; do not edit by hand. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesB AsanPlanImagesB AsanInit AsanStartup StartupPlanBoth StartupHSBoth AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanCheckSplit BothStartupCertP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import BothStartupCertCut0.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import BothStartupCertCutS
  BothStartupCertCutL1 BothStartupCertCutL2 BothStartupCertCutL3 BothStartupCertCutL4 BothStartupCertCutL5 BothStartupCertCutL6.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition startup_tree : ctree := (TCase (TLin 12 (TVia (SHole 0) (TLin 1 (TCase TLeaf TLeaf)) TLeaf)) (TLin 14 (TVia (SHole 0) (TLin 1 (TCase TLeaf TLeaf)) TLeaf))).

Lemma startup_cut_r0 : check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_both727 0) KC0 BFUEL FUEL None (asan_b_init 0) (startup_plan727 0) = COk startup_shape.
Proof.
  change FUEL with (479 + 2521)%nat.
  rewrite (lstate_check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_both727 0) KC0 BFUEL 479 2521 None (asan_b_init 0) (startup_plan727 0) startup_mid_r0 startup_spine_r0).
  unfold startup_shape.
  apply (tree_cert ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_both727 0) KC0 BFUEL startup_tree (SHole 0) 2521 None startup_mid_r0 (lskip 479 (startup_plan727 0)));
    [reflexivity|].
  unfold leaves_ok, startup_tree. cbn [leaves map app fst snd].
  apply Forall_cons; [exact startup_leaf1_r0|].
  apply Forall_cons; [exact startup_leaf2_r0|].
  apply Forall_cons; [exact startup_leaf3_r0|].
  apply Forall_cons; [exact startup_leaf4_r0|].
  apply Forall_cons; [exact startup_leaf5_r0|].
  apply Forall_cons; [exact startup_leaf6_r0|].
  apply Forall_nil.
Qed.

Lemma startup_cut_r1 : check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_both727 1) KC0 BFUEL FUEL None (asan_b_init 1) (startup_plan727 1) = COk startup_shape.
Proof.
  change FUEL with (479 + 2521)%nat.
  rewrite (lstate_check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_both727 1) KC0 BFUEL 479 2521 None (asan_b_init 1) (startup_plan727 1) startup_mid_r1 startup_spine_r1).
  unfold startup_shape.
  apply (tree_cert ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_both727 1) KC0 BFUEL startup_tree (SHole 0) 2521 None startup_mid_r1 (lskip 479 (startup_plan727 1)));
    [reflexivity|].
  unfold leaves_ok, startup_tree. cbn [leaves map app fst snd].
  apply Forall_cons; [exact startup_leaf1_r1|].
  apply Forall_cons; [exact startup_leaf2_r1|].
  apply Forall_cons; [exact startup_leaf3_r1|].
  apply Forall_cons; [exact startup_leaf4_r1|].
  apply Forall_cons; [exact startup_leaf5_r1|].
  apply Forall_cons; [exact startup_leaf6_r1|].
  apply Forall_nil.
Qed.
