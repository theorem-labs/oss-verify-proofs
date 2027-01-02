(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from AS/BothStartupCert.v. *)
(* BothStartupCertCutL2 -- certificate: leaf 2 of 6 of the cut tree.
   Path NCase true; NLin 12; NViaJs; NLin 1; NCase false.
   Generated from BothStartupCert.v; do not edit by hand. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesB AsanPlanImagesB AsanInit AsanStartup StartupPlanBoth StartupHSBoth AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanCheckSplit BothStartupCertP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import BothStartupCertCut0.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma startup_leaf2_r0 :
  leaf_ok ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_both727 0) KC0 BFUEL
    [NCase true; NLin 12; NViaJs; NLin 1; NCase false] (SHole 0) 2521 None startup_mid_r0 (lskip 479 (startup_plan727 0)) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.

Lemma startup_leaf2_r1 :
  leaf_ok ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_both727 1) KC0 BFUEL
    [NCase true; NLin 12; NViaJs; NLin 1; NCase false] (SHole 0) 2521 None startup_mid_r1 (lskip 479 (startup_plan727 1)) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
