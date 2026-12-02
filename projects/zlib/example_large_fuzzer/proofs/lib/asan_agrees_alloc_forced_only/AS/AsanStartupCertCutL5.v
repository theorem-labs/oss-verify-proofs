(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from AS/AsanStartupCert.v. *)
(* AsanStartupCertCutL5 -- certificate: leaf 5 of 6 of the cut tree.
   Path NCase false; NLin 14; NViaJs; NLin 1; NCase false.
   Generated from AsanStartupCert.v; do not edit by hand. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanPlanImages AsanInit AsanStartup StartupPlanAsan StartupHSAsan AsanRenumLarge StartupPlanAsan727 StartupHSAsanLarge727.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanCheckSplit AsanStartupCertP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanStartupCertCut0.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma startup_leaf5_r0 :
  leaf_ok ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_asan727 0) KC0 BFUEL
    [NCase false; NLin 14; NViaJs; NLin 1; NCase false] (SHole 0) 2521 None startup_mid_r0 (lskip 479 (startup_plan727 0)) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.

Lemma startup_leaf5_r1 :
  leaf_ok ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_asan727 1) KC0 BFUEL
    [NCase false; NLin 14; NViaJs; NLin 1; NCase false] (SHole 0) 2521 None startup_mid_r1 (lskip 479 (startup_plan727 1)) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
