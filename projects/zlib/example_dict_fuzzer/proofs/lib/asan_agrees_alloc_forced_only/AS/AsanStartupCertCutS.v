(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from AS/AsanStartupCert.v. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupCertCutS.v, with its module paths changed. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanPlanImages AsanInit AsanStartup StartupPlanAsan StartupHSAsan AsanRenumLarge StartupPlanAsan727 StartupHSAsanLarge727.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanCheckSplit AsanStartupCertP.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanStartupCertCut0.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma startup_spine_r0 : lstate ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_asan727 0) KC0 BFUEL 479 None (asan_a_init 0) (startup_plan727 0) = Some startup_mid_r0.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some startup_mid_r0)). Qed.

Lemma startup_spine_r1 : lstate ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_asan727 1) KC0 BFUEL 479 None (asan_a_init 1) (startup_plan727 1) = Some startup_mid_r1.
Proof. vm_cast_no_check (@eq_refl (option acs) (Some startup_mid_r1)). Qed.
