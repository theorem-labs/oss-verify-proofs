(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/MainFactsAsan.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 9 of its 15 lines of code are new or changed and 924 lines of the source are left out. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesB AsanPlanImagesB AsanInit AsanStartup StartupPlanBoth StartupHSBoth AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanCheckSplit BothStartupCertP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import BothStartupCertCut0.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma startup_leaf5_r0 :
  leaf_ok ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_both727 0) KC0 BFUEL
    [NCase false; NLin 14; NViaJs; NLin 1; NCase false] (SHole 0) 2521 None startup_mid_r0 (lskip 479 (startup_plan727 0)) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.

Lemma startup_leaf5_r1 :
  leaf_ok ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_both727 1) KC0 BFUEL
    [NCase false; NLin 14; NViaJs; NLin 1; NCase false] (SHole 0) 2521 None startup_mid_r1 (lskip 479 (startup_plan727 1)) = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
