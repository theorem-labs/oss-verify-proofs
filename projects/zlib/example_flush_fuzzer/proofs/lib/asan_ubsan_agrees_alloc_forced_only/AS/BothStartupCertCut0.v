(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesB AsanPlanImagesB AsanInit AsanStartup StartupPlanBoth StartupHSBoth AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanCheckSplit BothStartupCertP.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition startup_mid_r0 := Eval vm_compute in
  (match lstate ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_both727 0) KC0 BFUEL 479 None (asan_b_init 0) (startup_plan727 0) with Some s => s | None => (asan_b_init 0) end).

Definition startup_mid_r1 := Eval vm_compute in
  (match lstate ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_both727 1) KC0 BFUEL 479 None (asan_b_init 1) (startup_plan727 1) with Some s => s | None => (asan_b_init 1) end).
