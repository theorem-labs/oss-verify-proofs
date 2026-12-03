(* SPDX-License-Identifier: MIT *)
(* AsanStartupCertCut0 -- the state after the plan's 479-step linear prefix.
   Computed once here; certified by AsanStartupCertCutS.v.
   SPLIT mechanically from AsanStartupCert.v. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanPlanImages AsanInit AsanStartup StartupPlanAsan StartupHSAsan AsanRenumLarge StartupPlanAsan727 StartupHSAsanLarge727.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanCheckSplit AsanStartupCertP.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition startup_mid_r0 := Eval vm_compute in
  (match lstate ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_asan727 0) KC0 BFUEL 479 None (asan_a_init 0) (startup_plan727 0) with Some s => s | None => (asan_a_init 0) end).

Definition startup_mid_r1 := Eval vm_compute in
  (match lstate ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT 1 XN0 XE0 XB0 (HS_asan727 1) KC0 BFUEL 479 None (asan_a_init 1) (startup_plan727 1) with Some s => s | None => (asan_a_init 1) end).
