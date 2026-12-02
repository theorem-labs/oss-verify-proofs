(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanRenumLarge StartupPlanAsan StartupJSAsan727.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup_plan727 (r : Z) : plan := plan727 (JS_asan727 r) startup_plan.
