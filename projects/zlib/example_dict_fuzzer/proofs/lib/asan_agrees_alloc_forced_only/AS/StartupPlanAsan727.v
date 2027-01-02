(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: written or adapted for zlib/example_large_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupPlanAsan727.v, with its module paths changed. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanRenumLarge StartupPlanAsan StartupJSAsan727.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup_plan727 (r : Z) : plan := plan727 (JS_asan727 r) startup_plan.
