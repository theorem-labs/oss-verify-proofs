(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded start-up plan is renumbered by a map read from a probe run, and its join and hand-off states are computed in the build by the check itself, once per CONFIG_RSEQ value, instead of the recorded ones; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/BothStartupCert.v, lines 6-12, 26-30, 44-89. *)
(* Modified by Theorem Labs, 2026-12: the join states, hand-off states and result shape at CONFIG_RSEQ value 0, cut from lib/AS/BothStartupCert.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147; they are computed by [walk_B] of BothStartupRuns.v. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.simdjson.fuzz_print_json.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesB AsanPlanImagesB AsanInit AsanStartup StartupPlanBoth PlanRegen PlanWalk BothStartupRuns.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(* A state here is a hint: the certificate checks the whole plan again. *)
Definition REGEN_B_0 : tabs * cres := Eval vm_compute in walk_B 0.
