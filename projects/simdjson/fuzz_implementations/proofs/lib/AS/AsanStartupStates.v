(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded start-up plan is renumbered by a map read from a probe run, and its join and hand-off states are computed in the build by the check itself, once per CONFIG_RSEQ value, instead of the recorded ones; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/AsanStartupCert.v, lines 6-12, 26-30, 44-89. *)
(* Modified by Theorem Labs, 2026-12: the start-up plan with its join states, the hand-off table and the result shape at each CONFIG_RSEQ value, moved here from AsanStartupCert.v. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.simdjson.fuzz_implementations.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanPlanImages AsanInit AsanStartup StartupPlanAsan PlanRegen.
From OSSVerify.Proofs.simdjson.fuzz_implementations.lib.AS Require Export AsanStartupRuns AsanStartupHS_0 AsanStartupHS_1.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition VJ_A (r : Z) : list (nat * acs) := if Z.eqb r 1 then fst (fst REGEN_A_1) else fst (fst REGEN_A_0).
Definition HL_A (r : Z) : list (nat * acs) := if Z.eqb r 1 then snd (fst REGEN_A_1) else snd (fst REGEN_A_0).
Definition HS_asan (r : Z) : nat -> option acs := hlookup (HL_A r).
Definition startup_plan_r (r : Z) : plan := pshd F_A (hlookup (VJ_A r)) 0 startup_plan.

(* the result shape of each check, as the run that computed the states gives it *)
Definition startup_shape_0 : shape := match snd REGEN_A_0 with COk s => s | CErr _ _ _ => SNil end.
Definition startup_shape_1 : shape := match snd REGEN_A_1 with COk s => s | CErr _ _ _ => SNil end.
Definition startup_shape (r : Z) : shape := if Z.eqb r 1 then startup_shape_1 else startup_shape_0.
