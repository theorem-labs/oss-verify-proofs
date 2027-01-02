(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded plan is renumbered where it is checked (a map read off a probe of the run at 727298f3) and its splits on AT_RANDOM's position move with the auxv's size, the hand-off state and the result shape are computed in the build, one certificate per CONFIG_RSEQ value. *)
(* Modified by Theorem Labs, 2026-12: the hand-off states and result shapes at CONFIG_RSEQ value 1, moved here from the five BothStartupCert files and computed in one run of each segment. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.simdjson.fuzz_parser.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound BothPlanImages AsanInit AsanNodesWJoin BothStartup StartupPlanBoth StartupPlan2Both PlanRegen PlanWalk BothStartupRuns.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(* Each segment starts from the state the one before it hands off, so the five runs stay in one row.  A state here is a
   hint: the certificates check every segment again. *)
Definition W_A_1 : tabs * cres := Eval vm_compute in seg_walk IT0 NX0 1 (both_init 1) (startup_plan_both_k 1).
Definition HS_A_1 : acs := Eval vm_compute in hstate (snd (fst W_A_1)) (hform (both_init 1)) 10.
Definition startup_shape_1 : shape := Eval vm_compute in walk_shape W_A_1.

Definition W_B_1 : tabs * cres := Eval vm_compute in seg_walk ITB (nxt HS_A_1) 1 HS_A_1 (startup_plan_both_segA_k 1).
Definition HS_B_1 : acs := Eval vm_compute in hstate (snd (fst W_B_1)) (hform HS_A_1) 11.
Definition startup_shapeB_1 : shape := Eval vm_compute in walk_shape W_B_1.

Definition W_C_1 : tabs * cres := Eval vm_compute in seg_walk ITC (nxt HS_B_1) 1 HS_B_1 (startup_plan_both_segB_k 1).
Definition HS_C_1 : acs := Eval vm_compute in hstate (snd (fst W_C_1)) (hform HS_B_1) 12.
Definition startup_shapeC_1 : shape := Eval vm_compute in walk_shape W_C_1.

Definition W_D_1 : tabs * cres := Eval vm_compute in seg_walk ITD (nxt HS_C_1) 1 HS_C_1 (startup_plan_both_segC_k 1).
Definition HS_D_1 : acs := Eval vm_compute in hstate (snd (fst W_D_1)) (hform HS_C_1) 0.
Definition startup_shapeD_1 : shape := Eval vm_compute in walk_shape W_D_1.

Definition W_2_1 : tabs * cres := Eval vm_compute in seg_walk IT2 (nxt HS_D_1) 1 HS_D_1 (startup2_plan_both_k 1).
Definition HSL2_1 : list (nat * acs) := Eval vm_compute in snd (fst W_2_1).
Definition startup2_shape_1 : shape := Eval vm_compute in walk_shape W_2_1.
