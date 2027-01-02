(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded plan is renumbered where it is checked (a map read off a probe of the run at 727298f3) and its splits on AT_RANDOM's position move with the auxv's size, the hand-off state and the result shape are computed in the build, one certificate per CONFIG_RSEQ value. *)
(* Modified by Theorem Labs, 2026-12: the plan, the hand-off states and the shape are moved to AsanStartupRuns.v, AsanStartupHS_0.v, AsanStartupHS_1.v and AsanStartupStates.v; the certificates stay, with their statements. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.simdjson.fuzz_parser.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanPlanImages AsanInit AsanNodesWJoin AsanStartup StartupPlanAsan.
From OSSVerify.Proofs.simdjson.fuzz_parser.lib.AS Require Export AsanStartupStates.
Unset Lia Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Lemma startup_certB_0 : runB 0 (HS_asanB 0) = COk startup_shapeB_0.
Proof. vm_cast_no_check (@eq_refl cres (COk startup_shapeB_0)). Qed.
Lemma startup_certB_1 : runB 1 (HS_asanB 1) = COk startup_shapeB_1.
Proof. vm_cast_no_check (@eq_refl cres (COk startup_shapeB_1)). Qed.
Lemma startup_certB : forall r, 0 <= r <= 1 -> runB r (HS_asanB r) = COk (startup_shapeB r).
Proof. intros r Hr. assert (r = 0 \/ r = 1) as [-> | ->] by lia; [exact startup_certB_0 | exact startup_certB_1]. Qed.
