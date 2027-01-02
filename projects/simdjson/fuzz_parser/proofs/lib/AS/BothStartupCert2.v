(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded plan is renumbered where it is checked (a map read off a probe of the run at 727298f3) and its splits on AT_RANDOM's position move with the auxv's size, the hand-off state and the result shape are computed in the build, one certificate per CONFIG_RSEQ value. *)
(* Modified by Theorem Labs, 2026-12: the plan, the hand-off states and the shape are moved to BothStartupRuns.v, BothStartupHS_0.v, BothStartupHS_1.v and BothStartupStates.v; the certificates stay, with their statements. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.simdjson.fuzz_parser.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound BothPlanImages AsanInit AsanNodesWJoin BothStartup StartupPlanBoth StartupPlan2Both.
From OSSVerify.Proofs.simdjson.fuzz_parser.lib.AS Require Export BothStartupStates.
Unset Lia Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Lemma startup2_cert_0 : run2 0 (HS_both2 0) = COk startup2_shape_0.
Proof. vm_cast_no_check (@eq_refl cres (COk startup2_shape_0)). Qed.
Lemma startup2_cert_1 : run2 1 (HS_both2 1) = COk startup2_shape_1.
Proof. vm_cast_no_check (@eq_refl cres (COk startup2_shape_1)). Qed.
Lemma startup2_cert : forall r, 0 <= r <= 1 -> run2 r (HS_both2 r) = COk (startup2_shape r).
Proof. intros r Hr. assert (r = 0 \/ r = 1) as [-> | ->] by lia; [exact startup2_cert_0 | exact startup2_cert_1]. Qed.
