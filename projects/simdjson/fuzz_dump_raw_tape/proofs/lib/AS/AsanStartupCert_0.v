(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded start-up plan is renumbered by a map read from a probe run, and its join and hand-off states are computed in the build by the check itself, once per CONFIG_RSEQ value, instead of the recorded ones; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/AsanStartupCert.v, lines 6-12, 26-30, 39-89. *)
(* Modified by Theorem Labs, 2026-12: the certificate at CONFIG_RSEQ value 0, cut from lib/AS/AsanStartupCert.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147; [vm_cast_no_check] makes the same cast [cert_refl] made. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.simdjson.fuzz_dump_raw_tape.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanPlanImages AsanInit AsanStartup StartupPlanAsan AsanStartupStates.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(* The kernel runs the check once, in the VM, at [Qed]. *)
Lemma startup_cert_r0 :
  check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT 0 XN0 XE0 XB0 (HS_asan 0) KC0 BFUEL FUEL None (asan_a_init 0) (startup_plan_r 0) = COk (startup_shape 0).
Proof. vm_cast_no_check (@eq_refl cres (COk (startup_shape 0))). Qed.
