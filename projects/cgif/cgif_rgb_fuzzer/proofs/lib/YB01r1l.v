(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of YB01.v and the recorded band join state of YB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with PlanRegen.v (the hand-off states collected in one run of the check), and the recorded plan's variables renumbered by a map read from the run; the AsanUbsan twin of YB00r.v. *)
(* The trb (AsanUbsan) start-up run's hand-off states with EVar 6 at most 10 at the run's
   CONFIG_RSEQ flag 1, computed from the run rather than recorded, exactly as [YB00r1.v] does for
   the Asan build. The recorded plan [YB05.startup_plan_trb] is checked with its variables
   renumbered ([vsh]) and its one [PVia] join state and floor replaced ([PlanRegen.pvia_set]); the
   recorded [YB01.HS_trb] and [YB03.JS_trb_band] were written against the released model's launch. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/YB01r.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: its hand-off states at CONFIG_RSEQ 1 with EVar 6 at most 10, computed from the join state of YB01r1.v with the definitions of YB01rd.v. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import YA0c YB01rd YB01r1.
Import APG.
Open Scope Z_scope.

Definition HSL_1l : list (nat * acs) := Eval vm_compute in HSL 1 (band_le JS_1).
