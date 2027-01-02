(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of YB00.v and the recorded band join state of YB02.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with PlanRegen.v (the hand-off states collected in one run of the check), and the recorded plan's variables renumbered by a map read from the run; the shape of cgif/cgif_file_fuzzer's A/AB01r.v. *)
(* The tra start-up run's hand-off states with EVar 6 at most 10 at the run's CONFIG_RSEQ flag 0,
   computed from the run rather than recorded. The recorded plan [YB04.startup_plan_tra] is
   checked with its variables renumbered ([vsh]) and its one [PVia] join state and floor replaced
   ([PlanRegen.pvia_set]); the recorded [YB00.HS_tra] and [YB02.JS_tra_band] were written against
   the released model's launch. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/YB00r.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: its hand-off states at CONFIG_RSEQ 0 with EVar 6 at most 10, computed from the join state of YB00r0.v with the definitions of YB00rd.v. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import YA0c YB00rd YB00r0.
Import APG.
Open Scope Z_scope.

Definition HSL_0l : list (nat * acs) := Eval vm_compute in HSL 0 (band_le JS_0).
