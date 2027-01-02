(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of AB01.v and the recorded join state of AB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v; the shape of cgif/cgif_file_fuzzer's A/AB01r.v in this working copy; the computations of this unit's BudgetWit/AW/AB01r_w.v at CONFIG_RSEQ flag 1 (BudgetWit/AW/AB01r0_w.v holds flag 0), with the hand-off states collected arm by arm (BudgetWit/AW/AB01rb_w.v), as plugin-hostd/fuzz_command's A/AB01r1.v does; the hand-off states collected in one run of the check. *)
(* Modified by Theorem Labs, 2026-12: the states are those of A/AB01r1.v, not of a run of this file; [CS_VIA_1] and
   the imports that are not needed any more are taken out. *)
(* Modified by Theorem Labs, 2026-12: one definition without use removed. *)
(* The hand-off states of the start-up run at CONFIG_RSEQ flag 1: those of A/AB01r1.v, because the
   run is the same at both limits. *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK09.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A Require AB01r1.
Import APC.
Definition HSL_1 : list (nat * acs) := AB01r1.HSL_1.
