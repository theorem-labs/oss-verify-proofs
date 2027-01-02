(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made for LPS 727298f3 in place of the recorded hand-off states of AB01.v and the recorded join state of AB03.v: both computed in the build from the start-up run by check, per CONFIG_RSEQ flag, with Reusable/PlanRegen.v; the shape of cgif/cgif_file_fuzzer's A/AB01r.v in this working copy; made from A/AB01r0.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w): the computations of BudgetWit/AW/AB01r_w.v at CONFIG_RSEQ flag 0 (AB01r1_w.v holds flag 1), the hand-off states collected arm by arm in one run of the check each (AB01rb_w.v). *)
(* Modified by Theorem Labs, 2026-12: the states are those of A/AB01r0.v, not of a run of this file; [CS_VIA_0] and
   the imports that are not needed any more are taken out. *)
(* Modified by Theorem Labs, 2026-12: one definition without use removed. *)
(* The hand-off states of the start-up run at CONFIG_RSEQ flag 0: those of A/AB01r0.v, because the
   run is the same at both limits. *)
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require Import YK09.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.A Require AB01r0.
Import APC.
Definition HSL_0 : list (nat * acs) := AB01r0.HSL_0.
