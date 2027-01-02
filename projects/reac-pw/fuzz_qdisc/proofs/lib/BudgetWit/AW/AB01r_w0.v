(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: the 50 hand-off states (and the pass-1 join state) are fuzz_qdisc.asan's own, collected by a Theorem Labs lane's start-up collector (tools/startup, set startup-set-2026-10-29) running the donor checker on this image with the plan probed for it (tail XMemset*2); header and Requires from proofs/libreac/fuzz_knock/lib/A (a Theorem Labs lane) *)
(* Modified by Theorem Labs, 2026-11: made from A/AB01.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w); then split per CONFIG_RSEQ flag as plugin-hostd/fuzz_command's BudgetWit/AW/AB01r_wb.v, AB01r_w0.v and AB01r_w1.v (the hand-off states collected arm by arm of the continuation's first case split), from reac-pw/fuzz_role's copy; internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: the states are those of A/AB01r0.v, not of a run of this file; [CS_VIA_0] and the
   imports that are not needed any more are taken out. *)
(* The band join state and the hand-off states of the start-up run at CONFIG_RSEQ flag 0: those of
   A/AB01r0.v, because the run is the same at both limits. *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK09.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.A Require AB01r0.
Import APC.
Definition JS_0 : acs := AB01r0.JS_0.
Definition HSL_0 : list (nat * acs) := AB01r0.HSL_0.
