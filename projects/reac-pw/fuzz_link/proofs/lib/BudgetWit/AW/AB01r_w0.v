(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: the 50 hand-off states are collector pass 2's own (coq/ColA.v d198e5a14160 through colrun 59778df6f00b, HSDUMP of ZStartColL/Pass2.vo on reac-pw/fuzz_link's asan image with the plan lib/A/AB05.v and its measured tail of 44 XMemset pairs: 220 leaves, 0 failure leaves, every hole walked), formed by hsform.py eb5d13059ca8 of the start-up tool set (sha256 c99b47f502d4; internal record); nothing is filled *)
(* Modified by Theorem Labs, 2026-11: made from A/AB01.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w); then made for LPS 727298f3 in place of the recorded hand-off states of AB01_w.v and the recorded join state of AB03_w.v: both computed in the build from the start-up run at the 16 GiB limit by check, per CONFIG_RSEQ flag, with BudgetWit/AW/PlanRegen_w.v (as A/AB01r.v, through reac-pw/fuzz_role's BudgetWit/AW/AB01r_w.v). The computation is split per CONFIG_RSEQ flag (AB01r_wb: the definitions; AB01r_w0, AB01r_w1: one flag each, compiled in parallel; AB01r_w: both, under the names the unit reads), as reac-pw/fuzz_role's working copy took it from plugin-hostd/fuzz_command. *)
(* Modified by Theorem Labs, 2026-12: the states are those of A/AB01r0.v, not of a run of this file; [CS_VIA_0] and the
   imports that are not needed any more are taken out. *)
(* The band join state and the hand-off states of the start-up run at CONFIG_RSEQ flag 0: those of
   A/AB01r0.v, because the run is the same at both limits. *)
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YK09.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require AB01r0.
Import APC.
Definition JS_0 : acs := AB01r0.JS_0.
Definition HSL_0 : list (nat * acs) := AB01r0.HSL_0.
