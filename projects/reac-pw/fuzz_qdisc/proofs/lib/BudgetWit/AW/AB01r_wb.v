(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: the 50 hand-off states (and the pass-1 join state) are fuzz_qdisc.asan's own, collected by a Theorem Labs lane's start-up collector (tools/startup, set startup-set-2026-10-29) running the donor checker on this image with the plan probed for it (tail XMemset*2); header and Requires from proofs/libreac/fuzz_knock/lib/A (a Theorem Labs lane) *)
(* Modified by Theorem Labs, 2026-11: made from A/AB01.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w); then split per CONFIG_RSEQ flag as plugin-hostd/fuzz_command's BudgetWit/AW/AB01r_wb.v, AB01r_w0.v and AB01r_w1.v (the hand-off states collected arm by arm of the continuation's first case split), from reac-pw/fuzz_role's copy; the hand-off states collected in one run of the check (reac-pw/fuzz_headamp's Reusable/PlanRegen.v and YA0c.v); internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: its comments call the build cluster by its name. *)
(* Modified by Theorem Labs, 2026-12: the definitions of the run are taken out, because the run of A/AB01rb.v serves
   both memory limits; the plan with its renumbered variables stays. *)
(* The start-up plan of the run at 16 GiB, with its variables renumbered as in A/AB01rb.v, and with
   the join state [js] of the run. *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YK0c YK09 YA01.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.BudgetWit.AW Require Import YA0c_w PlanRegen_w AB05_w.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.
Definition vsh (v : nat) : nat :=
if Nat.ltb v 9 then v else if Nat.eqb v 9 then 10%nat
else if Nat.ltb v 391 then (v + 4)%nat else (v + 6)%nat.
Definition plan_sh : plan := psh vsh startup_plan_tfib.
Definition plan_r (js : acs) : plan := pvia_set js (nxt js) plan_sh.
