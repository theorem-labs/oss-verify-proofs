(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: generated for libdiginet/fuzz_transport's asan image from the start-up collector of record (both-arms ColA d198e5a14160) run in the donor workspace with fuzz_transport's image, relocated plan (itabranges whole .text; probe-measured tail 50 x [XMemset*41]) and table; the pass-2 collector log, sha256 d96720c54ad7 *)
(* Modified by Theorem Labs, 2026-11: made from A/AB01r.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w): in place of the recorded hand-off states of AB01_w.v and the recorded join state of AB03_w.v, both computed in the build from the start-up run by check, per CONFIG_RSEQ flag; the hand-off states collected in one run of the check. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/BudgetWit/AW/AB01r_w.v at theorem-labs/oss-verify-proofs commit
   1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: the definitions that its two computed runs use, unchanged. *)
(* Modified by Theorem Labs, 2026-12: the definitions of the run are taken out, because the run of A/AB01rb.v serves
   both memory limits; the plan with its renumbered variables stays. *)
(* The start-up plan of the run at 16 GiB, with its variables renumbered as in A/AB01rb.v, and with
   the join state [js] of the run. *)
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YK11 YK0c YK09 YA01.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.BudgetWit.AW Require Import YA0c_w PlanRegen_w AB05_w.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.
Definition vsh (v : nat) : nat :=
if Nat.ltb v 9 then v else if Nat.eqb v 9 then 10%nat
else if Nat.ltb v 391 then (v + 4)%nat else (v + 6)%nat.
Definition plan_sh : plan := psh vsh startup_plan_tfib.
Definition plan_r (js : acs) : plan := pvia_set js (nxt js) plan_sh.
