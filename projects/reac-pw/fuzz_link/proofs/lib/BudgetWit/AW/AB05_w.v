(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-11: made from A/AB05.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-12: [startup_plan_tfib_ranges], the range of the whole text, is taken out, because the
   start-up run reads the table of A/AB01rb.v now. *)
(* Modified by Theorem Labs, 2026-12: the plan is A/AB05.v's, taken to this library's plan type by PlanTw_w.T; the 22
   sub-plans that stood here are removed. *)
(* Read from: fuzz_link.asan (reac-pw/fuzz_link asan) sha256 059dae63e07ca2d80ae9227fa125d40586a02172c96d2b6884f8617ab912061d; unstripped twin sha256 66cd0f159895f119b29a44eb3760cfda78506402a019729057dba69562af9d9f *)
(* The start-up plan of the 16 GiB library.  The two libraries run the same instructions with the
   same plan; only the plan type is a copy (BudgetWit/AW/YA0c_w.v), and [PlanTw_w.T] maps one to
   the other. *)
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import YA0c_w.
From OSSVerify.Common.BudgetWit.AW Require PlanTw_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require AB05.
Import APG.
Definition startup_plan_tfib : plan := PlanTw_w.T AB05.startup_plan_tfib.
