(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: the start-up plan of libdiginet/fuzz_transport: cgif's A/AB05.v relocated onto fuzz_transport.asan by a Theorem Labs tool (sha256 2d846496640d; internal record) with the core dry run's address map from cgif's asan image to fuzz_transport's (a Theorem Labs tool (sha256 4d51ec1c0069; internal record), as port_core 0e4e065eab9f's step 1) (286 mapped; 4 review rows left as the donor's: page-size/count decimals 64 / 48), startup_plan_tfib_ranges = fuzz_transport's whole .text (itabranges.py (internal record, sha256 6bd6b8036747), rule text: 0x310d0 + 116254 words), and every arm's tail replaced by the probe-measured one (plantail.py (start-up set of record, sha256 f8aa639d5cc7) probef + insert --replace-tail: 50 arms x [XMemset*41], cgif 4). Collected with it (the both-arms ColA d198e5a14160 of the collector of record): 50 hand-off states at main 0x80dc4 (A/AB01.v). *)
(* Modified by Theorem Labs, 2026-11: made from A/AB05.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: the text of the plan is taken out: the plan is that of A/AB05.v, taken to this
   library's plan type by common/BudgetWit/AW/PlanTw_w.v. [startup_plan_tfib_ranges] is taken out with it, because the
   start-up run reads the table of A/AB01rb.v. *)
(* Read from: fuzz_transport.asan (libdiginet/fuzz_transport asan) sha256 e89be137db17b720e0310addc2dcc601998945478a9102e6a9850b0566106350; unstripped twin sha256 86efc3a80314981197619c115e313dbde50e8b86a6c5fefad4e5cc420250c792 *)
(* The start-up plan of the 16 GiB library.  The two libraries run the same instructions with the
   same plan; only the plan type is a copy (BudgetWit/AW/YA0c_w.v), and [PlanTw_w.T] maps one to
   the other. *)
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.BudgetWit.AW Require Import YA0c_w.
From OSSVerify.Common.BudgetWit.AW Require PlanTw_w.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.A Require AB05.
Import APG.
Definition startup_plan_tfib : plan := PlanTw_w.T AB05.startup_plan_tfib.
