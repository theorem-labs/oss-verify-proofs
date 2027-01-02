(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: the start-up plan of libdiginet/fuzz_codec: cgif's A/AB05.v relocated onto fuzz_codec.asan by a Theorem Labs tool (sha256 2d846496640d) with a Theorem Labs tool of port_core (tools/pg-reloc/0e4e065eab9f/port_core.py) (cgif asan -> fuzz_codec asan; 286 mapped, 0 review rows), startup_plan_tfib_ranges = fuzz_codec's whole .text (tools/startup/itabranges.py (frozen 6bd6b8036747), rule text: 0x30b34 + 110015 words), and every arm's tail replaced by the probe-measured one (tools/startup/plantail.py (frozen f8aa639d5cc7) probef + insert --replace-tail: 50 arms x [XMemset*41], cgif 4). Collected with it (both-arms tools/startup/coq/ColA.v (frozen d198e5a14160)): 50 hand-off states at main 0x803ac (A/AB01.v). *)
(* Modified by Theorem Labs, 2026-11: made from A/AB05.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: the text of the plan is taken out: the plan is that of A/AB05.v, taken to this
   library's plan type by common/BudgetWit/AW/PlanTw_w.v. [startup_plan_tfib_ranges] is taken out with it, because the
   start-up run reads the table of A/AB01rb.v. *)
(* Read from: fuzz_codec.asan (libdiginet/fuzz_codec asan) sha256 7d470194ffdbde8b30a9810840f8e81d620ba1c555d510c475daeff37548a422; unstripped twin sha256 b28356da1a6547814e3a3c56e2d9e065e4f5b45715ccb5a236942cda3471fe1d *)
(* The start-up plan of the 16 GiB library.  The two libraries run the same instructions with the
   same plan; only the plan type is a copy (BudgetWit/AW/YA0c_w.v), and [PlanTw_w.T] maps one to
   the other. *)
From OSSVerify.Proofs.libdiginet.fuzz_codec.lib.BudgetWit.AW Require Import YA0c_w.
From OSSVerify.Common.BudgetWit.AW Require PlanTw_w.
From OSSVerify.Proofs.libdiginet.fuzz_codec.lib.A Require AB05.
Import APG.
Definition startup_plan_tfib : plan := PlanTw_w.T AB05.startup_plan_tfib.
