(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: the plan is fuzz_qdisc.asan's own: cgif_file_fuzzer's start-up plan (A/AB05.v at theorem-labs/oss-verify-proofs@6b32741d849a) relocated to this image by remap.py (asan-kit) with port_core 0e4e065eab9f's elfmap map, its itab ranges from itabranges.py --rule text (the .text whole: (0x2f9e4, 102995)), and each registration arm's tail measured by plantail.py probef on this image (all 50 arms [XMemset; XMemset; main], no PMmap: one asan global, no ODR indicator) and written by plantail.py insert --replace-tail --from-probe; the donor checker accepts the start-up with it (Cert: cgif's startup_shape) (a Theorem Labs lane). *)
(* Modified by Theorem Labs, 2026-11: made from A/AB05.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: [startup_plan_tfib_ranges], the range of the whole text, is taken out, because the
   start-up run reads the table of A/AB01rb.v now. *)
(* Modified by Theorem Labs, 2026-12: the plan is A/AB05.v's, taken to this library's plan type by PlanTw_w.T; the 22
   sub-plans that stood here are removed. *)
(* Read from: fuzz_qdisc.asan (reac-pw/fuzz_qdisc asan) sha256 980e2b8458528060633e6c98fff20d2f46b97738c06eae4307d09f59c82c890e; unstripped twin sha256 d77ead7cec5c42ebc28aff0443565f333cbb4dd08f5f1101d3deb805d5e34aac *)
(* The start-up plan of the 16 GiB library.  The two libraries run the same instructions with the
   same plan; only the plan type is a copy (BudgetWit/AW/YA0c_w.v), and [PlanTw_w.T] maps one to
   the other. *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.BudgetWit.AW Require Import YA0c_w.
From OSSVerify.Common.BudgetWit.AW Require PlanTw_w.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.A Require AB05.
Import APG.
Definition startup_plan_tfib : plan := PlanTw_w.T AB05.startup_plan_tfib.
