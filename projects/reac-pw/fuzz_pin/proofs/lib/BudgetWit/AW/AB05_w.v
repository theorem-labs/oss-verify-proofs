(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: the plan is fuzz_pin.asan's own: cgif_file_fuzzer's start-up plan (proofs/cgif/cgif_file_fuzzer/lib/A/AB05.v at theorem-labs/oss-verify-proofs@6b32741d849a) relocated to this image by remap.py (asan-kit, 2d846496640d) with port_core 0e4e065eab9f's elfmap map, its itab ranges from itabranges.py --rule text (the .text whole: (0x3031c, 104938)), and each registration arm's tail measured by plantail.py f8aa639d5cc7 probef on this image (all 50 arms [XMemset*23; PMmap at internal_mmap+4 0x64390, the ODR indicator's DenseMap page; XMemset*2; main]) and written by plantail.py insert --replace-tail --from-probe; module paths changed to this unit's lib/Reusable and lib/A. *)
(* Modified by Theorem Labs, 2026-11: made from A/AB05.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: [startup_plan_tfib_ranges], the range of the whole text, is taken out, because the
   start-up run reads the table of A/AB01rb.v now. *)
(* Modified by Theorem Labs, 2026-12: the plan is A/AB05.v's, taken to this library's plan type by PlanTw_w.T; the 22
   sub-plans that stood here are removed. *)
(* Read from: fuzz_pin.asan (reac-pw/fuzz_pin asan) sha256 3e4859aed23f78a6eb028120d664abda29bcb8a3bfdea5d6ee5b32b646de9d16; unstripped twin sha256 435309a6b12c4d3e09a8484ec253b5fab600e4f00c28694ac28db2fc7a4475ab *)
(* The start-up plan of the 16 GiB library.  The two libraries run the same instructions with the
   same plan; only the plan type is a copy (BudgetWit/AW/YA0c_w.v), and [PlanTw_w.T] maps one to
   the other. *)
From OSSVerify.Proofs.reac_pw.fuzz_pin.lib.BudgetWit.AW Require Import YA0c_w.
From OSSVerify.Common.BudgetWit.AW Require PlanTw_w.
From OSSVerify.Proofs.reac_pw.fuzz_pin.lib.A Require AB05.
Import APG.
Definition startup_plan_tfib : plan := PlanTw_w.T AB05.startup_plan_tfib.
