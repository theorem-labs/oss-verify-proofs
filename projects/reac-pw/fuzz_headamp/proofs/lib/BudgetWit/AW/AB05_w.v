(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: proofs/cgif/cgif_file_fuzzer/lib/A/AB05.v at theorem-labs/oss-verify-proofs@6b32741d849a; the plan is relocated to reac-pw/fuzz_headamp's fuzz_headamp.asan (sha256 f3e0669d2819) by Theorem Labs tools (2d846496640d) with port_core 0e4e065eab9f's address map, its itab ranges set by itabranges.py --rule text to the image's .text whole ((0x306e4, 108888)), and each registration arm's tail measured on this image by plantail.py probef and written by plantail.py insert --replace-tail --from-probe (all 50 arms [XMemset*44], no PMmap: 43 asan globals, none with an ODR indicator); module paths changed *)
(* Modified by Theorem Labs, 2026-11: made from A/AB05.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: [startup_plan_tfib_ranges], the range of the whole text, is taken out, because the
   start-up run reads the table of A/AB01rb.v now. *)
(* Modified by Theorem Labs, 2026-12: the plan is A/AB05.v's, taken to this library's plan type by PlanTw_w.T; the 22
   sub-plans that stood here are removed. *)
(* Read from: fuzz_headamp.asan (reac-pw/fuzz_headamp asan) sha256 f3e0669d2819724922df0556b11c2dcd22d1e16fe7e0fe1535ce784b34436c47; unstripped twin sha256 b5f352154c54a97c66fd92dfa228e8a854498f6cd313dba0107900546b043f9a *)
(* The start-up plan of the 16 GiB library.  The two libraries run the same instructions with the
   same plan; only the plan type is a copy (BudgetWit/AW/YA0c_w.v), and [PlanTw_w.T] maps one to
   the other. *)
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.BudgetWit.AW Require Import YA0c_w.
From OSSVerify.Common.BudgetWit.AW Require PlanTw_w.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.A Require AB05.
Import APG.
Definition startup_plan_tfib : plan := PlanTw_w.T AB05.startup_plan_tfib.
