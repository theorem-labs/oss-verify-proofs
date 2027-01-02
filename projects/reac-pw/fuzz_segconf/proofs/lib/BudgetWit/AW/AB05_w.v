(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AB05.v (theorem-labs/oss-verify-proofs@6b32741d849a), with its module paths changed, its addresses moved to reac-pw/fuzz_segconf's ASan build (remap.py 2d846496640d with port_core 7a74e72920e6's elfmap map; every plan pc and data address checked by symbol), startup_plan_tfib_ranges recomputed for fuzz_segconf.asan's code (itabranges.py 6bd6b8036747 --rule text: the .text whole, (0x31ed4, 112997 words)), and each hand-off branch's globals-registration tail measured on fuzz_segconf.asan (plantail.py f8aa639d5cc7 probef, then insert --replace-tail --from-probe: 86 XMemset steps, one PMmap at internal_mmap+4 for descriptor 86, the one with an ODR indicator, and 3 more XMemset steps, for its 88 asan_globals descriptors and the descriptor table). *)
(* Modified by Theorem Labs, 2026-11: made from A/AB05.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: [startup_plan_tfib_ranges], the range of the whole text, is taken out, because the
   start-up run reads the table of A/AB01rb.v now. *)
(* Modified by Theorem Labs, 2026-12: the plan is A/AB05.v's, taken to this library's plan type by PlanTw_w.T; the 22
   sub-plans that stood here are removed. *)
(* Read from: fuzz_segconf.asan (reac-pw/fuzz_segconf asan) sha256 48c5355bdacbc5ba2e0a9ff843627969cb5d2913316654369904b549fc904ef8; unstripped twin sha256 4362701197e4cecdb46108f7694774021f7b8d5e7bd85cfe200fa90ad7a63c32 *)
(* The start-up plan of the 16 GiB library.  The two libraries run the same instructions with the
   same plan; only the plan type is a copy (BudgetWit/AW/YA0c_w.v), and [PlanTw_w.T] maps one to
   the other. *)
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.BudgetWit.AW Require Import YA0c_w.
From OSSVerify.Common.BudgetWit.AW Require PlanTw_w.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A Require AB05.
Import APG.
Definition startup_plan_tfib : plan := PlanTw_w.T AB05.startup_plan_tfib.
