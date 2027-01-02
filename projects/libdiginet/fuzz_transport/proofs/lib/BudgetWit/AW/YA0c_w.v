(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YA0c.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: made from Reusable/YA0c.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the checker's CONFIG_RSEQ argument for the auxv layout); check_coll added (the check run once over a plan, handing each state it reaches at a hand-off to BudgetWit/AW/PlanRegen_w.v's collector); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common.BudgetWit.AW Require Export YA0c_w.
