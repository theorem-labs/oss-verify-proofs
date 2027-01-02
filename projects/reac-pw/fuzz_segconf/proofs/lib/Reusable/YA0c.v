(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YA0c.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the CONFIG_RSEQ flag rz passed to the pnscan and layout nodes and to the initial state; check_coll added, the check run once over a plan, handing each state it reaches at a hand-off to Reusable/PlanRegen.v's collector, as reac-pw/fuzz_headamp's Reusable/YA0c.v). *)
From OSSVerify.Common.Reusable Require Export YA0c.
