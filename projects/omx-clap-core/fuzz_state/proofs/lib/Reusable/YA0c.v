(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the run's CONFIG_RSEQ flag as a section variable of the plan nodes); check_coll added, the check run once over a plan handing each state it reaches at a hand-off to a collector (Reusable/PlanRegen.v); with libreac/fuzz_boxreg's repair of its copy of this file (its proofs/lib/Reusable/YA0c.v). *)
From OSSVerify.Common.Reusable Require Export YA0c.
