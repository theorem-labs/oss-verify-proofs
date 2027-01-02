(* SPDX-License-Identifier: MIT *)
(* Copied from libreac/fuzz_boxreg's proofs/lib/Reusable/PlanRegen.v (itself copied from cgif/cgif_file_fuzzer's proofs/lib/PlanRegen.v), with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: the join of two states goes through both fact lists in one order (kn_both), and a hand-off reached for the first time is not compared with itself; the code for it is taken from the start-up checker of another proof of this repository. *)
(* Modified by Theorem Labs, 2026-12: this file only loads common/Reusable/PlanRegen.v now, whose join of two states has
   no kn_both. *)
From OSSVerify.Common.Reusable Require Export PlanRegen.
