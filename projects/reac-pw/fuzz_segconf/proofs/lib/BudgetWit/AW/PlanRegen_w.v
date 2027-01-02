(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12: the join of two states goes through both fact lists in one order (kn_both), and a hand-off reached for the first time is not compared with itself; the code for it is taken from the start-up checker of another proof of this repository. *)
(* Modified by Theorem Labs, 2026-12: the join of two states (kn_both) and the other definitions that no file uses any
   more are out. *)
From OSSVerify.Common.BudgetWit.AW Require Export PlanRegen_w.
