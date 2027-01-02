(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: the recorded hand-off states replaced by the states seg100 .. seg105 reach at LPS 727298f3 from both CONFIG_RSEQ values, computed in the build and met into one table; the plans renumbered by a map read from a probe. *)
(* Modified by Theorem Labs, 2026-12: each segment runs once at each CONFIG_RSEQ value; the runs and their met states moved to AsStartupHSFG2.v, AsStartupHSFG3.v and AsStartupHSFG4.v. *)
(* [comment removed for export] *)

(* [comment removed for export] *)

From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.boost_beast.http_request.lib Require Import AxSymExec3 AsanPlanCore AsanPlan AsHSTab
  AsImages AsPlanImages AsStartup AsStartupPlan AsStartupRanges AsPlanRegen AsStartupHS1 AsStartupHSC AsStartupHSA
  AsStartupHSFG2 AsStartupHSFG3 AsStartupHSFG4.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
Unset Lia Cache.

(* LPS 727298f3: the main entry's states, hand-offs 0 .. 5, computed in the build: seg100 .. seg105
   renumbered by [vsh_100] (the same map, a probe of the run: seg100 .. seg105 reach the six main-entry hand-offs from both values with the fresh counter at 6577 = 6570 + 7), run from both CONFIG_RSEQ values' states at 100 .. 105, and the
   two values' states at each hand-off met ([AsPlanRegen.join_states]: equal registers, maps and
   bounds, a probe of the run: each of the twelve runs checks against the met table), so the main phase reads one table.  [vsh_main] is the numbering the main phase's
   recorded constants move by.  [HSF_asan_0] .. [HSF_asan_5] are in AsStartupHSFG2.v, AsStartupHSFG3.v and
   AsStartupHSFG4.v. *)
Definition vsh_100 : nat -> nat := tshift [(13%nat, 5%nat); (326%nat, 7%nat)].
Definition vsh_main : nat -> nat := vsh_100.
Definition startup_plan_seg100_k : plan := psh vsh_100 startup_plan_seg100.
Definition startup_plan_seg101_k : plan := psh vsh_100 startup_plan_seg101.
Definition startup_plan_seg102_k : plan := psh vsh_100 startup_plan_seg102.
Definition startup_plan_seg103_k : plan := psh vsh_100 startup_plan_seg103.
Definition startup_plan_seg104_k : plan := psh vsh_100 startup_plan_seg104.
Definition startup_plan_seg105_k : plan := psh vsh_100 startup_plan_seg105.
Definition HSF_asan_table : list (nat * acs) := [(0%nat, HSF_asan_0); (1%nat, HSF_asan_1); (2%nat, HSF_asan_2); (3%nat, HSF_asan_3); (4%nat, HSF_asan_4); (5%nat, HSF_asan_5)].
Definition HSF_asan (h : nat) : option acs := hs_lookup h HSF_asan_table.
