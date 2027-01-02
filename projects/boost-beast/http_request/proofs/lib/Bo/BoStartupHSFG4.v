(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: the recorded hand-off states replaced by the states seg100 .. seg105 reach at LPS 727298f3 from both CONFIG_RSEQ values, computed in the build and met into one table; the plans renumbered by a map read from a probe. *)
(* Modified by Theorem Labs, 2026-12: made from lib/Bo/BoStartupHSF.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: its runs of segments 104 and 105, one pass each (one is enough, since each segment is a straight line with one hand-off); BoStartupHSFG2.v, BoStartupHSFG3.v and BoStartupHSFG4.v share the twelve runs, and BoStartupCertG2.v, BoStartupCertG3.v and BoStartupCertG4.v check all twelve against the table. *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.boost_beast.http_request.lib Require Import AxSymExec3 AsanPlanCore AsanPlan AsHSTab
  BothImages BothPlanImages BoStartup BoStartupPlan BoStartupRanges AsPlanRegen BoStartupHS1 BoStartupHSC BoStartupHSA.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* The states at hand-offs 4 and 5 for BoStartupHSF.v.  One pass against an empty table
   ([collect_k 1]) stops at the segment's hand-off with the state that it reaches, and the states from
   the two CONFIG_RSEQ values are met ([join_states]).  The plans are [startup_plan_seg104_k] and
   [startup_plan_seg105_k] of BoStartupHSF.v,
   which uses this file: [vsh_91] is the map that it names [vsh_100]. *)
Definition HSF_both_4 : acs := Eval vm_compute in
  let p := psh vsh_91 startup_plan_seg104 in
  let last (s : acs) := hstate (collect_k 1 (seg_run startup_plan_seg104_xranges p s) []) s 4 in
  join_states (last HSA_both_104_0) (last HSA_both_104_1).
Definition HSF_both_5 : acs := Eval vm_compute in
  let p := psh vsh_91 startup_plan_seg105 in
  let last (s : acs) := hstate (collect_k 1 (seg_run startup_plan_seg105_xranges p s) []) s 5 in
  join_states (last HSA_both_105_0) (last HSA_both_105_1).
