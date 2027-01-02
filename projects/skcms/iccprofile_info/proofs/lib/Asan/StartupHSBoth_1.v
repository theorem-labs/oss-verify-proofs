(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the recorded hand-off state HS0 is gone: the hand-off and join states are computed in the build, once per CONFIG_RSEQ layout, by PlanRegen.collect_hj over the start-up check, the plan's fresh variables are renumbered where it is checked (vsh_su), and its stack window is 6144513 bytes, was 8388608. *)
(* Modified by Theorem Labs, 2026-12: the join states, the hand-off state and the result shape at CONFIG_RSEQ value 1, cut from lib/Asan/StartupHSBoth.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147 and collected in a walk. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.skcms.iccprofile_info.lib.Asan Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanFO AsanInit
  BothAsanPlanImages StartHooksBoth StartupPlanBoth PlanRegen PlanWalk StartupRunsBoth.
Import ListNotations. Import AX2. Import APC. Import AP.
Open Scope Z_scope.

(* A state here is a hint: the certificate checks the whole plan again. *)
Definition REGEN_1 : tabs * (nat * nat) * cres := Eval vm_compute in regen_su 1.
