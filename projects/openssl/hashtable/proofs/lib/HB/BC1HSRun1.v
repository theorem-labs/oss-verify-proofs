(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the start-up hand-off states are computed in the build from the check's own run and kept against the recorded ones, renumbered by [C1_F]). *)
(* Modified by Theorem Labs, 2026-12: made from lib/HB/BC1HS.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: its run at CONFIG_RSEQ = 1, as one pass of the fast collector (Common/CxF/CxfCollect.v); each value has its own file, so that the two run in parallel. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.openssl.hashtable.lib Require Import AxSymExec3 AsanPlanCore AsanInit CxPlan HBPlanImage HBAtable HBCheck0 BC1 PlanRegen CxfCollect.
Import ListNotations. Import AX2. Import APC. Import CAP.
Open Scope Z_scope.

(* The plan is [BC1HS.c1_plan_r], which this file cannot name because BC1HS.v uses this file.  BC1HS.v builds the
   hand-off table from these states, and [BC1Cert] checks the run against the table again. *)
Definition c1_leaves1 : list (nat * acs) := Eval vm_compute in
  cr_leaves (CXFC.collect_f HASEGS (APC.mk_itab_ranges HASEGS c1_ranges) HAT NX0 AsanInit.LIMIT ha0_XN ha0_XE ha0_XB
    0 true false true 400000 3000 None (init_acs_r 1 HAT) (psh (vshift_tab c1_shift) c1_plan) []).
