(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the start-up hand-off states are computed in the build from the check's own run and kept against the recorded ones, renumbered by [C1_F]). *)
(* Modified by Theorem Labs, 2026-12: the hand-off states come from one pass at each CONFIG_RSEQ value, computed in BC1HSRun0.v and BC1HSRun1.v by the fast collector (Common/CxF/CxfCollect.v). *)
(* LPS 727298f3: the start-up hand-off states (hand-offs 0 and 1), computed in the build from the run
   (the method of jsoncons/fuzz_bigint's PlanRegenK.v and double-conversion/string_to_double_fuzzer's
   MainHSAsan.v).

   The recorded plan [BC1.c1_plan] is checked renumbered by [C1_F], a total monotone map read from probe
   runs of this plan at both CONFIG_RSEQ values: the new run's fresh variables sit 5 above the recorded
   ones up to the old 334 and 7 above from the old 335 on (old 100 is new 105 at [PBump 100]; old 399
   is new 406 at [PBump 399]; the run reaches the hand-offs with counter 521 where the recorded states
   have 514).  Each run is made once, by the collector on
   the fast checker's parts ([CXFC.collect_f], in BC1HSRun0.v and BC1HSRun1.v); one table, built from
   the states that both runs hand off ([CXFC.hand_table]), serves both values.  The recorded states
   ([BC1HSRec], in the launch layout the plan was written against) fix the order of the facts each
   computed state keeps ([PlanRegen.keep_facts]); every kept fact is the run's own, and [BC1Cert]
   checks the run against these states again. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.openssl.hashtable.lib Require Import AxSymExec3 AsanPlanCore AsanInit CxPlan HBPlanImage HBAtable HBCheck0 BC1 BC1HSRec PlanRegen CxfCollect BC1HSRun0 BC1HSRun1.
Import ListNotations. Import AX2. Import APC. Import CAP.
Open Scope Z_scope.

Definition C1_F : nat -> nat := vshift_tab c1_shift.
Definition c1_plan_r : plan := psh C1_F c1_plan.
(* One pass at each CONFIG_RSEQ value: [c1_leaves0] of BC1HSRun0.v and [c1_leaves1] of BC1HSRun1.v. *)
Definition C1_HSL : list (nat * acs) := Eval vm_compute in
  CXFC.hand_table (APC.entails_x HASEGS HAT NX0) [c1_leaves0; c1_leaves1].

Definition c1_hs0_ (_ : unit) : acs := Eval vm_compute in
  keep_facts NX0 (ash C1_F c1_hs0_rec) (hstate C1_HSL c1_hs0_rec 0).
Abbreviation c1_hs0 := (c1_hs0_ tt).
Definition c1_hs1_ (_ : unit) : acs := Eval vm_compute in
  keep_facts NX0 (ash C1_F c1_hs1_rec) (hstate C1_HSL c1_hs1_rec 1).
Abbreviation c1_hs1 := (c1_hs1_ tt).

Definition C1_HS (h : nat) : option acs := match h with 0%nat => Some c1_hs0 | 1%nat => Some c1_hs1 | _ => None end.
#[global] Opaque c1_hs0_ c1_hs1_.
