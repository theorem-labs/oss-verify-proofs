(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the recorded hand-off state HS0 is gone: the hand-off and join states are computed in the build, once per CONFIG_RSEQ layout, by PlanRegen.collect_hj over the start-up check, the plan's fresh variables are renumbered where it is checked (vsh_su), and its stack window is 6144513 bytes, was 8388608. *)
(* Modified by Theorem Labs, 2026-12: the definitions the runs need are moved to StartupRunsAsan.v, and the runs to StartupHSAsan_1.v and StartupHSAsan_0.v, one run per CONFIG_RSEQ value. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.skcms.iccprofile_info.lib.Asan Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanFO AsanInit
  AsanPlanImages StartHooks StartupPlanAsan PlanRegen PlanWalk.
From OSSVerify.Proofs.skcms.iccprofile_info.lib.Asan Require Export StartupRunsAsan StartupHSAsan_1 StartupHSAsan_0.
Import ListNotations. Import AX2. Import APC. Import AP.
Open Scope Z_scope.

Definition REGEN (rsb : bool) : tabs * (nat * nat) * cres := if rsb then REGEN_1 else REGEN_0.
Definition su_weaken (rsb : bool) : plan -> plan := su_weaken_by (rseq_z rsb) (fst (snd (fst (REGEN rsb)))) (snd (snd (fst (REGEN rsb)))).

(** The hand-off and join states of the runs, one table each per layout.  [StartupCertAsan] re-checks the plan against
    them. *)
Definition SU (rsb : bool) : list (nat * acs) * list (nat * acs) := (snd (fst (fst (REGEN rsb))), fst (fst (fst (REGEN rsb)))).

Definition HS_asan (rsb : bool) : nat -> option acs := hlookup (fst (SU rsb)).
Definition JS_asan (rsb : bool) : nat -> option acs := hlookup (snd (SU rsb)).
Definition startup_plan (rsb : bool) : plan := startup_plan_w (su_weaken rsb) (JS_asan rsb).
