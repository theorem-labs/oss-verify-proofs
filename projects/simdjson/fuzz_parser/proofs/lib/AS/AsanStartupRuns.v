(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded plan is renumbered where it is checked (a map read off a probe of the run at 727298f3) and its splits on AT_RANDOM's position move with the auxv's size, the hand-off state and the result shape are computed in the build, one certificate per CONFIG_RSEQ value. *)
(* Modified by Theorem Labs, 2026-12: the fuels, instruction tables and renumbered plans of the five start-up segments, moved here from AsanStartupCert.v, AsanStartupCertB.v, AsanStartupCertC.v, AsanStartupCertD.v and AsanStartupCert2.v; [seg_walk] is new. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.simdjson.fuzz_parser.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanPlanImages AsanInit AsanNodesWJoin AsanStartup StartupPlanAsan StartupPlan2Asan PlanRegen PlanWalk.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition BFUEL : nat := 400000.
Definition KC0 : nat := 0.
Definition FUEL : nat := 3000.

(* The variable renumbering of the recorded start-up plans at LPS 727298f3, read off the probe
   runs of this image recorded in the unit's probe notes (the launch adds V_G and V_GID and the
   run reads the whole auxv, so the run allocates its fresh variables at other numbers):
   [vsteps] moves a variable up by the sum of the steps at or below it. *)
Definition VSH : list (nat * nat) := [(78%nat, 4%nat); (310%nat, 2%nat)].
Definition vsh : nat -> nat := vsteps VSH.

Definition IT0 : itab := mk_itab_ranges ASEGS startup_plan_ranges_0.
Lemma IT0_ok : itab_sound ASEGS IT0.
Proof. apply APS.mk_itab_ranges_sound. Qed.
(* the recorded plan, renumbered, with its splits on [e_atr8] moved by [atr8_shift r] *)
Definition startup_plan_k (r : Z) : plan := pmid e_atr8 (atr8_shift r) (psh vsh startup_plan).

Definition ITB : itab := mk_itab_ranges ASEGS startup_plan_ranges_A.
Lemma ITB_ok : itab_sound ASEGS ITB.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition startup_plan_segA_k (r : Z) : plan := pmid e_atr8 (atr8_shift r) (psh vsh startup_plan_segA).

Definition ITC : itab := mk_itab_ranges ASEGS startup_plan_ranges_B.
Lemma ITC_ok : itab_sound ASEGS ITC.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition startup_plan_segB_k (r : Z) : plan := pmid e_atr8 (atr8_shift r) (psh vsh startup_plan_segB).

Definition ITD : itab := mk_itab_ranges ASEGS startup_plan_ranges_C.
Lemma ITD_ok : itab_sound ASEGS ITD.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition startup_plan_segC_k (r : Z) : plan := pmid e_atr8 (atr8_shift r) (psh vsh startup_plan_segC).

Definition IT2 : itab := mk_itab_ranges ASEGS startup2_plan_ranges.
Lemma IT2_ok : itab_sound ASEGS IT2.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition startup2_plan_k (r : Z) : plan := pmid e_atr8 (atr8_shift r) (psh vsh startup2_plan).

(* One segment's plan [p] run once from [cs] by the certificates' own check: the hand-off states it reaches and its
   result shape. *)
Definition seg_walk (IT : itab) (n0 : nat) (r : Z) (cs : acs) (p : plan) : tabs * cres :=
  walk (fun c q => check ASEGS IT ASAN n0 AsanInit.LIMIT r (XNS ASEGS ASAN n0 AsanInit.LIMIT) XE0 XB0 (fun _ => None) KC0 BFUEL FUEL None c q)
    erange (fun c => if is_ecall_at ASEGS c then node_brk2 ASAN AsanInit.LIMIT c else None) (fun h => h)
    (fun _ _ _ _ => None) (fun _ => None) walk_depth ([], []) cs p.
Definition walk_shape (w : tabs * cres) : shape := match snd w with COk s => s | CErr _ _ _ => SHole 999 end.
