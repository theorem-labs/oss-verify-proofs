(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded plan is renumbered where it is checked (a map read off a probe of the run at 727298f3) and its splits on AT_RANDOM's position move with the auxv's size, the hand-off state and the result shape are computed in the build, one certificate per CONFIG_RSEQ value. *)
(* Modified by Theorem Labs, 2026-12: the hand-off tables, result shapes and checks of the five start-up segments, moved here from the five BothStartupCert files, so that no certificate waits for another. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.simdjson.fuzz_parser.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound BothPlanImages AsanInit AsanNodesWJoin BothStartup StartupPlanBoth StartupPlan2Both PlanRegen.
From OSSVerify.Proofs.simdjson.fuzz_parser.lib.AS Require Export BothStartupRuns BothStartupHS_0 BothStartupHS_1.
Unset Lia Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(* the certificate's own check, with hand-off table [js] *)
Definition run0 (r : Z) (js : nat -> option acs) : cres :=
  check BSEGS IT0 BOTH NX0 AsanInit.LIMIT r (XNS BSEGS BOTH NX0 AsanInit.LIMIT) XE0 XB0 js KC0 BFUEL FUEL None (both_init r) (startup_plan_both_k r).

Definition HS_A (r : Z) : acs := if Z.eqb r 1 then HS_A_1 else HS_A_0.
(* the hand-off table: only hand-off 10, at the computed state *)
Definition HS_bothA (r : Z) (h : nat) : option acs := if Nat.eqb h 10 then Some (HS_A r) else None.
Lemma HS_bothA_one : forall r h ch, HS_bothA r h = Some ch -> h = 10%nat /\ ch = HS_A r.
Proof. intros r h ch E. revert E. unfold HS_bothA. destruct (Nat.eqb_spec h 10) as [->|Hne]; intros E; [injection E as <-; split; reflexivity | discriminate E]. Qed.
Lemma NX_A_ge : forall r, (NX0 <= nxt (HS_A r))%nat.
Proof. intros r. unfold HS_A. destruct (Z.eqb r 1); vm_compute; lia. Qed.
Definition startup_shape (r : Z) : shape := if Z.eqb r 1 then startup_shape_1 else startup_shape_0.

Definition runB (r : Z) (js : nat -> option acs) : cres :=
  check BSEGS ITB BOTH (nxt (HS_A r)) AsanInit.LIMIT r (XNS BSEGS BOTH (nxt (HS_A r)) AsanInit.LIMIT) XE0 XB0 js KC0 BFUEL FUEL None (HS_A r) (startup_plan_both_segA_k r).

Definition HS_B (r : Z) : acs := if Z.eqb r 1 then HS_B_1 else HS_B_0.
(* the hand-off table: only hand-off 11, at the computed state *)
Definition HS_bothB (r : Z) (h : nat) : option acs := if Nat.eqb h 11 then Some (HS_B r) else None.
Lemma HS_bothB_one : forall r h ch, HS_bothB r h = Some ch -> h = 11%nat /\ ch = HS_B r.
Proof. intros r h ch E. revert E. unfold HS_bothB. destruct (Nat.eqb_spec h 11) as [->|Hne]; intros E; [injection E as <-; split; reflexivity | discriminate E]. Qed.
Lemma NX_B_ge : forall r, (NX0 <= nxt (HS_B r))%nat.
Proof. intros r. unfold HS_B. destruct (Z.eqb r 1); vm_compute; lia. Qed.
Definition startup_shapeB (r : Z) : shape := if Z.eqb r 1 then startup_shapeB_1 else startup_shapeB_0.

Definition runC (r : Z) (js : nat -> option acs) : cres :=
  check BSEGS ITC BOTH (nxt (HS_B r)) AsanInit.LIMIT r (XNS BSEGS BOTH (nxt (HS_B r)) AsanInit.LIMIT) XE0 XB0 js KC0 BFUEL FUEL None (HS_B r) (startup_plan_both_segB_k r).

Definition HS_C (r : Z) : acs := if Z.eqb r 1 then HS_C_1 else HS_C_0.
(* the hand-off table: only hand-off 12, at the computed state *)
Definition HS_bothC (r : Z) (h : nat) : option acs := if Nat.eqb h 12 then Some (HS_C r) else None.
Lemma HS_bothC_one : forall r h ch, HS_bothC r h = Some ch -> h = 12%nat /\ ch = HS_C r.
Proof. intros r h ch E. revert E. unfold HS_bothC. destruct (Nat.eqb_spec h 12) as [->|Hne]; intros E; [injection E as <-; split; reflexivity | discriminate E]. Qed.
Lemma NX_C_ge : forall r, (NX0 <= nxt (HS_C r))%nat.
Proof. intros r. unfold HS_C. destruct (Z.eqb r 1); vm_compute; lia. Qed.
Definition startup_shapeC (r : Z) : shape := if Z.eqb r 1 then startup_shapeC_1 else startup_shapeC_0.

Definition runD (r : Z) (js : nat -> option acs) : cres :=
  check BSEGS ITD BOTH (nxt (HS_C r)) AsanInit.LIMIT r (XNS BSEGS BOTH (nxt (HS_C r)) AsanInit.LIMIT) XE0 XB0 js KC0 BFUEL FUEL None (HS_C r) (startup_plan_both_segC_k r).

Definition HS_D (r : Z) : acs := if Z.eqb r 1 then HS_D_1 else HS_D_0.
(* the hand-off table: only hand-off 0, at the computed state *)
Definition HS_bothD (r : Z) (h : nat) : option acs := if Nat.eqb h 0 then Some (HS_D r) else None.
Lemma HS_bothD_one : forall r h ch, HS_bothD r h = Some ch -> h = 0%nat /\ ch = HS_D r.
Proof. intros r h ch E. revert E. unfold HS_bothD. destruct (Nat.eqb_spec h 0) as [->|Hne]; intros E; [injection E as <-; split; reflexivity | discriminate E]. Qed.
Lemma NX_D_ge : forall r, (NX0 <= nxt (HS_D r))%nat.
Proof. intros r. unfold HS_D. destruct (Z.eqb r 1); vm_compute; lia. Qed.
Definition startup_shapeD (r : Z) : shape := if Z.eqb r 1 then startup_shapeD_1 else startup_shapeD_0.

Definition run2 (r : Z) (js : nat -> option acs) : cres :=
  check BSEGS IT2 BOTH (nxt (HS_D r)) AsanInit.LIMIT r (XNS BSEGS BOTH (nxt (HS_D r)) AsanInit.LIMIT) XE0 XB0 js KC0 BFUEL FUEL None (HS_D r) (startup2_plan_both_k r).

Definition HS2_0 (h : nat) : option acs := match h with 1%nat | 2%nat => hlookup HSL2_0 h | _ => None end.
Definition HS2_1 (h : nat) : option acs := match h with 1%nat | 2%nat => hlookup HSL2_1 h | _ => None end.
(* the main phase's entry states, hand-offs 1 and 2, per rz *)
Definition HS_both2 (r : Z) : nat -> option acs := if Z.eqb r 1 then HS2_1 else HS2_0.
Definition startup2_shape (r : Z) : shape := if Z.eqb r 1 then startup2_shape_1 else startup2_shape_0.
