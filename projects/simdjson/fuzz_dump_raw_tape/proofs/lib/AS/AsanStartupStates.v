(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded start-up plan is renumbered by a map read from a probe run, and its join and hand-off states are computed in the build by the check itself, once per CONFIG_RSEQ value, instead of the recorded ones; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/AsanStartupCert.v, lines 6-12, 26-30, 39-89. *)
(* Modified by Theorem Labs, 2026-12: the start-up plan with its join states, the hand-off table with [HS_asan_forall], and the result shape at each CONFIG_RSEQ value, cut from lib/AS/AsanStartupCert.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.simdjson.fuzz_dump_raw_tape.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanPlanImages AsanInit AsanStartup StartupPlanAsan PlanRegen.
From OSSVerify.Proofs.simdjson.fuzz_dump_raw_tape.lib.AS Require Export AsanStartupRuns AsanStartupHS_0 AsanStartupHS_1.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition VJ_A (r : Z) : list (nat * acs) := if Z.eqb r 1 then fst (fst REGEN_A_1) else fst (fst REGEN_A_0).
Definition HL_A (r : Z) : list (nat * acs) := if Z.eqb r 1 then snd (fst REGEN_A_1) else snd (fst REGEN_A_0).
Definition HS_asan (r : Z) : nat -> option acs := hlookup (HL_A r).
Definition startup_plan_r (r : Z) : plan := pshd F_A (hlookup (VJ_A r)) 0 startup_plan.

(* the result shape of each check, as the run that computed the states gives it *)
Definition startup_shape_0 : shape := match snd REGEN_A_0 with COk s => s | CErr _ _ _ => SNil end.
Definition startup_shape_1 : shape := match snd REGEN_A_1 with COk s => s | CErr _ _ _ => SNil end.
Definition startup_shape (r : Z) : shape := if Z.eqb r 1 then startup_shape_1 else startup_shape_0.

(* A fact of every computed hand-off state, from a boolean test of the list it is read from. *)
Lemma HS_asan_forall : forall (P : acs -> bool) (b : bool),
  forallb (fun q => P (snd q)) (HL_A (rseq_z b)) = true ->
  forall h ch, HS_asan (rseq_z b) h = Some ch -> P ch = true.
Proof.
  intros P b Hall h ch. unfold HS_asan, hlookup.
  destruct (find (fun q => Nat.eqb (fst q) h) (HL_A (rseq_z b))) as [q|] eqn:Hf; [|discriminate].
  intros Hq. injection Hq as <-. apply find_some in Hf as [Hin _].
  exact (proj1 (forallb_forall _ _) Hall q Hin).
Qed.
