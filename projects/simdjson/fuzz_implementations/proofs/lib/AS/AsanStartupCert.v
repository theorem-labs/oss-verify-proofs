(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the recorded start-up plan is renumbered by a map read from a probe run, and its join and hand-off states are computed in the build by the check itself, once per CONFIG_RSEQ value, instead of the recorded ones; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/AsanStartupCert.v, lines 6-12, 26-30, 44-89. *)
(* Modified by Theorem Labs, 2026-12: the runs, the states and the two closed certificates are moved to AsanStartupRuns.v, AsanStartupHS_0.v, AsanStartupHS_1.v, AsanStartupStates.v, AsanStartupCert_0.v and AsanStartupCert_1.v. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.simdjson.fuzz_implementations.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanPlanImages AsanInit AsanStartup StartupPlanAsan PlanRegen AsanStartupCert_0 AsanStartupCert_1.
From OSSVerify.Proofs.simdjson.fuzz_implementations.lib.AS Require Export AsanStartupStates.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* The certificate for both values of the flag, from the two closed ones.  Neither value is pinned. *)
Lemma startup_cert : forall b : bool,
  check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT (rseq_z b) XN0 XE0 XB0 (HS_asan (rseq_z b)) KC0 BFUEL FUEL None
        (asan_a_init (rseq_z b)) (startup_plan_r (rseq_z b)) = COk (startup_shape (rseq_z b)).
Proof. intros [|]; [exact startup_cert_r1 | exact startup_cert_r0]. Qed.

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
