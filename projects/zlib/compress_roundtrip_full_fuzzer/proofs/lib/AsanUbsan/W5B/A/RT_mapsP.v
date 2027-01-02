(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Runtime-map facts: two runtime states with the same secondary list and the same layout have the same runtime
   maps. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.

Lemma rtm_same : forall Σ Σ' : rtsA, sec Σ' = sec Σ -> lay Σ' = lay Σ -> rt_maps Σ' = rt_maps Σ.
Proof. intros Σ Σ' Es El. unfold rt_maps. rewrite Es, El. reflexivity. Qed.

Lemma rtm_incl_same : forall (Σ Σ' : rtsA) (X : list (word * word)), sec Σ' = sec Σ -> lay Σ' = lay Σ ->
  incl (rt_maps Σ) X -> incl (rt_maps Σ') X.
Proof. intros Σ Σ' X Es El H. rewrite (rtm_same Σ Σ' Es El). exact H. Qed.
