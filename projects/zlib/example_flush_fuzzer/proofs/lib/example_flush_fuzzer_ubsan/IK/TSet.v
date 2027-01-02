(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2027-01: the lemmas rz_msteps and rz_conseq, which no proof uses, are taken out. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs MemImageType RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import CatSim ShapeAlg.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.PropExec.FPState}.

Definition TSet : Type := config -> Prop.

Definition realizes (segs : list Segment) (c : config) (Q : TSet) : Prop :=
  exists ms', msteps segs (cfg_ms c) ms' /\ Q (mkCfg ms' (cfg_model c)).

Lemma rz_step : forall segs ms model ms' T,
  m_halted model = None ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = RiscvSemantics.MachineOk ms' ->
  realizes segs (mkCfg ms' model) T ->
  realizes segs (mkCfg ms model) T.
Proof.
  intros segs ms model ms' T Hh Hsvc Hstep (ms'' & Hrun & HQ). cbn [cfg_ms cfg_model] in *.
  exists ms''. split; [| exact HQ].
  eapply mst_step; [exact Hsvc | exact Hstep | exact Hrun].
Qed.

Lemma rz_now : forall segs ms model (Q : TSet),
  Q (mkCfg ms model) -> realizes segs (mkCfg ms model) Q.
Proof. intros segs ms model Q H. exists ms. split; [apply mst_refl | exact H]. Qed.

End FXG.
