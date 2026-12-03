(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree RzCPS Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
Import ListNotations.
Import ITree.Exc.

Section NodeStep.
Variable segs : list Segment.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable obs : Model -> Model -> Prop.
Hypothesis obs_refl : forall mo, obs mo mo.
Hypothesis obs_sym : forall mo1 mo2, obs mo1 mo2 -> obs mo2 mo1.
Hypothesis obs_trans : forall mo1 mo2 mo3, obs mo1 mo2 -> obs mo2 mo3 -> obs mo1 mo3.
Hypothesis nstep_obs : forall n mo1 mo2 rsp mo1' evs, obs mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obs mo1' mo2'.
Context {St : Type}.

(** The node step: every config the run reaches from [c] is the end of one node step from [c]'s kernel model. *)

(** The node step, then the rest of the model action from each config it reaches. *)

(** [implMA_sys] with the refinement's own premise: [implMA]'s [unr_free] makes the decoder take every answer the
    node has from [c]'s kernel model (an answer it refused would end the model in [Unr]), so the run only gives the
    step; [Q] is asked for the decoded answer. *)
Lemma implMA_sys_u : forall {A} (n : node) (dec : resp -> option A) (s : St) (Q : A -> St -> config -> Prop)
    (c : config) (P' : config -> Prop),
  cps segs (eq c) P' ->
  (forall c', P' c' -> exists rsp mo1, nstep n (cfg_model c) rsp mo1 [] /\ obs mo1 (cfg_model c')
                                       /\ forall a, dec rsp = Some a -> Q a s c') ->
  implMA segs node nstep obs (msys n dec) s Q c.
Proof.
  intros A n dec s Q c P' Hc Hk [Hu _]. eapply cps_conseq; [exact Hc| intros c0 E; exact E|].
  intros c' HP. destruct (Hk c' HP) as (rsp & mo1 & Hst & Ho & HQ).
  destruct (dec rsp) as [a|] eqn:Hd.
  - exists a, s, mo1. split; [| split; [exact Ho| exact (HQ a eq_refl)]].
    unfold msys, enode. cbn [tpath]. exists rsp, mo1, [], []. split; [exact Hst|].
    split; [rewrite Hd; cbn; repeat split| reflexivity].
  - exfalso. apply (Hu [] mo1). unfold msys, enode. cbn [tpath]. exists rsp, mo1, [], []. split; [exact Hst|].
    split; [rewrite Hd; cbn; repeat split| reflexivity].
Qed.

(** The same, then the rest of the model action. *)
Lemma implMA_sys_bind_u : forall {A B} (n : node) (dec : resp -> option A) (k : A -> @M St B) (s : St)
    (Q : B -> St -> config -> Prop) (c : config) (P' : config -> Prop),
  cps segs (eq c) P' ->
  (forall c', P' c' -> exists rsp mo1, nstep n (cfg_model c) rsp mo1 [] /\ obs mo1 (cfg_model c')
                                       /\ forall a, dec rsp = Some a -> implMA segs node nstep obs (k a) s Q c') ->
  implMA segs node nstep obs (mbind (msys n dec) k) s Q c.
Proof.
  intros A B n dec k s Q c P' Hc Hk.
  apply (implMA_bind segs node nstep obs obs_sym obs_trans nstep_obs (msys n dec) k s
           (fun a s' c' => s' = s /\ implMA segs node nstep obs (k a) s Q c') Q c).
  - apply (implMA_sys_u n dec s _ c P' Hc). intros c' HP. destruct (Hk c' HP) as (rsp & mo1 & H1 & H2 & H3).
    exists rsp, mo1. split; [exact H1|]. split; [exact H2|]. intros a Ha. split; [reflexivity| exact (H3 a Ha)].
  - intros a s' c' [-> Hi]. exact Hi.
Qed.

(** The model reads its state: no machine step. *)

(** The model updates its state: no machine step. *)
Lemma implMA_upd : forall (f : St -> St) (s : St) (Q : unit -> St -> config -> Prop) (c : config),
  Q tt (f s) c -> implMA segs node nstep obs (mupd f) s Q c.
Proof.
  intros f s Q c HQ _ T c0 E HT. subst c0. apply HT. exists tt, (f s), (cfg_model c).
  split; [cbn; repeat split| split; [apply obs_refl| exact HQ]].
Qed.

End NodeStep.
