(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Effect.

Record layout (A B : Type) := {
  context : Type;
  argument : context -> A;
  memory : context -> heap;
  scratch : context -> region;
  valid : context -> Prop;
  run : context -> (machine_state -> Prop) -> Prop;
  returns : context -> B -> machine_state -> Prop;
  mono : Effect.monotone run;
  preserve : forall s b r, returns s b r -> modifies (scratch s) (memory s) (ms_mem r)
}.
Arguments context {_ _} _.
Arguments argument {_ _} _ _.
Arguments memory {_ _} _ _.
Arguments scratch {_ _} _ _.
Arguments valid {_ _} _ _.
Arguments run {_ _} _ _ _.
Arguments returns {_ _} _ _ _ _.
Arguments mono {_ _} _.
Arguments preserve {_ _} _ _ _ _ _.

Section Operation.
Context {A B : Type} (L : layout A B) (f : A -> B).
Definition contract :=
  Effect.contract (memory L) (scratch L) (valid L) (run L)
    (fun s => returns L s (f (argument L s))) ms_mem.

Theorem lift :
  (forall s, valid L s -> run L s (returns L s (f (argument L s)))) -> contract.
Proof.
  intro Run. apply Effect.introduce; [exact (mono L)| |exact Run].
  intros s r. apply preserve.
Qed.

Theorem lower : contract ->
  forall s, valid L s -> run L s (returns L s (f (argument L s))).
Proof. intro H. exact (Effect.invoke _ _ _ _ _ _ (mono L) H). Qed.

Theorem call (H : contract) s F (k : machine_state -> Prop) :
  valid L s -> apart (scratch L s) (support F) -> holds F (memory L s) ->
  (forall r, returns L s (f (argument L s)) r -> holds F (ms_mem r) -> k r) ->
  run L s k.
Proof.
  intros V D Live K. apply (mono L s _ _ (H s F V D Live)).
  intros r [R Frame]. exact (K r R Frame).
Qed.
End Operation.

Section Agreement.
Context {A B : Type}.

Record site (L : layout A B) (input : A) := {
  entry : context L;
  frame : assertion;
  same_input : argument L entry = input;
  ready : valid L entry;
  separate : apart (scratch L entry) (support frame);
  owns : holds frame (memory L entry)
}.

Definition finishes {L input} (s : site L input) (v : B) :=
  run L (entry L input s) (fun r =>
    returns L (entry L input s) v r /\ holds (frame L input s) (ms_mem r)).

Theorem agree (f : A -> B) {I} (images : I -> layout A B)
    (proofs : forall i, contract (images i) f)
    input (sites : forall i, site (images i) input) :
  exists v, v = f input /\ forall i, finishes (sites i) v.
Proof.
  exists (f input). split; [reflexivity|].
  intro i. unfold finishes. destruct (sites i) as [s F Eq V D Live].
  apply (call _ _ (proofs i) s F _ V D Live).
  intros r H Keep. rewrite Eq in H. exact (conj H Keep).
Qed.
End Agreement.

Ltac expose_memory H ms :=
  repeat match type of H with
  | ex _ => destruct H as [? H]
  | _ /\ _ => destruct H as [? H]
  end; subst ms.
