(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Effect.

(* The same hook program can be interpreted by machines with different
   worlds, allocator representations and kinds of return evidence. *)
Record layout (A Program : Type) := {
  context : Type;
  response : Type;
  argument : context -> A;
  memory : context -> heap;
  scratch : context -> region;
  valid : context -> Prop;
  run : context -> Program -> (response -> Prop) -> Prop;
  returns : context -> response -> Prop;
  after : response -> heap;
  mono : forall s p Q Q', run s p Q -> (forall r, Q r -> Q' r) -> run s p Q';
  preserve : forall s r, returns s r -> modifies (scratch s) (memory s) (after r)
}.
Arguments context {_ _} _.
Arguments response {_ _} _.
Arguments argument {_ _} _ _.
Arguments memory {_ _} _ _.
Arguments scratch {_ _} _ _.
Arguments valid {_ _} _ _.
Arguments run {_ _} _ _ _ _.
Arguments returns {_ _} _ _ _.
Arguments after {_ _} _ _.
Arguments mono {_ _} _ _ _ _ _ _ _.
Arguments preserve {_ _} _ _ _ _.

Section Hooked.
Context {A Program : Type} (L : layout A Program) (model : A -> Program).
Definition perform s := run L s (model (argument L s)).
Definition contract := Effect.contract (memory L) (scratch L) (valid L) perform (returns L) (after L).

Lemma monotone : Effect.monotone perform.
Proof. intros s Q Q' Run Refine. exact (mono L s _ _ _ Run Refine). Qed.

Theorem lift :
  (forall s, valid L s -> perform s (returns L s)) -> contract.
Proof. exact (Effect.introduce _ _ _ _ _ _ monotone (preserve L)). Qed.

Theorem lower : contract -> forall s, valid L s -> perform s (returns L s).
Proof. exact (Effect.invoke _ _ _ _ _ _ monotone). Qed.

Theorem call (H : contract) s F (k : response L -> Prop) :
  valid L s -> apart (scratch L s) (support F) -> holds F (memory L s) ->
  (forall r, returns L s r -> holds F (after L r) -> k r) -> perform s k.
Proof.
  intros V D Live K. apply (monotone s _ _ (H s F V D Live)).
  intros r [Post Keep]. exact (K r Post Keep).
Qed.

Record site (input : A) := {
  entry : context L;
  frame : assertion;
  same : argument L entry = input;
  ready : valid L entry;
  separate : apart (scratch L entry) (support frame);
  live : holds frame (memory L entry)
}.
End Hooked.

(* Agreement here concerns the command, including callbacks. Equality of
   concrete results additionally requires compatible callback responses. *)
Theorem shared {A Program I} (model : A -> Program) (images : I -> layout A Program)
    (proofs : forall i, contract (images i) model)
    input (sites : forall i, site (images i) input) i :
  let L := images i in let s := entry L input (sites i) in
  run L s (model input) (fun r => returns L s r /\ holds (frame L input (sites i)) (after L r)).
Proof.
  destruct (sites i) as [s F Eq V D Live]. cbn. subst input. exact (proofs i s F V D Live).
Qed.
