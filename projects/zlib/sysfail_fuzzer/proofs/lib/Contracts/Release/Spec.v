(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Effect.

(* Release consumes exactly one block. Clients can keep the others in any
   order, with the same multiplicities, and frame assertions on their bytes. *)
Definition removes {B : Type} (b : B) (before after : list B) :=
  Permutation (b :: after) before.

Record layout := bind {
  block : Type;
  site : Type;
  result : Type;
  memory : site -> heap;
  changes : site -> region;
  valid : site -> Prop;
  run : site -> (result -> Prop) -> Prop;
  returns : site -> result -> Prop;
  after : result -> heap;
  target : site -> block;
  live : site -> list block;
  remaining : site -> list block;
  mono : Effect.monotone run;
  keep : forall s r, returns s r -> modifies (changes s) (memory s) (after r)
}.

Section Release.
Variable L : layout.
Definition post s r :=
  removes (target L s) (live L s) (remaining L s) /\ returns L s r.
Definition contract :=
  Effect.contract (memory L) (changes L) (valid L) (run L) post (after L).

Theorem lift :
  (forall s, valid L s -> removes (target L s) (live L s) (remaining L s)) ->
  (forall s, valid L s -> run L s (returns L s)) -> contract.
Proof.
  intros Removed Run. apply Effect.introduce.
  - exact (mono L).
  - intros s r [_ R]. exact (keep L s r R).
  - intros s V. exact (mono L s _ _ (Run s V) (fun _ R => conj (Removed s V) R)).
Qed.

Theorem call (C : contract) s F (k : result L -> Prop) :
  valid L s -> apart (changes L s) (support F) -> holds F (memory L s) ->
  (forall r, returns L s r -> holds F (after L r) ->
    removes (target L s) (live L s) (remaining L s) -> k r) ->
  run L s k.
Proof.
  intros V D Live K. apply (mono L s _ _ (C s F V D Live)).
  intros r [[Removed R] Frame]. exact (K r R Frame Removed).
Qed.

Theorem lower (C : contract) s : valid L s -> run L s (returns L s).
Proof.
  intro V. exact (call C s emp _ V (fun _ _ h => h) I (fun r R _ _ => R)).
Qed.

Theorem decreases (C : contract) s F :
  valid L s -> apart (changes L s) (support F) -> holds F (memory L s) ->
  run L s (fun r => returns L s r /\ holds F (after L r) /\
    S (length (remaining L s)) = length (live L s)).
Proof.
  intros V D Live. refine (call C s F _ V D Live _).
  intros r R Frame Removed. exact (conj R (conj Frame (Permutation_length Removed))).
Qed.
End Release.
