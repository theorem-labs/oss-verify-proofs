(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Agreement.

Definition completes {B} (p : program B) :=
  forall e, exists x g, evaluates p e x g /\ zg_sched32 g = mask e /\ zg_cfg g = config e.

Section Results.
Context {A B I : Type}.
Variable model : A -> program B.
Variable images : I -> layout A (program B).
Variable proofs : forall i, contract (images i) model.
Variable semantics : forall i, interpreter (images i).

Theorem common input (H : completes (model input)) (sites : forall i, site (images i) input) e :
  (forall i, settings _ (semantics i) (entry _ _ (sites i)) = e) ->
  exists x g, evaluates (model input) e x g /\ zg_sched32 g = mask e /\ zg_cfg g = config e /\
    forall i, let L := images i in let s := entry L input (sites i) in
      executes L (semantics i) s x g
        (fun r => returns L s r /\ holds (frame L input (sites i)) (after L r)).
Proof.
  intro Same. destruct (H e) as (x & g & R & M & C).
  exists x, g. exact (conj R (conj M (conj C
    (agree model images proofs semantics input sites e x g R Same)))).
Qed.
End Results.

Record implementation {A B} (model : A -> program B) := link {
  image : layout A (program B);
  verified : contract image model;
  semantics : interpreter image
}.
Arguments link {_ _} _ _ _ _.
Arguments image {_ _ _} _.
Arguments verified {_ _ _} _.
Arguments semantics {_ _ _} _.

Definition linked {A B I} {model : A -> program B}
    (providers : I -> implementation model) :=
  common model (fun i => image (providers i)) (fun i => verified (providers i))
    (fun i => semantics (providers i)).
