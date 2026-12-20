(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule.

Section Agreement.
Context {A B : Type}.

Record interpreter (L : layout A (program B)) := {
  settings : context L -> environment;
  executes : context L -> B -> zghost -> (response L -> Prop) -> Prop;
  interpret : forall s p x g Q, evaluates p (settings s) x g ->
    run L s p Q -> executes s x g Q
}.

Context {I : Type} (model : A -> program B) (images : I -> layout A (program B)).
Variable proofs : forall i, contract (images i) model.
Variable semantics : forall i, interpreter (images i).

Theorem agree input (sites : forall i, site (images i) input) e x g :
  evaluates (model input) e x g ->
  (forall i, settings _ (semantics i) (entry _ _ (sites i)) = e) ->
  forall i, let L := images i in let s := entry L input (sites i) in
    executes L (semantics i) s x g
      (fun r => returns L s r /\ holds (frame L input (sites i)) (after L r)).
Proof.
  intros Result Same i. eapply interpret.
  - rewrite Same. exact Result.
  - exact (shared model images proofs input sites i).
Qed.
End Agreement.
