(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Operation Hooked Ports Resource Factor.

Record layout (A B : Type) := bind {
  abi : Operation.layout A B;
  supplied : Operation.context abi -> Resource.resource;
  updated : Operation.context abi -> B -> assertion;
  split : forall s, Factor.factor (Operation.valid abi s)
    (holds (Resource.footprint (supplied s)) (Operation.memory abi s));
  published : forall s v ms, Operation.returns abi s v ms -> holds (updated s v) (ms_mem ms);
  contained : forall s v x, support (updated s v) x -> support (Resource.payload (supplied s)) x
}.
Arguments abi {_ _} _.
Arguments updated {_ _} _ _ _.

Section Calls.
Context {A B : Type} (L : layout A B).
Let M := abi L.
Variable model : A -> B.

Definition ports : @Ports.layout A B :=
  Ports.bind (Ports.operation M model)
    (@Ports.Build_exchange A B (Ports.operation M model) (supplied _ _ L)
      (fun s _ => updated L s (model (Operation.argument M s))) (split _ _ L)
      (fun s => published _ _ L s (model (Operation.argument M s)))
      (fun s _ => contained _ _ L s (model (Operation.argument M s)))).

Definition contract := Ports.contract ports model.
Definition lift := Ports.lift ports model.
Definition lower := Ports.lower ports model.
Definition site := Ports.site ports.

Definition finishes {q} (c : site q) (v : B) :=
  let s := Ports.entry _ _ c in
  Operation.run M s (fun r =>
    Operation.returns M s v r /\ holds (star (updated L s v) (Ports.live _ _ c)) (ms_mem r)).

Lemma call (proof : contract) q (c : site q) : finishes c (model q).
Proof.
  unfold finishes. apply (Ports.call ports model proof q c).
  intros r H. rewrite <- (f_equal model (Ports.same _ _ c)). exact H.
Qed.
End Calls.

Theorem agree {A B I} (model : A -> B) (images : I -> layout A B)
    (proofs : forall i, contract (images i) model) q
    (sites : forall i, site (images i) model q) :
  exists v, v = model q /\ forall i, finishes (images i) model (sites i) v.
Proof. exists (model q). split; [reflexivity|]. intro i. exact (call _ _ (proofs i) _ (sites i)). Qed.
