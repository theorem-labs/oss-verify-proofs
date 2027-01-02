(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Hooked Ports Factor Resource.

(* A callback may retire a block. The caller recovers a borrowed input if
   it is outside the machine's permitted changes. This check also works
   for a read-only argument with no callbacks. *)
Section Read.
Context {A P : Type} (contents : A -> list Z).
Record layout := {
  core : Hooked.layout A P;
  address : Hooked.context core -> Z;
  access : Hooked.context core -> Resource.interpretation;
  split : forall s, Factor.factor (Hooked.valid core s)
    (holds (Resource.footprint (Resource.points_to (access s) (address s)
       (contents (Hooked.argument core s)))) (Hooked.memory core s))
}.

Variable M : layout.
Let L := core M.
Definition input s := Resource.points_to (access M s) (address M s)
  (contents (Hooked.argument L s)).
Definition ports : @Ports.layout A P :=
  Ports.bind L
    {| Ports.supply := input; Ports.receive := fun _ _ => emp;
       Ports.requirements := split M; Ports.guarantee := fun _ _ _ => I;
       Ports.included := fun _ _ _ h => False_rect _ h |}.

Variable model : A -> P.
Theorem call (proof : Ports.contract ports model) q (c : Ports.site ports q)
    (k : Hooked.response L -> Prop) :
  let s := Ports.entry _ _ c in
  let F := Ports.live _ _ c in
  apart (Hooked.scratch L s) (support (Resource.payload (input s))) ->
  (forall r, Hooked.returns L s r ->
    holds (star (Resource.payload
      (Resource.points_to (access M s) (address M s) (contents q))) F) (Hooked.after L r) ->
    k r) ->
  Hooked.run L s (model q) k.
Proof.
  intros s F D K. apply (Ports.call ports model proof q c).
  intros r (Post & _ & _ & Frame). apply K; [exact Post|].
  rewrite <- (Ports.same _ _ c).
  destruct (Ports.owns _ _ c) as [[Sep [Read _]] _].
  exact (conj Sep (conj (frame _ _ _ _ D (Hooked.preserve L s r Post) Read) Frame)).
Qed.
End Read.

Ltac extract segs m src xs monitor :=
  let A := constr:((bytes_at segs m src (map (Z_to_bv 8) xs) /\
                   Forall (fun b => (0 <= b < 256)%Z) xs) /\ monitor) in
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    let f := constr:(ltac:(Factor.gather) : Factor.factor P A) in exact f
  end.
