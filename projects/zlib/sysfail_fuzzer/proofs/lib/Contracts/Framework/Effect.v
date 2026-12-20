(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.

(* Calls with callbacks expose an execution predicate on continuations.
   A caller can use the frame rule before choosing a concrete allocator run. *)
Section Effect.
Context {S R : Type}.
Variable memory : S -> heap.
Variable writes : S -> region.
Variable pre : S -> Prop.
Variable execute : S -> (R -> Prop) -> Prop.
Variable post : S -> R -> Prop.
Variable after : R -> heap.

Definition contract :=
  forall s F, pre s -> apart (writes s) (support F) -> holds F (memory s) ->
    execute s (fun r => post s r /\ holds F (after r)).

Definition monotone :=
  forall s (Q Q' : R -> Prop), execute s Q -> (forall r, Q r -> Q' r) -> execute s Q'.

Theorem introduce : monotone ->
  (forall s r, post s r -> modifies (writes s) (memory s) (after r)) ->
  (forall s, pre s -> execute s (post s)) -> contract.
Proof.
  intros Mono Preserve Run s F P Sep Live.
  apply (Mono s _ _ (Run s P)). intros r H. split; [exact H|].
  exact (frame _ _ _ _ Sep (Preserve s r H) Live).
Qed.

Theorem invoke : monotone -> contract -> forall s, pre s -> execute s (post s).
Proof.
  intros Mono Run s P.
  apply (Mono s _ _ (Run s emp P (fun _ _ x => x) I)). intros r H. exact (proj1 H).
Qed.
End Effect.
