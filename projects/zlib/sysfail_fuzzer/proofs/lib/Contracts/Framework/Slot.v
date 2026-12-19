(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Factor Sink.
Import ListNotations.

(* The arena witnesses stay private. The caller supplies the I/O cells
   once, even when the enclosing invariant hides the block list. *)
Definition outside {A : Type} {P : A -> Prop} {B : Prop}
    (piece : forall x, Factor.factor (P x) B) : Factor.factor (exists x, P x) B.
Proof.
  refine {| Factor.rest := exists x, Factor.rest (piece x) |}. split.
  - intros [x H]. destruct (proj1 (Factor.split_iff (piece x)) H) as [R D].
    exact (conj (ex_intro _ x R) D).
  - intros [[x R] D]. exists x. exact (proj2 (Factor.split_iff (piece x)) (conj R D)).
Defined.

Ltac locate :=
  lazymatch goal with
  | |- Factor.factor ?P ?A =>
    first [exact (Factor.here P)
          |lazymatch P with
           | ?L /\ ?R => first [apply (Factor.later R); locate | apply (Factor.earlier L); locate]
           | ex ?W => refine (@outside _ W A _); intro; locate
           end]
  end.

Ltac owned segs p m :=
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    let R := constr:(exists j, rw_cells segs m p [CB 32769 j]) in
    let f := constr:(ltac:(locate) : Factor.factor P R) in
    exact (Factor.pair f (Factor.empty _))
  end.

Ltac known segs p m bs :=
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    let R := constr:(rw_cells segs m p [CB 32769 bs]) in
    let f := constr:(ltac:(Factor.select_fact) : Factor.factor P R) in
    exact (Factor.pair f (Factor.empty _))
  end.
