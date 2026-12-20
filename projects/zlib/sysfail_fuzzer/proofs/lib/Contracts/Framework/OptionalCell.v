(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Channel Cells32 Factor Granular Resource Conditional.
Import ListNotations.
Open Scope Z_scope.

Definition slot (ss : list Segment) (p : Z) : assertion.
Proof.
  refine {| support := Channel.span p 4;
            holds := fun m => exists w, rw_cells ss m p [C4 w] |}.
  intros m n H [w V]. exists w. exact (local (Cells32.at32 ss p w) _ _ H V).
Defined.

Definition checked (ss : list Segment) (p : Z) : assertion.
Proof.
  pose (G := Granular.block ss True p 4).
  refine {| support := support G; holds := fun m => shz ss m p 4 |}.
  intros m n H V. exact (proj1 (local G _ _ H (fun _ => conj V I) eq_refl)).
Defined.

Definition supplied ss p monitor :=
  Conditional.require (p <> 0) (Resource.Build_resource (slot ss p) monitor).

Definition stored ss p (v : option Z) :=
  match v with
  | Some z => Conditional.when (p <> 0) (Cells32.at32 ss p (Z_to_bv 64 z))
  | None => emp
  end.

Lemma contained ss p watch v x :
  support (stored ss p v) x -> support (Resource.payload (supplied ss p watch)) x.
Proof. destruct v; [exact (fun h => h)|contradiction]. Qed.

Definition nullable {P A B : Prop} p (f : Factor.factor P (A /\ B)) :
    Factor.factor (p = 0 \/ P) ((p <> 0 -> A) /\ (p <> 0 -> B)).
Proof.
  refine {| Factor.rest := p <> 0 -> Factor.rest f |}.
  split.
  - intros [E|H].
    + repeat split; intros N; contradiction.
    + destruct (proj1 (Factor.split_iff f) H) as (R & a & b).
      exact (conj (fun _ => R) (conj (fun _ => a) (fun _ => b))).
  - intros [R [a b]]. destruct (Z.eq_dec p 0) as [E|N]; [left; exact E|].
    right. apply (proj2 (Factor.split_iff f)). exact (conj (R N) (conj (a N) (b N))).
Defined.

Ltac decompose p atoms meta :=
  let K := constr:(atoms /\ meta) in
  lazymatch goal with
  | |- Factor.factor ?P _ =>
    match P with
    | context [p = 0 \/ ?C] =>
      let h := constr:(ltac:(Factor.select_fact) : Factor.factor P (p = 0 \/ C)) in
      let f := constr:(ltac:(Factor.gather) : Factor.factor C K) in
      exact (Conditional.then_split h (OptionalCell.nullable p f))
    end
  end.

Ltac extract ss m p meta :=
  decompose p (exists w, rw_cells ss m p [C4 w]) meta.
