(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial Resource.

Section Reader.
Context {S Q R : Type}.
Variable memory : S -> heap.
Variable writes : S -> region.
Variable setup : S -> Q -> Prop.
Variable input : S -> Q -> resource.
Variable result : S -> R -> heap -> Prop.

Definition machine : Spatial.machine Q R :=
  {| state := S; before := memory; scratch := writes; ready := setup;
     borrow := fun s q => footprint (input s q);
     returns := fun s r n => result s r n /\ modifies (writes s) (memory s) n |}.

Variable model : Q -> R.

Lemma lift :
  (forall s q, setup s q -> holds (footprint (input s q)) (memory s) ->
    exists n, result s (model q) n /\ modifies (writes s) (memory s) n) ->
  implements machine model.
Proof.
  intros run. apply introduce. intros s q H B.
  destruct (run s q H B) as (n & E & W). exists n. exact (conj (conj E W) W).
Qed.

(* The frame can use the same read-only metadata as the argument. *)
Lemma call (proof : implements machine model) s q F :
  setup s q ->
  apart (writes s) (support (footprint (input s q))) ->
  apart (writes s) (support (footprint F)) ->
  holds (footprint (sep (input s q) F)) (memory s) ->
  exists n, result s (model q) n /\ modifies (writes s) (memory s) n /\ holds (footprint (sep (input s q) F)) n.
Proof.
  intros H D Dis Live. apply combine in Live. destruct Live as (Sep & Arg & Frame).
  destruct (invoke machine model proof s q H D Arg) as (n & [Run W] & Arg').
  exists n. split; [exact Run|]. split; [exact W|]. apply combine.
  exact (conj Sep (conj Arg' (preserve _ _ _ _ Dis W Frame))).
Qed.

Lemma run (proof : implements machine model) s q :
  setup s q ->
  apart (writes s) (support (footprint (input s q))) ->
  holds (footprint (input s q)) (memory s) ->
  exists n, result s (model q) n /\ modifies (writes s) (memory s) n /\
    holds (footprint (input s q)) n.
Proof.
  intros H D B.
  destruct (call proof s q (own emp) H D) as (n & Run & W & Both).
  - intros x _ [X|X]; contradiction.
  - apply combine. split; [intros x _ X; contradiction|exact (conj B (conj I I))].
  - apply combine in Both. exists n. exact (conj Run (conj W (proj1 (proj2 Both)))).
Qed.
End Reader.
