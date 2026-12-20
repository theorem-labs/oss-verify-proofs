(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.

(* Scalar calls borrow no buffers. Their client can retain any resources
   disjoint from the ABI scratch space. *)
Section Scalar.
Context {S Q R : Type}.
Variable memory : S -> heap.
Variable writes : S -> region.
Variable valid : S -> Prop.
Variable result : S -> R -> heap -> Prop.
Variable args : S -> Q -> Prop.

Definition abi : machine Q R :=
  {| state := S; before := memory; scratch := writes;
     ready := fun s q => valid s /\ args s q;
     borrow := fun _ _ => emp; returns := result |}.

Variable f : Q -> R.
Definition native := forall s q, valid s -> args s q -> exists n, result s (f q) n.

Theorem lift :
  (forall s r n, valid s -> result s r n -> modifies (writes s) (memory s) n) ->
  native -> implements abi f.
Proof.
  intros Frame Run. apply introduce. intros s q [V A] _.
  destruct (Run s q V A) as (n & E).
  exists n. exact (conj E (Frame s _ _ V E)).
Qed.

Theorem lower : implements abi f -> native.
Proof.
  intros Proof s q V A.
  destruct (invoke abi f Proof s q (conj V A) (fun _ _ X => X) I) as (n & E & _).
  now exists n.
Qed.
End Scalar.

Section Client.
Context {Q R : Type} (M : machine Q R) (f : Q -> R).
Theorem call (proof : implements M f) s q F :
  borrow M s q = emp ->
  ready M s q -> apart (scratch M s) (support F) ->
  holds F (before M s) ->
  exists n, returns M s (f q) n /\ holds F n.
Proof.
  intros E Pre Sep H. pose proof (proof s q F Pre) as Run.
  rewrite E in Run. destruct Run as (n & Steps & _ & _ & Post).
  - intros x X [Y|Y]; [contradiction|exact (Sep x X Y)].
  - exact (conj (fun _ X _ => X) (conj I H)).
  - exists n. exact (conj Steps Post).
Qed.
End Client.
