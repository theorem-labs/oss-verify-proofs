(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Protected.
Local Open Scope Z_scope.

(* The two-interval interface takes upper bounds. The list interface
   takes lengths and supplies its own predicate for the complement. *)
Definition outside lo hi a := ~ (lo <= a < hi).

Definition two (m n : heap) a b c d :=
  forall x : word, ~ (a <= bv_unsigned x < b) -> ~ (c <= bv_unsigned x < d) ->
    n x = m x.

Definition complement a b c d x := outside a b x /\ outside c d x.

Lemma lift m n a b c d : two m n a b c d ->
  Protected.rule (complement a b c d) m n.
Proof.
  intro H. apply Protected.lift. intros x [X Y]. exact (H x X Y).
Qed.

Lemma lower m n a b c d : Protected.rule (complement a b c d) m n ->
  two m n a b c d.
Proof. intros H x X Y. exact (Protected.lower H x (conj X Y)). Qed.

Section Access.
Variable write : heap -> Z -> Z -> Prop.

Definition retained m n (kept : Prop) :=
  kept /\ forall a len, write m a len -> write n a len.

Definition pair m n a b c d := retained m n (two m n a b c d).
Definition many m n A := retained m n (Protected.keeps A m n).

Lemma same m a b c d : two m m a b c d.
Proof. intros x _ _. reflexivity. Qed.

Lemma trans_pair m n p a b c d :
  pair m n a b c d -> pair n p a b c d -> pair m p a b c d.
Proof.
  intros [K W] [K' W']. split.
  - apply lower. intros F S H. exact (lift n p a b c d K' F S (lift m n a b c d K F S H)).
  - intros u len P. exact (W' u len (W u len P)).
Qed.

Lemma trans_many m n p A : many m n A -> many n p A -> many m p A.
Proof.
  intros [K W] [K' W']. split.
  - exact (Protected.chain A m n p K K').
  - intros u len P. exact (W' u len (W u len P)).
Qed.
End Access.
