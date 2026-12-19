(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
Local Open Scope Z_scope.

(* Some callers receive the result as arguments to their continuation.
   Others recover a conjunction from a returned machine state. *)
Inductive form := ArgumentsOfCall | Returned.
Definition fact k (P Q : Prop) :=
  match k with ArgumentsOfCall => P -> Q | Returned => P /\ Q end.
Definition bounds k (P Q K : Prop) :=
  match k with ArgumentsOfCall => P -> Q -> K | Returned => (P /\ Q) /\ K end.

Definition table_status (rc : Z) := rc = 0 \/ rc = 1 \/ rc = -1.

Section Fast.
Variables n size cin cout bits cin' cout' hold' bits' : Z.
Variable mode : Prop.

(* Each invocation spends input bits or fills output space. A partially
   filled byte still counts towards the available input. *)
Definition progress k K :=
  bounds k (0 <= cin') (cin' <= n) (
  bounds k (cout <= cout') (cout' <= size) (
  bounds k (0 <= bits') (bits' <= 7) (
  bounds k (0 <= hold') (hold' < 2 ^ bits') (
  fact k (bits' <= 8 * cin') (
  fact k (8 * (n - cin') + bits' + (size - cout') < 8 * (n - cin) + bits + (size - cout)) (
  fact k (8 * (n - cin') + bits' <= 8 * (n - cin) + bits) (
  fact k mode K))))))).

Definition result := progress Returned True.

Lemma receive K : progress Returned K -> result /\ K.
Proof.
  intros (A & B & C & D & E & F & G & H & P).
  exact (conj (conj A (conj B (conj C (conj D (conj E (conj F (conj G (conj H I)))))))) P).
Qed.

Lemma resume K : progress ArgumentsOfCall K <-> (result -> K).
Proof.
  split.
  - intros F ([A B] & [C D] & [E G] & [H J] & L & P & Q & R & _).
    exact (F A B C D E G H J L P Q R).
  - intros F A B C D E G H J L P Q R. apply F.
    exact (conj (conj A B) (conj (conj C D) (conj (conj E G) (conj (conj H J)
      (conj L (conj P (conj Q (conj R I)))))))).
Qed.

Lemma advances : result ->
  8 * (n - cin') + bits' < 8 * (n - cin) + bits \/ cout < cout'.
Proof. intros (_ & _ & _ & _ & _ & H & _). lia. Qed.
End Fast.
