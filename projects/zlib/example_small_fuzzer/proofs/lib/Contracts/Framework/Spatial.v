(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.

Definition heap := word -> option byte.
Definition region := word -> Prop.
Definition apart (A B : region) := forall x, A x -> B x -> False.
Definition agrees (A : region) (m n : heap) := forall x, A x -> n x = m x.

(* An assertion declares exactly which part of memory a client may use
   to establish it. The locality proof prevents dependencies outside it. *)
Record assertion := {
  support : region;
  holds : heap -> Prop;
  local : forall m n, agrees support m n -> holds m -> holds n
}.

Definition emp : assertion :=
  {| support := fun _ => False; holds := fun _ => True;
     local := fun _ _ _ _ => I |}.

Definition star (P Q : assertion) : assertion.
Proof.
  refine {| support := fun x => support P x \/ support Q x;
            holds := fun m => apart (support P) (support Q) /\ holds P m /\ holds Q m |}.
  intros m n H (D & A & B). split; [exact D|]. split.
  - exact (local P m n (fun x h => H x (or_introl h)) A).
  - exact (local Q m n (fun x h => H x (or_intror h)) B).
Defined.

Definition snapshot (A : region) (m : heap) : assertion.
Proof.
  refine {| support := A; holds := agrees A m |}.
  intros n p E H x X. exact (eq_trans (E x X) (H x X)).
Defined.

Definition modifies (W : region) (m n : heap) :=
  forall x, ~ W x -> n x = m x.

Lemma frame W P m n :
  apart W (support P) -> modifies W m n -> holds P m -> holds P n.
Proof.
  intros D M. apply local. intros x H. apply M. exact (fun w => D x w H).
Qed.

(* The return relation includes finite execution and the ABI guarantees.
   A successful call returns ownership of its input and the caller's frame. *)
Record machine (Q R : Type) := {
  state : Type;
  before : state -> heap;
  scratch : state -> region;
  ready : state -> Q -> Prop;
  borrow : state -> Q -> assertion;
  returns : state -> R -> heap -> Prop
}.
Arguments state {_ _} _.
Arguments before {_ _} _ _.
Arguments scratch {_ _} _ _.
Arguments ready {_ _} _ _ _.
Arguments borrow {_ _} _ _ _.
Arguments returns {_ _} _ _ _ _.

Section Contract.
Context {Q R : Type} (M : machine Q R) (f : Q -> R).

Definition implements :=
  forall s q F,
    ready M s q ->
    apart (scratch M s) (support (star (borrow M s q) F)) ->
    holds (star (borrow M s q) F) (before M s) ->
    exists n, returns M s (f q) n /\ holds (star (borrow M s q) F) n.

Lemma introduce :
  (forall s q, ready M s q -> holds (borrow M s q) (before M s) ->
    exists n, returns M s (f q) n /\ modifies (scratch M s) (before M s) n) ->
  implements.
Proof.
  intros step s q F H D A.
  destruct (step s q H (proj1 (proj2 A))) as (n & E & W).
  exists n. split; [exact E|exact (frame _ _ _ _ D W A)].
Qed.

Lemma invoke :
  implements -> forall s q, ready M s q ->
  apart (scratch M s) (support (borrow M s q)) ->
  holds (borrow M s q) (before M s) ->
  exists n, returns M s (f q) n /\ holds (borrow M s q) n.
Proof.
  intros C s q H D A.
  destruct (C s q emp H) as (n & E & _ & B & _).
  - intros x W [X|X]; [exact (D x W X)|contradiction].
  - split; [intros x _ X; contradiction|exact (conj A I)].
  - exists n. auto.
Qed.
End Contract.
