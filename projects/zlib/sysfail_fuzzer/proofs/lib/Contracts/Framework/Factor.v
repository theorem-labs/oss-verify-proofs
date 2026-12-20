(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Lia.

(* Extract resources from an ABI's conjunctions. Both directions are
   required so that changing an entry condition cannot weaken the link. *)
Record factor (P A : Prop) := {
  rest : Prop;
  split_iff : P <-> rest /\ A
}.
Arguments rest {_ _} _.
Arguments split_iff {_ _} _.

Definition here P : factor P P.
Proof. refine {| rest := True |}. tauto. Defined.

Definition earlier {P A} Q (f : factor P A) : factor (Q /\ P) A.
Proof.
  refine {| rest := Q /\ rest f |}.
  pose proof (split_iff f). tauto.
Defined.

Definition later {P A} Q (f : factor P A) : factor (P /\ Q) A.
Proof.
  refine {| rest := rest f /\ Q |}.
  pose proof (split_iff f). tauto.
Defined.

Definition pair {P A B} (f : factor P A) (g : factor (rest f) B) : factor P (A /\ B).
Proof.
  refine {| rest := rest g |}.
  pose proof (split_iff f). pose proof (split_iff g). tauto.
Defined.

Definition empty P : factor P True.
Proof. refine {| rest := P |}. tauto. Defined.

Ltac select_fact :=
  lazymatch goal with
  | |- factor ?P ?A =>
    first [exact (here P)
          |lazymatch P with
           | ?L /\ ?R => first [apply (later R); select_fact | apply (earlier L); select_fact]
           end]
  end.

Definition pure {P A : Prop} (proof : A) : factor P A.
Proof. refine {| rest := P |}. tauto. Defined.

Definition guard {P A B : Prop} (f : factor P A) (yes : rest f -> B) : factor P (B -> A).
Proof.
  refine {| rest := rest f |}.
  pose proof (split_iff f). tauto.
Defined.

Ltac gather :=
  lazymatch goal with
  | |- factor ?P True => exact (empty P)
  | |- factor ?P (?A /\ ?B) =>
    let f := constr:(ltac:(gather) : factor P A) in
    refine (pair f _); cbn [rest earlier later here pair pure empty guard]; gather
  | |- factor ?P ((?x <> ?x) -> _) => apply pure; intros H; exfalso; exact (H eq_refl)
  | |- factor ?P ((?x <> _) -> ?A) =>
    let f := constr:(ltac:(select_fact) : factor P A) in
    refine (guard f _); cbn [rest earlier later here];
    let H := fresh in intro H; repeat match type of H with
                 | _ /\ _ => destruct H as [? H]
                 end; lia
  | _ => select_fact
  end.
