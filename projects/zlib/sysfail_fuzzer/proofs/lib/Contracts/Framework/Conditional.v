(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Resource.

Definition when (test : Prop) (a : assertion) : assertion :=
  {| support := fun x => test /\ support a x;
     holds := fun m => test -> holds a m;
     local := fun m n E H T => local a m n (fun x X => E x (conj T X)) (H T) |}.

Definition require (test : Prop) (r : Resource.resource) :=
  Resource.Build_resource (when test (Resource.payload r)) (when test (Resource.watch r)).

Definition then_split {P A B} (f : factor P A) (g : factor A B) : factor P B.
Proof.
  refine {| rest := rest f /\ rest g |}.
  pose proof (split_iff f). pose proof (split_iff g). tauto.
Defined.

Definition iff_resource {P A B} (e : A <-> B) (f : factor P A) : factor P B.
Proof. refine {| rest := rest f |}. pose proof (split_iff f). tauto. Defined.

Definition under {P A} (Q : Prop) (f : factor P A) : factor (Q -> P) (Q -> A).
Proof.
  refine {| rest := Q -> rest f |}.
  pose proof (split_iff f). tauto.
Defined.

Definition two {P A} (Q R : Prop) (f : factor P A) : factor (Q -> R -> P) (Q /\ R -> A).
Proof.
  refine {| rest := Q -> R -> rest f |}.
  pose proof (split_iff f). tauto.
Defined.

Definition always {P A} (f : factor P A) : factor P (True -> A).
Proof. refine {| rest := rest f |}. pose proof (split_iff f). tauto. Defined.

Definition distribute {P A B Q} (f : factor P (Q -> A /\ B)) :
  factor P ((Q -> A) /\ (Q -> B)).
Proof. refine {| rest := rest f |}. pose proof (split_iff f). tauto. Defined.

Ltac extract tac :=
  apply distribute;
  match goal with
  | |- factor _ (True -> _) => apply always; tac tt
  | |- factor ?P ((?Q /\ ?R) -> _) =>
    lazymatch P with
    | context [Q -> R -> ?T] =>
      let h := constr:(ltac:(select_fact) : factor P (Q -> R -> T)) in
      refine (then_split h (two Q R _)); tac tt
    end
  | |- factor ?P (?Q -> _) =>
    lazymatch P with
    | context [Q -> ?T] =>
      let h := constr:(ltac:(select_fact) : factor P (Q -> T)) in
      refine (then_split h (under Q _)); tac tt
    end
  end.
