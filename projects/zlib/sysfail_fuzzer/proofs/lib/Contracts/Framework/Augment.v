(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Hooked Factor Resource.

Section Extra.
Context {A P : Type} (base : @Ports.layout A P).
Let M := Ports.machine base.
Let E := Ports.resources base.
Variable extra : Hooked.context M -> Resource.resource.
Definition input s :=
  Resource.sep (Ports.supply M E s) (extra s).

Definition ready s :=
  apart (support (Resource.payload (Ports.supply M E s))) (support (Resource.payload (extra s))) /\
  holds (Resource.footprint (extra s)) (Hooked.memory M s).

Hypothesis available : forall s, Hooked.valid M s -> ready s.

(* Keep the original residual. The new input must be derivable and
   disjoint, so binding it cannot strengthen a native precondition. *)
Definition combined s :
  Factor.factor (Hooked.valid M s) (holds (Resource.footprint (input s)) (Hooked.memory M s)).
Proof.
  pose (f := Ports.requirements M E s).
  refine {| Factor.rest := Factor.rest f |}. split.
  - intro H. destruct (proj1 (Factor.split_iff f) H) as [Rest Own].
    destruct (available s H) as [Dis Live].
    exact (conj Rest (proj2 (Resource.combine _ _ _) (conj Dis (conj Own Live)))).
  - intros [Rest Own]. apply (proj2 (Factor.split_iff f)).
    exact (conj Rest (proj1 (proj2 (proj1 (Resource.combine _ _ _) Own)))).
Defined.

Definition ports : @Ports.layout A P :=
  Ports.bind M
    {| Ports.supply := input;
       Ports.receive := Ports.receive M E;
       Ports.requirements := combined;
       Ports.guarantee := Ports.guarantee M E;
       Ports.included := fun s r x H => or_introl (Ports.included M E s r x H) |}.
End Extra.
