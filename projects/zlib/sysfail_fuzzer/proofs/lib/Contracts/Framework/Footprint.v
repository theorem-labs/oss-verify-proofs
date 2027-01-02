(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.

(* A callee can return a frame rule inside either an existential machine
   trace or an event continuation. A caller picks its assertion afterwards. *)
Definition preserves (writes : region) (m n : heap) :=
  forall F, apart writes (support F) -> holds F m -> holds F n.

Lemma lift W m n : modifies W m n -> preserves W m n.
Proof. intros H F Sep. exact (frame W F m n Sep H). Qed.

Lemma outside W m n : preserves W m n -> modifies W m n.
Proof.
  intro H. exact (H (snapshot (fun x => ~ W x) m)
    (fun _ w away => away w) (fun _ _ => eq_refl)).
Qed.

Definition grows (m n : heap) := forall x, m x <> None -> n x <> None.

Definition areas (a b c : region) : region := fun x => a x \/ b x \/ c x.

Section Three.
Variables (a b c : region) (m n : heap).

Lemma lift3 :
  (forall x, ~ a x -> ~ b x -> ~ c x -> n x = m x) -> preserves (areas a b c) m n.
Proof.
  intro E. apply lift. intros x Away.
  exact (E x (fun A => Away (or_introl A)) (fun B => Away (or_intror (or_introl B)))
    (fun C => Away (or_intror (or_intror C)))).
Qed.

Lemma outside3 :
  preserves (areas a b c) m n -> forall x, ~ a x -> ~ b x -> ~ c x -> n x = m x.
Proof.
  intros H x A B C. apply (outside _ _ _ H). intros [P|[P|P]]; auto.
Qed.
End Three.
