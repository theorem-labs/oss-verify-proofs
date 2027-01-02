(* SPDX-License-Identifier: MIT *)
(* Frames preserve both observed bytes and access rights. The observation and
   address domain are explicit, so wrapped machine addresses need no unbounded
   integer-address promise. No execution claim is made by a frame alone. *)
From Stdlib Require Import Classes.RelationClasses.
Set Implicit Arguments.
Section Frames.
Context {State Address Value : Type}.
Variable read : State -> Address -> Value.
Variable writable : State -> Address -> Prop.

Definition same_outside (footprint : Address -> Prop) (before after : State) : Prop :=
  forall a, ~ footprint a ->
    read after a = read before a /\ (writable before a <-> writable after a).

Definition frame_on (domain footprint : Address -> Prop) (before after : State) : Prop :=
  forall a, domain a -> ~ footprint a ->
    read after a = read before a /\ (writable before a <-> writable after a).

Lemma same_outside_refl fp s : same_outside fp s s.
Proof. intros a H. split; reflexivity. Qed.

Lemma same_outside_sym fp before after :
  same_outside fp before after -> same_outside fp after before.
Proof. intros H a HA. destruct (H a HA) as [HR HW]. split; symmetry; assumption. Qed.

Theorem same_outside_trans fp first middle last :
  same_outside fp first middle -> same_outside fp middle last -> same_outside fp first last.
Proof.
  intros H1 H2 a HA. destruct (H1 a HA) as [R1 W1], (H2 a HA) as [R2 W2].
  split; [rewrite R2; exact R1|]. split; intro H; [apply W2, W1, H|apply W1, W2, H].
Qed.

Lemma same_outside_weaken fp larger before after :
  (forall a, fp a -> larger a) -> same_outside fp before after -> same_outside larger before after.
Proof. intros HI H a HA. apply H. intro HF. apply HA, HI, HF. Qed.

Theorem same_outside_union fp fq first middle last :
  same_outside fp first middle -> same_outside fq middle last ->
  same_outside (fun a => fp a \/ fq a) first last.
Proof.
  intros H1 H2. eapply same_outside_trans.
  - eapply same_outside_weaken; [intros a H; left; exact H|exact H1].
  - eapply same_outside_weaken; [intros a H; right; exact H|exact H2].
Qed.

Lemma same_outside_on domain fp before after :
  same_outside fp before after -> frame_on domain fp before after.
Proof. intros H a HD HF. apply H, HF. Qed.

Theorem frame_on_union domain fp fq first middle last :
  frame_on domain fp first middle -> frame_on domain fq middle last ->
  frame_on domain (fun a => fp a \/ fq a) first last.
Proof.
  intros H1 H2 a HD HF.
  destruct (H1 a HD (fun H => HF (or_introl H))) as [R1 W1].
  destruct (H2 a HD (fun H => HF (or_intror H))) as [R2 W2].
  split; [rewrite R2; exact R1|]. split; intro H; [apply W2, W1, H|apply W1, W2, H].
Qed.
End Frames.
