(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Framework Require Protected.
Local Open Scope Z_scope.

Section Intervals.
Variable outside : list (Z * Z) -> Z -> Prop.
Variable writable : heap -> word -> Prop.

(* This part of a gzip handle may be below the stack pointer. The
   caller retains the intervals themselves, independent of its stack. *)
Definition inside K a := ~ outside K a.

Definition keeps K (m n : heap) :=
  forall x : word, inside K (bv_unsigned x) ->
    n x = m x /\ (writable m x -> writable n x).

Definition post {A S V : Type} K m n
    (result : A -> S -> heap -> V -> Prop) (r : A) (s : S) (v : V) :=
  keeps K m n /\ result r s n v.

Theorem frame K m n : keeps K m n -> Protected.rule (inside K) m n.
Proof. intro H. apply Protected.lift. intros x D. exact (proj1 (H x D)). Qed.

Theorem invoke {A S V} K m n (result : A -> S -> heap -> V -> Prop) r s v P :
  post K m n result r s v ->
  (forall x, support P x -> inside K (bv_unsigned x)) ->
  holds P m -> holds P n /\ result r s n v.
Proof. intros [E R] Cover H. exact (conj (frame K m n E P Cover H) R). Qed.

Lemma refl K m : keeps K m m.
Proof. intros x _. split; [reflexivity|exact (fun h => h)]. Qed.

Lemma trans K m n p : keeps K m n -> keeps K n p -> keeps K m p.
Proof.
  intros F G x D. split.
  - apply (Protected.lower (A:=inside K)).
    + intros P S H. exact (frame K n p G P S (frame K m n F P S H)).
    + exact D.
  - intro W. exact (proj2 (G x D) (proj2 (F x D) W)).
Qed.

Lemma restrict K L m n : keeps K m n ->
  (forall a, inside L a -> inside K a) -> keeps L m n.
Proof.
  intros F Cover x D. split.
  - exact (Protected.lower (frame K m n F) x (Cover _ D)).
  - exact (proj2 (F x (Cover _ D))).
Qed.

Lemma from_writes W K m n :
  Protected.keeps (outside W) m n ->
  (forall x, writable m x -> writable n x) ->
  (forall a, inside K a -> outside W a) -> keeps K m n.
Proof.
  intros E V D x H. split.
  - exact (Protected.restrict (outside W) (inside K) m n D E x H).
  - exact (V x).
Qed.

Lemma range K m n lo len :
  keeps K m n -> (forall a, lo <= a < lo + len -> inside K a) ->
  forall x : word, lo <= bv_unsigned x < lo + len -> n x = m x.
Proof. intros H C x D. exact (Protected.lower (frame K m n H) x (C _ D)). Qed.
End Intervals.
