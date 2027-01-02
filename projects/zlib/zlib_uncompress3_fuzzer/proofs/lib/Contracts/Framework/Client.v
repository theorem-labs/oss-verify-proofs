(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Import Spatial.
Local Open Scope Z_scope.

(* An instrumented site can keep the shadow of a caller's frame as well
   as the bytes themselves. The allocator supplies the writable view. *)
Record interpretation := {
  kept : Z -> Prop;
  writable : heap -> word -> Prop
}.

(* Preserve the address and read-view projections used by native callers. *)
Abbreviation kept_cell addr segs m n a :=
  (n%function (addr%function a) = m%function (addr%function a) /\
   (wview segs m%function (addr%function a) <> None -> wview segs n%function (addr%function a) <> None)).

Definition cell (W : heap -> word -> Prop) (m n : heap) a :=
  n (Z_to_bv 64 a) = m (Z_to_bv 64 a) /\
  (W m (Z_to_bv 64 a) -> W n (Z_to_bv 64 a)).
Definition contract I (m n : heap) :=
  forall a, 0 <= a < 2^64 -> kept I a -> cell (writable I) m n a.
Definition covers I (x : word) := kept I (bv_unsigned x).

Lemma retain I m n P :
  contract I m n -> (forall x, support P x -> covers I x) ->
  holds P m -> holds P n.
Proof.
  intros H S. apply local. intros x X.
  assert (B : 0 <= bv_unsigned x < 2^64) by exact (bv_unsigned_in_range 64 x).
  pose proof (proj1 (H _ B (S _ X))) as E. now rewrite Z_to_bv_bv_unsigned in E.
Qed.

Lemma read I m n a :
  contract I m n -> 0 <= a < 2^64 -> kept I a ->
  n (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Proof.
  intros H B K.
  apply (retain I m n (snapshot (covers I) m) H (fun _ h => h) (fun _ _ => eq_refl)).
  unfold covers. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  rewrite Z.mod_small; [exact K|exact B].
Qed.

Lemma refl I m : contract I m m.
Proof. intros a _ _. split; [reflexivity|exact (fun h => h)]. Qed.

Lemma trans I m n p : contract I m n -> contract I n p -> contract I m p.
Proof.
  intros H G a B K. split.
  - exact (eq_trans (read _ _ _ _ G B K) (read _ _ _ _ H B K)).
  - intro W. exact (proj2 (G a B K) (proj2 (H a B K) W)).
Qed.

Lemma smaller W A (B : Z -> Prop) m n :
  contract (Build_interpretation A W) m n ->
  (forall a, B a -> A a) -> contract (Build_interpretation B W) m n.
Proof. intros H Sub a Range Owned. exact (H _ Range (Sub a Owned)). Qed.

Section Direct.
Variable W : heap -> word -> Prop.
Variables owned writes : Z -> Prop.
Definition direct := Build_interpretation (fun a => owned a /\ ~ writes a) W.
Definition outside (m n : heap) :=
  forall a, 0 <= a < 2^64 -> owned a -> ~ writes a -> cell W m n a.

Lemma enter {m n} : outside m n -> contract direct m n.
Proof. intros H a R [A B]. exact (H a R A B). Qed.

Lemma leave {m n} : contract direct m n -> outside m n.
Proof. intros H a R A B. exact (H a R (conj A B)). Qed.

Lemma unchanged m n a : outside m n -> 0 <= a < 2^64 -> owned a -> ~ writes a ->
  n (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Proof. intros H R A B. exact (read direct m n a (enter H) R (conj A B)). Qed.
End Direct.

Lemma same W owned writes m :
  outside W owned writes m m.
Proof. apply leave. apply refl. Qed.

Lemma chain W owned writes m n p :
  outside W owned writes m n -> outside W owned writes n p -> outside W owned writes m p.
Proof.
  intros H G. apply leave. eapply trans; apply enter; eassumption.
Qed.

Lemma restrict W owned writes (owned' writes' : Z -> Prop) m n :
  outside W owned writes m n -> (forall a, owned' a -> owned a) ->
  (forall a, writes a -> writes' a) -> outside W owned' writes' m n.
Proof.
  intros H Cov Inc. apply leave. eapply smaller; [exact (enter W owned writes H)|].
  intros a [C N]. split; [exact (Cov a C)|]. exact (fun X => N (Inc _ X)).
Qed.

Lemma union W owned X Y m n p : outside W owned X m n -> outside W owned Y n p ->
  outside W owned (fun a => X a \/ Y a) m p.
Proof.
  intros H G. eapply chain.
  - eapply restrict; [exact H | exact (fun _ h => h) | exact (fun _ h => or_introl h)].
  - eapply restrict; [exact G | exact (fun _ h => h) | exact (fun _ h => or_intror h)].
Qed.
