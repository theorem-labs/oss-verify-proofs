(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueFuel — the glue's fuel lemmas (          ,           ; G7's first part).  Depends on RtLoop only.
    Every function of the C-loop model is monotone in its fuel: more fuel never changes an answer that is not
    [RNoFuel].  Stated with [rle a b] ("a is RNoFuel or a = b"). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
Import ListNotations.
Local Open Scope Z_scope.

Definition rle {A : Type} (a b : rres A) : Prop := a = RNoFuel \/ a = b.

Lemma rle_refl : forall {A} (a : rres A), rle a a.
Proof. intros; right; reflexivity. Qed.

Lemma rle_nofuel : forall {A} (b : rres A), rle RNoFuel b.
Proof. intros; left; reflexivity. Qed.

Lemma rbind_rle : forall {A B} (m1 m2 : rres A) (k1 k2 : A -> rres B),
  rle m1 m2 -> (forall a, rle (k1 a) (k2 a)) -> rle (rbind m1 k1) (rbind m2 k2).
Proof.
  intros A B m1 m2 k1 k2 [H|H] Hk.
  - subst. left. reflexivity.
  - subst. destruct m2 as [a|x|]; cbn; [apply Hk | right; reflexivity | left; reflexivity].
Qed.

Lemma rle_ok : forall {A} (a b : rres A), rle a b -> a <> RNoFuel -> b = a.
Proof. intros A a b [H|H] Hn; [contradiction | symmetry; exact H]. Qed.

(** one step of a monotonicity proof: same shapes on both sides *)
Ltac rle_go :=
  repeat match goal with
  | |- rle ?a ?a => apply rle_refl
  | |- rle RNoFuel _ => apply rle_nofuel
  | |- rle (rbind _ _) (rbind _ _) => apply rbind_rle; [| intro]
  | |- rle (if ?b then _ else _) (if ?b then _ else _) => destruct b
  | |- rle (match ?e with _ => _ end) (match ?e with _ => _ end) => destruct e
  | |- rle (let '(_, _) := ?e in _) (let '(_, _) := ?e in _) => destruct e
  end.

Section Mono.
Variable zo : zops.
Variable pl : rt_plan.
Variable fs : rt_fs.

Lemma expect_file_mono : forall n m r q, (n <= m)%nat -> rle (expect_file zo fs n r q) (expect_file zo fs m r q).
Proof.
  induction n as [|n IH]; intros m r q Hle; [apply rle_nofuel|].
  destruct m as [|m]; [lia|]. cbn [expect_file]. rle_go; apply IH; lia.
Qed.

Lemma expect_mono : forall n m r q, (n <= m)%nat -> rle (expect zo fs n r q) (expect zo fs m r q).
Proof.
  intros n m r q Hle. unfold expect. rle_go. apply expect_file_mono; exact Hle.
Qed.

Lemma inflate_call_mono : forall n m r, (n <= m)%nat ->
  rle (inflate_call zo pl fs n r) (inflate_call zo pl fs m r).
Proof.
  intros n m r Hle. unfold inflate_call. rle_go. apply expect_mono; exact Hle.
Qed.

Lemma inflate_feed_mono : forall n m r rest st last, (n <= m)%nat ->
  rle (inflate_feed zo pl fs n r rest st last) (inflate_feed zo pl fs m r rest st last).
Proof.
  induction n as [|n IH]; intros m r rest st last Hle; [apply rle_nofuel|].
  destruct m as [|m]; [lia|]. cbn [inflate_feed].
  rle_go; first [apply inflate_call_mono; lia | apply IH; lia].
Qed.

Lemma inflate_drain_mono : forall n m r st, (n <= m)%nat ->
  rle (inflate_drain zo pl fs n r st) (inflate_drain zo pl fs m r st).
Proof.
  induction n as [|n IH]; intros m r st Hle; [apply rle_nofuel|].
  destruct m as [|m]; [lia|]. cbn [inflate_drain].
  rle_go; first [apply inflate_call_mono; lia | apply IH; lia].
Qed.

Lemma dloop_mono : forall n m r fl room st, (n <= m)%nat ->
  rle (dloop zo pl fs n r fl room st) (dloop zo pl fs m r fl room st).
Proof.
  induction n as [|n IH]; intros m r fl room st Hle; [apply rle_nofuel|].
  destruct m as [|m]; [lia|]. cbn [dloop].
  rle_go; first [apply inflate_feed_mono; lia | apply IH; lia].
Qed.

Lemma deflate_step_mono : forall n m r p fl room, (n <= m)%nat ->
  rle (deflate_step zo pl fs n r p fl room) (deflate_step zo pl fs m r p fl room).
Proof.
  intros n m r p fl room Hle. unfold deflate_step.
  rle_go; first [apply dloop_mono; lia | apply inflate_drain_mono; lia].
Qed.

Lemma mem_loop_mono : forall n m r data off dk fin, (n <= m)%nat ->
  rle (mem_loop zo pl fs n r data off dk fin) (mem_loop zo pl fs m r data off dk fin).
Proof.
  induction n as [|n IH]; intros m r data off dk fin Hle; [apply rle_nofuel|].
  destruct m as [|m]; [lia|]. cbn [mem_loop].
  rle_go; first [apply deflate_step_mono; lia | apply IH; lia].
Qed.

Lemma stream_mem_mono : forall n m data tr, (n <= m)%nat ->
  rle (stream_mem zo pl fs n data tr) (stream_mem zo pl fs m data tr).
Proof.
  intros n m data tr Hle. unfold stream_mem.
  rle_go; first [apply mem_loop_mono; lia | apply deflate_step_mono; lia].
Qed.

Lemma file_loop_mono : forall n m r off1 total dk, (n <= m)%nat ->
  rle (file_loop zo pl fs n r off1 total dk) (file_loop zo pl fs m r off1 total dk).
Proof.
  induction n as [|n IH]; intros m r off1 total dk Hle; [apply rle_nofuel|].
  destruct m as [|m]; [lia|]. cbn [file_loop].
  rle_go; first [apply deflate_step_mono; lia | apply IH; lia].
Qed.

Lemma stream_file_mono : forall n m name tr, (n <= m)%nat ->
  rle (stream_file zo pl fs n name tr) (stream_file zo pl fs m name tr).
Proof.
  intros n m name tr Hle. unfold stream_file.
  rle_go; apply file_loop_mono; lia.
Qed.

End Mono.

Lemma rtl_entry_mono : forall zo fs n m inp, (n <= m)%nat -> rle (rtl_entry zo fs n inp) (rtl_entry zo fs m inp).
Proof.
  intros zo fs n m inp Hle. unfold rtl_entry.
  rle_go; first [apply stream_file_mono; lia | apply stream_mem_mono; lia].
Qed.

(** the form the glue uses: an answer that is not RNoFuel stays with more fuel *)
Lemma rtl_entry_more : forall zo fs n m inp tr, (n <= m)%nat -> rtl_entry zo fs n inp = ROk tr ->
  rtl_entry zo fs m inp = ROk tr.
Proof.
  intros zo fs n m inp tr Hle H. pose proof (rtl_entry_mono zo fs n m inp Hle) as [E|E]; rewrite H in E;
    [discriminate | symmetry; exact E].
Qed.
