(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGluePlan — the decoded plan's steps are in range (          ,           ; part of G2).
    Every deflate step and inflate step [plan_decode] makes has a piece size and a room of 1..65536 and a flush from the
    harness's sets; [dstep] / [istep] always pick one of them. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtGlueIface.
Import ListNotations.
Local Open Scope Z_scope.

Definition step_ok (fls : list Z) (s : rt_step) : Prop :=
  1 <= st_in s <= RT_PIECE_MAX /\ 1 <= st_out s <= RT_PIECE_MAX /\ In (st_flush s) fls.

Definition dfls : list Z := [RZ_NO_FLUSH; RZ_PARTIAL_FLUSH; RZ_SYNC_FLUSH; RZ_FULL_FLUSH; RZ_BLOCK].
Definition ifls : list Z := [RZ_NO_FLUSH; RZ_SYNC_FLUSH; RZ_BLOCK; RZ_TREES; RZ_FINISH].

Lemma piece_of_range : forall c, 1 <= fst (piece_of c RT_PIECE_MAX) <= RT_PIECE_MAX.
Proof.
  intros c. unfold piece_of. destruct (rd8 c) as [s c1]. destruct (rd16 c1) as [v c2]. cbn [fst].
  unfold RT_PIECE_MAX. pose proof (Z.mod_pos_bound (1 + Z.shiftr v (s mod 17) - 1) 65536 ltac:(lia)). lia.
Qed.

Lemma nth_mod_in : forall {A} (l : list A) d k n, (1 <= n <= length l)%nat -> In (nth (Nat.modulo k n) l d) l.
Proof.
  intros A l d k n Hn. apply nth_In. pose proof (Nat.mod_upper_bound k n ltac:(lia)). lia.
Qed.

(** the same for istep's index, which wraps at 2^64 like the C's unsigned long *)
Lemma nth_zmod_in : forall {A} (l : list A) d (k n : nat), (1 <= n <= length l)%nat ->
  In (nth (Z.to_nat ((Z.of_nat k mod 2 ^ 64) mod Z.of_nat n)) l d) l.
Proof.
  intros A l d k n Hn. apply nth_In. pose proof (Z.mod_pos_bound (Z.of_nat k mod 2 ^ 64) (Z.of_nat n) ltac:(lia)).
  lia.
Qed.

Lemma dflush_in : forall b, In (dflush_of b) dfls.
Proof.
  intros b. unfold dflush_of, dfls. pose proof (Z.mod_pos_bound b 5 ltac:(lia)) as H.
  assert (Hc : b mod 5 = 0 \/ b mod 5 = 1 \/ b mod 5 = 2 \/ b mod 5 = 3 \/ b mod 5 = 4) by lia.
  destruct Hc as [E|[E|[E|[E|E]]]]; rewrite E; cbn; tauto.
Qed.

Lemma iflush_in : forall b, In (iflush_of b) ifls.
Proof.
  intros b. unfold iflush_of, ifls. pose proof (Z.mod_pos_bound b 5 ltac:(lia)) as H.
  assert (Hc : b mod 5 = 0 \/ b mod 5 = 1 \/ b mod 5 = 2 \/ b mod 5 = 3 \/ b mod 5 = 4) by lia.
  destruct Hc as [E|[E|[E|[E|E]]]]; rewrite E; cbn; tauto.
Qed.

Lemma steps_of_ok : forall n fl fls c, (forall b, In (fl b) fls) ->
  length (fst (steps_of n fl c)) = n /\ Forall (step_ok fls) (fst (steps_of n fl c)).
Proof.
  induction n as [|n IH]; intros fl fls c Hfl; cbn [steps_of].
  - split; [reflexivity | constructor].
  - destruct (piece_of c RT_PIECE_MAX) as [i c1] eqn:E1. destruct (piece_of c1 RT_PIECE_MAX) as [o c2] eqn:E2.
    destruct (rd8 c2) as [b c3]. destruct (steps_of n fl c3) as [rest c4] eqn:E4.
    pose proof (piece_of_range c) as Ri. rewrite E1 in Ri. pose proof (piece_of_range c1) as Ro. rewrite E2 in Ro.
    destruct (IH fl fls c3 Hfl) as [Hl Hf]. rewrite E4 in Hl, Hf. cbn [fst] in *.
    split; [cbn; rewrite Hl; reflexivity|]. constructor; [|exact Hf].
    split; [exact Ri|]. split; [exact Ro|]. apply Hfl.
Qed.

Definition plan_ok (pl : rt_plan) : Prop :=
  (forall k, step_ok dfls (dstep pl k)) /\ (forall k, step_ok ifls (istep pl k)).

Theorem plan_decode_ok : forall c, plan_ok (fst (plan_decode c)).
Proof.
  intros c. unfold plan_decode.
  destruct (settings_decode c) as [s c1]. destruct (rd8 c1) as [m c2]. destruct (rd8 c2) as [bd c3].
  destruct (steps_of RT_STEPS dflush_of c3) as [dsteps c4] eqn:Ed. destruct (rd8 c4) as [bi c5].
  destruct (steps_of RT_STEPS iflush_of c5) as [isteps c6] eqn:Ei. cbn [fst].
  destruct (steps_of_ok RT_STEPS dflush_of dfls c3 dflush_in) as [Hdl Hdf]. rewrite Ed in Hdl, Hdf.
  destruct (steps_of_ok RT_STEPS iflush_of ifls c5 iflush_in) as [Hil Hif]. rewrite Ei in Hil, Hif.
  cbn [fst] in *. split; intros k.
  - unfold dstep. cbn [p_nd p_d]. rewrite Forall_forall in Hdf. apply Hdf. apply nth_mod_in.
    unfold RT_STEPS in Hdl. rewrite Hdl. pose proof (Z.mod_pos_bound bd 8 ltac:(lia)). lia.
  - unfold istep. cbn [p_ni p_i]. rewrite Forall_forall in Hif. apply Hif. apply nth_zmod_in.
    unfold RT_STEPS in Hil. rewrite Hil. pose proof (Z.mod_pos_bound bi 8 ltac:(lia)). lia.
Qed.

(** The decoders only take bytes off the front: what is left is a suffix of the input. *)
Definition suf (c' c : list Z) : Prop := exists pre, c = pre ++ c'.

Lemma suf_refl : forall c, suf c c.
Proof. intros c. exists []. reflexivity. Qed.

Lemma suf_trans : forall a b c, suf a b -> suf b c -> suf a c.
Proof. intros a b c [p1 E1] [p2 E2]. exists (p2 ++ p1). rewrite E2, E1, app_assoc. reflexivity. Qed.

Lemma rd8_suf : forall c, suf (snd (rd8 c)) c.
Proof. intros [|b r]; [exists []; reflexivity | exists [b]; reflexivity]. Qed.

Lemma rd16_suf : forall c, suf (snd (rd16 c)) c.
Proof.
  intros c. unfold rd16. destruct (rd8 c) as [lo c1] eqn:E1. destruct (rd8 c1) as [hi c2] eqn:E2. cbn [snd].
  apply (suf_trans _ c1); [pose proof (rd8_suf c1) as H; rewrite E2 in H; exact H|].
  pose proof (rd8_suf c) as H; rewrite E1 in H; exact H.
Qed.

Lemma piece_of_suf : forall c m, suf (snd (piece_of c m)) c.
Proof.
  intros c m. unfold piece_of. destruct (rd8 c) as [s c1] eqn:E1. destruct (rd16 c1) as [v c2] eqn:E2. cbn [snd].
  apply (suf_trans _ c1); [pose proof (rd16_suf c1) as H; rewrite E2 in H; exact H|].
  pose proof (rd8_suf c) as H; rewrite E1 in H; exact H.
Qed.

Lemma steps_of_suf : forall n fl c, suf (snd (steps_of n fl c)) c.
Proof.
  induction n as [|n IH]; intros fl c; cbn [steps_of]; [apply suf_refl|].
  destruct (piece_of c RT_PIECE_MAX) as [i c1] eqn:E1. destruct (piece_of c1 RT_PIECE_MAX) as [o c2] eqn:E2.
  destruct (rd8 c2) as [b c3] eqn:E3. destruct (steps_of n fl c3) as [rest c4] eqn:E4. cbn [snd].
  apply (suf_trans _ c3); [pose proof (IH fl c3) as H; rewrite E4 in H; exact H|].
  apply (suf_trans _ c2); [pose proof (rd8_suf c2) as H; rewrite E3 in H; exact H|].
  apply (suf_trans _ c1); [pose proof (piece_of_suf c1 RT_PIECE_MAX) as H; rewrite E2 in H; exact H|].
  pose proof (piece_of_suf c RT_PIECE_MAX) as H; rewrite E1 in H; exact H.
Qed.

Lemma settings_decode_suf : forall c, suf (snd (settings_decode c)) c.
Proof.
  intros c. unfold settings_decode.
  destruct (rd8 c) as [b0 c0] eqn:E0. destruct (rd8 c0) as [b1 c1] eqn:E1. destruct (rd8 c1) as [b2 c2] eqn:E2.
  destruct (rd8 c2) as [b3 c3] eqn:E3. destruct (rd8 c3) as [b4 c4] eqn:E4. destruct (rd8 c4) as [b5 c5] eqn:E5.
  cbn [snd].
  apply (suf_trans _ c4); [pose proof (rd8_suf c4) as H; rewrite E5 in H; exact H|].
  apply (suf_trans _ c3); [pose proof (rd8_suf c3) as H; rewrite E4 in H; exact H|].
  apply (suf_trans _ c2); [pose proof (rd8_suf c2) as H; rewrite E3 in H; exact H|].
  apply (suf_trans _ c1); [pose proof (rd8_suf c1) as H; rewrite E2 in H; exact H|].
  apply (suf_trans _ c0); [pose proof (rd8_suf c0) as H; rewrite E1 in H; exact H|].
  pose proof (rd8_suf c) as H; rewrite E0 in H; exact H.
Qed.

Lemma plan_decode_suffix : forall c, suf (snd (plan_decode c)) c.
Proof.
  intros c. unfold plan_decode.
  destruct (settings_decode c) as [s c1] eqn:E1. destruct (rd8 c1) as [m c2] eqn:E2. destruct (rd8 c2) as [bd c3] eqn:E3.
  destruct (steps_of RT_STEPS dflush_of c3) as [ds c4] eqn:E4. destruct (rd8 c4) as [bi c5] eqn:E5.
  destruct (steps_of RT_STEPS iflush_of c5) as [is c6] eqn:E6. cbn [snd].
  apply (suf_trans _ c5); [pose proof (steps_of_suf RT_STEPS iflush_of c5) as H; rewrite E6 in H; exact H|].
  apply (suf_trans _ c4); [pose proof (rd8_suf c4) as H; rewrite E5 in H; exact H|].
  apply (suf_trans _ c3); [pose proof (steps_of_suf RT_STEPS dflush_of c3) as H; rewrite E4 in H; exact H|].
  apply (suf_trans _ c2); [pose proof (rd8_suf c2) as H; rewrite E3 in H; exact H|].
  apply (suf_trans _ c1); [pose proof (rd8_suf c1) as H; rewrite E2 in H; exact H|].
  pose proof (settings_decode_suf c) as H; rewrite E1 in H; exact H.
Qed.
