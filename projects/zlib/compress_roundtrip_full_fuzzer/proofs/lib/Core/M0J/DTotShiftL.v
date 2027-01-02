(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DTotShiftL — W3, the S5 / DS shift lemma, part L (            ,           ;           s2): every function of
      live [Z/DeflateLz.v] commutes with [shiftS d].  [flush_pending] is the first of the three add sites.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith Lia List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum
  ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTotShiftK Core.M0J.DTotShiftT.
Import ListNotations.

Local Open Scope Z_scope.
Set Keyed Unification.
Local Opaque shiftS shc.

Ltac sh_destr2 :=
  match goal with
  | x : rb_dst |- _ => destruct x
  | |- _ => sh_destr
  end.

Ltac sh_go2 := repeat (first [progress sh_norm | sh_destr2]); try sh_refl.
Ltac sh_go2_ih H := repeat (first [progress sh_norm | progress (rewrite ?H) | sh_destr2]); try sh_refl.

Lemma shv_update_hash : forall d s h c, update_hash (shiftS d s) h c = update_hash s h c.
Proof. intros. unfold update_hash. sh_go2. Qed.
Global Hint Rewrite shv_update_hash : sh.

Lemma sh_insert_string : forall d s k, insert_string (shiftS d s) k = shp d (insert_string s k).
Proof. intros. unfold insert_string. sh_go2. Qed.
Lemma sh_clear_hash : forall d s, clear_hash (shiftS d s) = shiftS d (clear_hash s).
Proof. intros. unfold clear_hash. sh_go2. Qed.
Lemma sh_slide_hash : forall d s, slide_hash (shiftS d s) = shiftS d (slide_hash s).
Proof. intros. unfold slide_hash. sh_go2. Qed.
Global Hint Rewrite sh_insert_string sh_clear_hash sh_slide_hash : sh.

Local Ltac sh_norm ::= repeat (progress (rewrite ?shcs_adler, ?shcg_adler, ?shcs_total_in, ?shcg_total_in, ?shcs_avail_in, ?shcg_avail_in, ?shcs_next_in, ?shcg_next_in, ?shcg_input, ?shs_window, ?shg_window, ?shg_wrap, ?shs_strm, ?shc_emit)); try unfold shp; cbn [fst snd].
Lemma sh_read_buf : forall d s b n, read_buf (shiftS d s) b n = shp d (read_buf s b n).
Proof. intros. unfold read_buf. sh_go2. Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_read_buf : sh.

Local Ltac sh_norm ::= repeat (progress (rewrite ?shv_update_hash, ?shs_insert, ?shg_insert, ?shg_lookahead, ?shs_ins_h, ?shg_ins_h, ?shs_head, ?shg_head, ?shs_prev, ?shg_prev, ?shg_window, ?shg_w_mask)); try unfold shp; cbn [fst snd].
Lemma sh_fill_window_insert : forall n d s k,
  fill_window_insert n (shiftS d s) k = shiftS d (fill_window_insert n s k).
Proof.
  induction n as [|n IH]; intros d s k; cbn [fill_window_insert]; [reflexivity|]. sh_go2_ih IH.
Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_fill_window_insert : sh.

Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_fill_window_insert, ?sh_read_buf, ?sh_slide_hash, ?shv_update_hash, ?shcg_avail_in, ?shs_insert, ?shg_insert, ?shs_lookahead, ?shg_lookahead, ?shs_match_start, ?shg_match_start, ?shs_strstart, ?shg_strstart, ?shs_block_start, ?shg_block_start, ?shs_ins_h, ?shg_ins_h, ?shg_window_size, ?shs_window, ?shg_window, ?shg_w_size)); try unfold shp; cbn [fst snd].
Lemma sh_fill_window_body : forall d s w, fill_window_body (shiftS d s) w = shp d (fill_window_body s w).
Proof. intros. cbv beta delta [fill_window_body]. sh_lets d. Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_fill_window_body : sh.

Lemma sh_fill_window_loop : forall n d s w, fill_window_loop n (shiftS d s) w = shiftS d (fill_window_loop n s w).
Proof.
  induction n as [|n IH]; intros d s w; cbn [fill_window_loop]; [reflexivity|]. sh_go2_ih IH.
Qed.
Lemma sh_fill_window_high : forall d s, fill_window_high (shiftS d s) = shiftS d (fill_window_high s).
Proof. intros. unfold fill_window_high. sh_go2. Qed.
Global Hint Rewrite sh_fill_window_loop sh_fill_window_high : sh.

Lemma sh_fill_window : forall d s, fill_window (shiftS d s) = shiftS d (fill_window s).
Proof. intros. unfold fill_window. sh_go2. Qed.
Lemma sh_lm_init : forall d s, lm_init (shiftS d s) = shiftS d (lm_init s).
Proof. intros. unfold lm_init. sh_go2. Qed.
Global Hint Rewrite sh_fill_window sh_lm_init : sh.

(** the 7-tuple of one chain step, the state leftmost *)
Local Ltac sh_norm ::= repeat (progress (rewrite ?shs_match_start, ?shg_strstart, ?shg_prev, ?shg_window, ?shg_w_mask)); try unfold shp; cbn [fst snd].
Lemma sh_longest_match_body : forall d s cm cl bl nm lim e1 e,
  longest_match_body (shiftS d s) cm cl bl nm lim e1 e
  = let '(s', a, b, c, f, g, h) := longest_match_body s cm cl bl nm lim e1 e in (shiftS d s', a, b, c, f, g, h).
Proof. intros. unfold longest_match_body. sh_go2. Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_longest_match_body : sh.

Lemma sh_longest_match_loop : forall n d s cm cl bl nm lim e1 e,
  longest_match_loop n (shiftS d s) cm cl bl nm lim e1 e = shp d (longest_match_loop n s cm cl bl nm lim e1 e).
Proof.
  induction n as [|n IH]; intros d s cm cl bl nm lim e1 e; cbn [longest_match_loop]; [reflexivity|].
  sh_go2_ih IH.
Qed.
Global Hint Rewrite sh_longest_match_loop : sh.

Lemma sh_longest_match : forall d s cm, longest_match (shiftS d s) cm = shp d (longest_match s cm).
Proof. intros. unfold longest_match. sh_go2. Qed.

Lemma sh_putShortMSB : forall d s b, putShortMSB (shiftS d s) b = shiftS d (putShortMSB s b).
Proof. intros. unfold putShortMSB. sh_go2. Qed.

(** the first add site *)
Local Ltac sh_norm ::= repeat (progress (rewrite ?sh_tr_flush_bits, ?shcs_avail_out, ?shcg_avail_out, ?shs_pending, ?shg_pending, ?shs_pending_out, ?shg_pending_out, ?shg_pending_buf, ?shg_strm, ?shs_strm, ?shc_emit, ?shc_add)); try unfold shp; cbn [fst snd].
Lemma sh_flush_pending : forall d s, flush_pending (shiftS d s) = shiftS d (flush_pending s).
Proof. intros. unfold flush_pending. sh_go2. Qed.
Local Ltac sh_norm ::= autorewrite with sh; try unfold shp; cbn [fst snd].
Global Hint Rewrite sh_longest_match sh_putShortMSB sh_flush_pending : sh.

Lemma sh_flush_block_only : forall d s l, flush_block_only (shiftS d s) l = shiftS d (flush_block_only s l).
Proof. intros. unfold flush_block_only. sh_go2. Qed.
Global Hint Rewrite sh_flush_block_only : sh.
