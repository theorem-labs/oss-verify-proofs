(** * M0J.DTotShiftL — W3, the S5 / DS shift lemma, part L (            ,           ;           s2): every function of
      live [Z/DeflateLz.v] commutes with [shiftS d].  [flush_pending] is the first of the three add sites.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith Lia List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZChecksum asan_agrees.Z.ZProg asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.DTotShiftK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.DTotShiftT.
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

Lemma sh_read_buf : forall d s b n, read_buf (shiftS d s) b n = shp d (read_buf s b n).
Proof. intros. unfold read_buf. sh_go2. Qed.
Global Hint Rewrite sh_read_buf : sh.

Lemma sh_fill_window_insert : forall n d s k,
  fill_window_insert n (shiftS d s) k = shiftS d (fill_window_insert n s k).
Proof.
  induction n as [|n IH]; intros d s k; cbn [fill_window_insert]; [reflexivity|]. sh_go2_ih IH.
Qed.
Global Hint Rewrite sh_fill_window_insert : sh.

Lemma sh_fill_window_body : forall d s w, fill_window_body (shiftS d s) w = shp d (fill_window_body s w).
Proof. intros. unfold fill_window_body. sh_go2. Qed.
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
Lemma sh_longest_match_body : forall d s cm cl bl nm lim e1 e,
  longest_match_body (shiftS d s) cm cl bl nm lim e1 e
  = let '(s', a, b, c, f, g, h) := longest_match_body s cm cl bl nm lim e1 e in (shiftS d s', a, b, c, f, g, h).
Proof. intros. unfold longest_match_body. sh_go2. Qed.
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
Lemma sh_flush_pending : forall d s, flush_pending (shiftS d s) = shiftS d (flush_pending s).
Proof. intros. unfold flush_pending. sh_go2. Qed.
Global Hint Rewrite sh_longest_match sh_putShortMSB sh_flush_pending : sh.

Lemma sh_flush_block_only : forall d s l, flush_block_only (shiftS d s) l = shiftS d (flush_block_only s l).
Proof. intros. unfold flush_block_only. sh_go2. Qed.
Global Hint Rewrite sh_flush_block_only : sh.
