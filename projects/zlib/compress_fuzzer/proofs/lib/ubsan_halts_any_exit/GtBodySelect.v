(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/GtBodySelect14.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/GtBodySelect14.v of this fuzz target; 30 of its 68 lines of code are new or changed and 4 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GtBodySelect.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk ZBitsIn Inflate DeflateSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import
  ZRepro ZReproL0E ZReproQ6A ZReproQ6W W2Stream.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Definition ZrBodySelect : Prop :=
  forall c q X rem,
    zr_cflush_ok c ->
    zr_body_entry q ->
    h_mode (s_hdr (q_st q)) = M_TYPE ->
    dec_stream_from_strict (br_stream (q_br q))
      (ob_slice (q_ob q) 0 (o_put (q_ob q))) = Some (X, rem) ->
    zlen X <= q_out q ->
    exists k q',
      inf_iter k c q = Some q'
      /\ br_stream (q_br q') = rem
      /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = X
      /\ br_wf (q_br q')
      /\ 0 <= o_put (q_ob q')
      /\ 0 <= o_left (q_ob q')
      /\ o_put (q_ob q') + o_left (q_ob q')
         = o_put (q_ob q) + o_left (q_ob q)
      /\ h_mode (s_hdr (q_st q')) = M_TYPE
      /\ h_last (s_hdr (q_st q')) <> 0
      /\ q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
      /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
      /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
      /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
      /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
      /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
      /\ W2Stream.br_haligned (q_br q')
      /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290
      /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
      /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q)).

Definition ZrBodySelectHead0 : Prop :=
  forall c q X rem,
    zr_cflush_ok c ->
    zr_body_entry q ->
    h_mode (s_hdr (q_st q)) = M_HEAD ->
    h_wrap (s_hdr (q_st q)) = 0 ->
    dec_stream_from_strict (br_stream (q_br q))
      (ob_slice (q_ob q) 0 (o_put (q_ob q))) = Some (X, rem) ->
    zlen X <= q_out q ->
    exists k q',
      inf_iter k c q = Some q'
      /\ br_stream (q_br q') = rem
      /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = X
      /\ br_wf (q_br q')
      /\ 0 <= o_put (q_ob q')
      /\ 0 <= o_left (q_ob q')
      /\ o_put (q_ob q') + o_left (q_ob q')
         = o_put (q_ob q) + o_left (q_ob q)
      /\ h_mode (s_hdr (q_st q')) = M_TYPE
      /\ h_last (s_hdr (q_st q')) <> 0
      /\ q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
      /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
      /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
      /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
      /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
      /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
      /\ W2Stream.br_haligned (q_br q')
      /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290.
