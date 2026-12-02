(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from lib/plain_halts_any_exit/GtBodySelect.v of zlib/compress_fuzzer, with its module paths changed for lib/asan_halts_any_exit. *)
(** * GtBodySelect — the body-selection HEAD (statement only).

    FACTORING PICK: the census form — ONE generic body-SUCCESS lemma;
    three thin wrappers compose it with the proved entry/tail
    trilogy + the L0E transfer per config.

    WHAT THIS IS: the proved block walk (ZReproQ6W.zr_body_walk, now
    premise-free via GtHuffFixed.zr_huff_fixed_holds +
    Composite.zr_huff_dyn_leg_holds) concludes the DISJUNCTIVE
    [zr_body_exit]: success-mirror OR M_BAD OR ret-preserving
    leave/fuel.  The pump faces need the CONVERSE-DIRECTION selection:
    on a stream whose DECLARATIVE decode succeeds (the emitted-stream
    half, the emitter's corollaries) and with ROOM, the first arm holds
    POSITIVELY.  BAD arms are refuted by the marker/hdecode-None
    corpus (machine BAD only where dec also fails); leave arms by
    accounting (full input present under [br_wf]; output room from the
    cap premise).

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk ZBitsIn Inflate DeflateSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  ZRepro ZReproL0E ZReproQ6A ZReproQ6W W2Stream.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** THE HEAD.  Premises = [zr_body_walk]'s own entry band + the
    declarative success equation + room; conclusion = [zr_body_exit]'s
    first arm VERBATIM with the walk's existential [out] pinned to the
    premise's [X] and the reader pinned to [rem].

    Two premise slots need care:
    [ROOM] is spelled [zlen X <= q_out q]: [dec_stream_from] accumulates
    onto the entry slice, so [X] contains the [o_put]-prefix and the
    fresh bytes must fit in [o_left]; with the entry band's
    [q_out = o_put + o_left] this is exactly [cap >= zlen x] at the
    wrapper (ZR_PumpSucceeds quantifies cap above zlen x).
    [STRICT form]: the premise is the STRICT decoder — the lax text
    plus the four machine-accept guards (Gap7Strict.v; asymmetry table
    in its header).  ONE premise replacing the lax one per the
    consumer constraint; the weakening lemma keeps every lax consumer
    supplied; the proved gen_bitlen_out kraft equality supplies the
    guards on emitted streams.
    [INPUT] carries NO extra premise: the pump's single Z_FINISH call
    hands the machine the whole encoded stream, and [br_wf] ties
    [br_have] to the reader — the starvation-leave refutation is proof
    content, not statement content.  If the proof finds a genuine hole
    here the head gains an availability premise. *)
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
      (* The zlib
         adler gate folds upd_check onto the ENTRY h_check over the
         exported slice, and gzip's crc+ISIZE gates read h_total —
         without these frames the M_TYPE head has no consumer.  Spelling
         as the selection statement does.  [ZrBodySelectHead0] is
         deliberately WITHOUT them: the raw stream has no trailer gates. *)
      /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
      /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q)).

(** The raw stream's entry variant (wrap-0 M_HEAD, mirroring
    zr_body_walk_head0) — same conclusion, so the wrappers stay
    copy-shaped across the three configs. *)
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
