(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D3.Dp4_path: deflate()'s path on rt292 with the strategy dispatch widened to 0..4 (row D3, the dispatch)

                            (           "deflate()'s strategy dispatch widened from 0..1 to 0..4 in
    W5P/P/Zg_defl_path ... as NEW files").  W5P's [Zg_defl_path2] PathDefs2 with three changes, nothing else:
    - the block function is the model's own [Deflate.run_compress_func] (all five) in place of W5P's [dblk2]
      (stored / fast / slow), as live GzDA/DA_Stmt's [blocks_pathg4] does;
    - strategy 0..1 becomes 0..4 in the block arm, with DA_Stmt's four conditioned safety premises (huff_safe,
      rle_safe, fast_safe, slow_safe);
    - strategy 0..1 becomes 0..4 in the zlib header arm (status 42), discharged by [Dp4_hdr.defl_hdrg4].
    The flush set stays W5P's (0, 4, 5: row D4 widens it) and the wrapper stays zlib / raw (ds_wrap <> 2: row D6). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the five arms of [run_compress_func] (live GzDA/DA_Run4's rcf_* lemmas, restated here so that this file does
    not load gzio's image) *)
Lemma rcf4_stored : forall X flush, ds_level X = 0 -> run_compress_func X flush = deflate_stored X flush.
Proof. intros X flush E. unfold run_compress_func. rewrite E. reflexivity. Qed.

Lemma rcf4_huff : forall X flush, ds_level X <> 0 -> ds_strategy X = Z_HUFFMAN_ONLY -> run_compress_func X flush = deflate_huff X flush.
Proof.
  intros X flush E S. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
  rewrite S. reflexivity.
Qed.

Lemma rcf4_rle : forall X flush, ds_level X <> 0 -> ds_strategy X = Z_RLE -> run_compress_func X flush = deflate_rle X flush.
Proof.
  intros X flush E S. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
  rewrite S. reflexivity.
Qed.

Lemma rcf4_fast : forall X flush, 1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
  run_compress_func X flush = deflate_fast X flush.
Proof.
  intros X flush E S2 S3. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (ds_strategy X =? Z_HUFFMAN_ONLY) with false by (symmetry; apply Z.eqb_neq; exact S2).
  replace (ds_strategy X =? Z_RLE) with false by (symmetry; apply Z.eqb_neq; exact S3).
  replace (ds_level X <=? 3) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

Lemma rcf4_slow : forall X flush, 4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
  run_compress_func X flush = deflate_slow X flush.
Proof.
  intros X flush E S2 S3. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (ds_strategy X =? Z_HUFFMAN_ONLY) with false by (symmetry; apply Z.eqb_neq; exact S2).
  replace (ds_strategy X =? Z_RLE) with false by (symmetry; apply Z.eqb_neq; exact S3).
  replace (ds_level X <=? 3) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Section PathDefs4w.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).

  Definition blocks_pathg4w (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (run_compress_func X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ din_tieg inp X
        /\ ds_w_size X = 32768 /\ ds_hash_size X = 32768 /\ ds_lit_bufsize X = 16384 /\ ds_wrap X <> 2
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
        /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush)
        /\ (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush)
        /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> fast_safe X flush)
        /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> slow_safe X flush)
        /\ ole R X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (run_compress_func X flush) = finish_done -> fin_path flush R (set_status X1 FINISH_STATE))
        /\ (snd (run_compress_func X flush) = block_done ->
            flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = 16384 /\ ole R (flush_pending X1)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> R = (set_last_flush (flush_pending X1) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> fin_path flush R (flush_pending X1))))
    /\ (blk_cond X flush = false -> fin_path flush R X).

  Definition body_pathg4w (X : deflate_state) : Prop :=
    ole R X /\ (ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg4w X)
    /\ (ds_status X = 113 -> blocks_pathg4w X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ ds_w_bits X = 15 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= 65536 /\ ds_lit_bufsize X = 16384 /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg4w X5)).

  Definition defl_pathg4w (d : deflate_state) : Prop :=
    let s1 := set_last_flush d flush in
    ole R d /\ (ds_status d = 42 \/ ds_status d = 113 \/ ds_status d = 666) /\ 0 <= cs_avail_in (ds_strm d) < 2^31
    /\ 0 <= cs_next_in (ds_strm d) <= Z.of_nat (length inp)
    /\ (ds_status d = 666 /\ flush <> 4 -> R = (fst (err_return d Z_STREAM_ERROR), -2))
    /\ (~ (ds_status d = 666 /\ flush <> 4) ->
        0 <= cs_avail_out (ds_strm d) < 2^31 /\ - 2 <= ds_last_flush d <= 5 /\ 0 <= ds_pending d <= 65536 /\ ds_lit_bufsize d = 16384
        /\ (cs_avail_out (ds_strm d) = 0 -> R = (fst (err_return d Z_BUF_ERROR), -5))
        /\ (cs_avail_out (ds_strm d) <> 0 ->
            (ds_pending d <> 0 ->
             let s2 := flush_pending s1 in
             fp_ok s1 /\ 0 <= ds_status s2 < 1000 /\ ole R s2
             /\ (cs_avail_out (ds_strm s2) = 0 -> R = (set_last_flush s2 (-1), 0))
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg4w s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg4w s1)))).

End PathDefs4w.
