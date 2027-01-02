(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/Dp5_path.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
(** * ZL2D6.Dp6_path: deflate()'s path on rt292 at every flush 0..5, strategy 0..4 and wrap (row D6, gzip too)

                              [ZL2D3.Dp5_path] (below) with live GzW/DeflTop3's three changes, the names kept:
    - the wrap premise of the block arm is gone (W5G's block functions take every wrap);
    - every finish goes through [fin_path3] (DeflTop3's, text for text: at wrap 2 the gzip trailer [put_gztrl]);
    - status 57 (GZIP_STATE) is admitted, and its arm writes the gzip header ([gzhdr_st]) at strategy 0..4;
    - status 42 at wrap 0 (a raw stream's first call) goes to the blocks as BUSY_STATE (ZL2D6.DeflRaw42). *)
(** ZL2D3.Dp5_path: deflate()'s path on rt292 at every flush 0..5 and strategy 0..4, zlib / raw (row D4)

                              [Dp4_path]'s PathDefs4w (strategy 0..4, flush 0 / 4 / 5) with ONE change: the
    block_done arm is live GzDA/DA_Stmt's (the model's [DA_Model.bd_st] then flush_pending, any flush, under
    [bd_ok]) in place of W5P's (Z_BLOCK only, straight to flush_pending).  The finish arm stays W5P's [fin_path]
    (flush-generic: a flush other than Z_FINISH returns Z_OK), the wrapper zlib / raw (ds_wrap <> 2: gzip is D6). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_path. (* D6: D3's, unchanged
  (no kit cone, no wrap use) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.DeflGzHdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.DeflGzTrl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section PathDefs5w.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).

  (** live GzW/DeflTop3's [fin_path3], text for text: W5R's [Z_defl_path.fin_path] at any wrap; at wrap 2 the trailer
      is the gzip one ([put_gztrl]) *)
  Definition fin_path3 (X : deflate_state) : Prop :=
    ole R X /\ - 2 <= ds_wrap X <= 2
    /\ (flush <> 4 -> R = (X, 0))
    /\ (flush = 4 -> ds_wrap X <= 0 -> R = (X, 1))
    /\ (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
        let s2 := flush_pending (put_adler X) in
        0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
        /\ ds_wrap s2 = ds_wrap X /\ 0 <= ds_pending s2 < 2^64 /\ ole R s2
        /\ (ds_pending s2 = 0 -> R = (set_wrap s2 (- ds_wrap s2), 1))
        /\ (ds_pending s2 <> 0 -> R = (set_wrap s2 (- ds_wrap s2), 0)))
    /\ (flush = 4 -> ds_wrap X = 2 ->
        let s2 := flush_pending (put_gztrl X) in
        0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
        /\ ds_wrap s2 = 2 /\ 0 <= ds_pending s2 < 2^64 /\ ole R s2
        /\ (ds_pending s2 = 0 -> R = (set_wrap s2 (- ds_wrap s2), 1))
        /\ (ds_pending s2 <> 0 -> R = (set_wrap s2 (- ds_wrap s2), 0))).

  Definition blocks_pathg5w (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (run_compress_func X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ din_tieg inp X
        /\ ds_w_size X = 32768 /\ ds_hash_size X = 32768 /\ ds_lit_bufsize X = 16384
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
        /\ (snd (run_compress_func X flush) = finish_done -> fin_path3 (set_status X1 FINISH_STATE))
        /\ (snd (run_compress_func X flush) = block_done ->
            let X2 := bd_st X1 flush in
            bd_ok X1 flush /\ fp_ok X2 /\ ds_lit_bufsize X2 = 16384 /\ ole R (flush_pending X2)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> R = (set_last_flush (flush_pending X2) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> fin_path3 (flush_pending X2))))
    /\ (blk_cond X flush = false -> fin_path3 X)
    (* 1.4 MODEL (                  , round B, as             's rt14g-r23w Dp6_pathG): FLUSH_BLOCK(s, 1)'s finish test
       reads wrap, so the blocks arm takes wrap's range, as [fin_path3] does (the producer, Dp6_pathi, has it from
       [dwf]'s [df_wrap]); appended after the tail *)
    /\ - 2 <= ds_wrap X <= 2.

  Definition body_pathg5w (X : deflate_state) : Prop :=
    ole R X /\ (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg5w X)
    /\ (ds_status X = 113 -> blocks_pathg5w X)
    (* D6: a raw stream's first call (Deflate.v l.361: INIT_STATE at wrap 0 becomes BUSY_STATE, no header);
       ZL2D6.DeflRaw42 *)
    /\ (ds_status X = 42 -> ds_wrap X = 0 -> blocks_pathg5w (set_status X BUSY_STATE))
    /\ (ds_status X = 42 -> ds_wrap X <> 0 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ ds_w_bits X = 15 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= 65536 /\ ds_lit_bufsize X = 16384 /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg5w X5))
    (* D6: live GzW/DeflTop3's status-57 arm, text for text *)
    /\ (ds_status X = 57 ->
        let X5 := flush_pending (gzhdr_st X) in
        ds_gzhead X = 0 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4
        /\ 0 <= ds_pending X /\ ds_pending X + 10 <= 65536 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (gzhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg5w X5)).

  Definition defl_pathg5w (d : deflate_state) : Prop :=
    let s1 := set_last_flush d flush in
    ole R d /\ (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666) /\ 0 <= cs_avail_in (ds_strm d) < 2^31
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
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg5w s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg5w s1)))).

End PathDefs5w.
