(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Dp6_pathGU — deflate()'s path at every geometry with the UBSan-only conditions (                  ,
      roots step 2; the U twin of plain ZL2D6.Dp6_pathG).

    Plain's [ZL2D6.Dp6_pathG] (pure) with GzUW UW_DA_Path4's two U changes, nothing else:
    - each block function's safety fact carries its U path facts: [hbs_ok] / [huff_fe] for huff, [rbs_ok] / [rle_fe]
      for rle ([U_fe_models] = GzUW's), [fbs_ok] / [fast_fe] (W5U/U/Zg_fast_fe) for fast, [sbs_ok] / [slow_fe]
      (W5V/U/Z_defl_iface) for slow: UBSan's _tr_flush_block / fill_window checks need them, as U deflate_fast's
      statement carries [fbs_ok] / [fast_fe];
    - the entry's input bound is [next_in + avail_in <= length inp] (UBSan's next_in + avail_in check at the entry).
    [fin_path3G] and [bd_okG] are plain's (Imported).  The names get a U.  Pure Gallina, no proof.  NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
(* the path vocabulary (ole, blk_cond, din_tieg, rank_err, ..) is plain's, as in ZL2D6.Dp6_pathG, so that plain's
   [fin_path3G] / [bd_okG] and these share one [ole] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pathG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.D6_models.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.U_fe_models.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Zg_fast_fe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Z_defl_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section PathDefsGU.
  Variables (WS HS LB : Z) (inp : list Z) (flush : Z) (R : deflate_state * Z).

  Definition blocks_pathGU (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (run_compress_func X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ din_tieg inp X
        /\ ds_w_size X = WS /\ ds_hash_size X = HS /\ ds_lit_bufsize X = LB
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 4 * LB)
        /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY ->
            huff_safe X flush /\ hbs_ok (lz_fuel X) X flush /\ huff_fe X flush)
        /\ (1 <= ds_level X -> ds_strategy X = Z_RLE ->
            rle_safe X flush /\ rbs_ok (lz_fuel X) X flush /\ rle_fe X flush)
        /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
            fast_safe X flush /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Zg_fast_fe.fbs_ok (lz_fuel X) X flush
            /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Zg_fast_fe.fast_fe X flush)
        /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
            slow_safe X flush /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_defl_iface.sbs_ok (lz_fuel X) X flush
            /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_defl_iface.slow_fe X flush)
        /\ ole R X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (run_compress_func X flush) = finish_done -> fin_path3G LB flush R (set_status X1 FINISH_STATE))
        /\ (snd (run_compress_func X flush) = block_done ->
            let X2 := bd_st X1 flush in
            bd_okG LB HS X1 flush /\ fp_ok X2 /\ ds_lit_bufsize X2 = LB /\ ole R (flush_pending X2)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> R = (set_last_flush (flush_pending X2) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> fin_path3G LB flush R (flush_pending X2))))
    /\ (blk_cond X flush = false -> fin_path3G LB flush R X)
    (* mmap-port           , 1.4 MODEL (as plain ZL2D6/Dp6_pathG's blocks_pathG): the block functions' FLUSH_BLOCK(s, 1)
       finish test reads wrap, so the blocks arm takes wrap's range; appended after the tail *)
    /\ - 2 <= ds_wrap X <= 2.

  Definition body_pathGU (X : deflate_state) : Prop :=
    ole R X /\ (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathGU X)
    /\ (ds_status X = 113 -> blocks_pathGU X)
    /\ (ds_status X = 42 -> ds_wrap X = 0 -> blocks_pathGU (set_status X BUSY_STATE))
    /\ (ds_status X = 42 -> ds_wrap X <> 0 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ (9 <= ds_w_bits X <= 15 /\ ds_w_size X = 2 ^ ds_w_bits X /\ ds_w_size X = WS) /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= 4 * LB /\ ds_lit_bufsize X = LB /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathGU X5))
    /\ (ds_status X = 57 ->
        let X5 := flush_pending (gzhdr_st X) in
        ds_gzhead X = 0 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4
        /\ 0 <= ds_pending X /\ ds_pending X + 10 <= 4 * LB /\ ds_lit_bufsize X = LB
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (gzhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathGU X5)).

  Definition defl_pathGU (d : deflate_state) : Prop :=
    let s1 := set_last_flush d flush in
    ole R d /\ (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666) /\ 0 <= cs_avail_in (ds_strm d) < 2^31
    /\ (0 <= cs_next_in (ds_strm d) /\ cs_next_in (ds_strm d) + cs_avail_in (ds_strm d) <= Z.of_nat (length inp))
    /\ (ds_status d = 666 /\ flush <> 4 -> R = (fst (err_return d Z_STREAM_ERROR), -2))
    /\ (~ (ds_status d = 666 /\ flush <> 4) ->
        0 <= cs_avail_out (ds_strm d) < 2^31 /\ - 2 <= ds_last_flush d <= 5 /\ 0 <= ds_pending d <= 4 * LB /\ ds_lit_bufsize d = LB
        /\ (cs_avail_out (ds_strm d) = 0 -> R = (fst (err_return d Z_BUF_ERROR), -5))
        /\ (cs_avail_out (ds_strm d) <> 0 ->
            (ds_pending d <> 0 ->
             let s2 := flush_pending s1 in
             fp_ok s1 /\ 0 <= ds_status s2 < 1000 /\ ole R s2
             /\ (cs_avail_out (ds_strm s2) = 0 -> R = (set_last_flush s2 (-1), 0))
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathGU s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathGU s1)))).

End PathDefsGU.
