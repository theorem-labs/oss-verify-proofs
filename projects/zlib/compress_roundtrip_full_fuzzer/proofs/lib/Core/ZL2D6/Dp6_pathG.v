(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D6.Dp6_pathG: deflate()'s path at EVERY geometry (                       ,            the G path half of
    D6, rt_deflate at every geometry; unit-d's (a), which retires the arm's named 15 / 8 premise).

    Live [ZL2D6.Dp6_path] (mine) states deflate()'s path [defl_pathg5w] at memLevel 8 / windowBits 15: the blocks
    arm pins [ds_w_size = 32768], [ds_hash_size = 32768], [ds_lit_bufsize = 16384] and, at level 0,
    [ds_pending_buf_size = 65536]; the header / trailer arms bound pending by 65536 and pin [ds_lit_bufsize = 16384];
    the zlib-header arm pins [ds_w_bits = 15]; the block_done arm's [DA_Model.bd_ok] is at pending 65536 and
    hash_size 32768.  This file is the same text over the geometry [WS HS LB] (window size, hash size, lit_bufsize;
    mmap-port's geometry template r2 names), with the template's literal rules:
    - w_size 32768 -> WS; hash_size 32768 -> HS; lit_bufsize 16384 -> LB;
    - pending bytes 65536 -> 4 * LB (the pending buffer is lit_bufsize * 4, [dwf]'s [df_pbs]);
    - [ds_w_bits X = 15] -> [9 <= ds_w_bits X <= 15 /\ ds_w_size X = 2 ^ ds_w_bits X /\ ds_w_size X = WS] ([dwf]'s
      two fields and the geometry; at WS = 32768 they give w_bits = 15, [pow2_w15]);
    - [bd_ok] -> [bd_okG LB HS] (below), [fin_path3] -> [fin_path3G LB].
    The names of live Dp6_path get a G; nothing else changes.  [defl_pathG_inst] checks the generalisation: at
    WS = HS = 32768, LB = 16384 every G path is a live path.  Pure Gallina; no axiom. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.DeflGzHdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.DeflGzTrl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_path.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** [DA_Model.bd_ok] at the geometry: pending buffer 4 * LB, hash size HS *)
Definition bd_okG (LB HS : Z) (X : deflate_state) (flush : Z) : Prop :=
  (flush = Z_PARTIAL_FLUSH -> BINV (4 * LB) X /\ ds_pending (tr_align X) <= 4 * LB)
  /\ (flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> BINV (4 * LB) X /\ ds_pending (tr_stored_block X None 0 0) <= 4 * LB)
  /\ (flush = Z_FULL_FLUSH -> ds_hash_size X = HS /\ 0 <= ds_lookahead X < 2 ^ 31).

Section PathDefsG.
  Variables (WS HS LB : Z) (inp : list Z) (flush : Z) (R : deflate_state * Z).

  Definition fin_path3G (X : deflate_state) : Prop :=
    ole R X /\ - 2 <= ds_wrap X <= 2
    /\ (flush <> 4 -> R = (X, 0))
    /\ (flush = 4 -> ds_wrap X <= 0 -> R = (X, 1))
    /\ (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
        let s2 := flush_pending (put_adler X) in
        0 <= ds_pending X /\ ds_pending X + 4 <= 4 * LB /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = LB
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
        /\ ds_wrap s2 = ds_wrap X /\ 0 <= ds_pending s2 < 2^64 /\ ole R s2
        /\ (ds_pending s2 = 0 -> R = (set_wrap s2 (- ds_wrap s2), 1))
        /\ (ds_pending s2 <> 0 -> R = (set_wrap s2 (- ds_wrap s2), 0)))
    /\ (flush = 4 -> ds_wrap X = 2 ->
        let s2 := flush_pending (put_gztrl X) in
        0 <= ds_pending X /\ ds_pending X + 8 <= 4 * LB /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = LB
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
        /\ ds_wrap s2 = 2 /\ 0 <= ds_pending s2 < 2^64 /\ ole R s2
        /\ (ds_pending s2 = 0 -> R = (set_wrap s2 (- ds_wrap s2), 1))
        /\ (ds_pending s2 <> 0 -> R = (set_wrap s2 (- ds_wrap s2), 0))).

  Definition blocks_pathG (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (run_compress_func X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ din_tieg inp X
        /\ ds_w_size X = WS /\ ds_hash_size X = HS /\ ds_lit_bufsize X = LB
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 4 * LB)
        /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush)
        /\ (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush)
        /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> fast_safe X flush)
        /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> slow_safe X flush)
        /\ ole R X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (run_compress_func X flush) = finish_done -> fin_path3G (set_status X1 FINISH_STATE))
        /\ (snd (run_compress_func X flush) = block_done ->
            let X2 := bd_st X1 flush in
            bd_okG LB HS X1 flush /\ fp_ok X2 /\ ds_lit_bufsize X2 = LB /\ ole R (flush_pending X2)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> R = (set_last_flush (flush_pending X2) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> fin_path3G (flush_pending X2))))
    /\ (blk_cond X flush = false -> fin_path3G X)
    (* 1.4 MODEL (            Z/DeflateBlk.v abce1b6f): FLUSH_BLOCK(s, 1)'s finish test reads wrap, so the blocks arm
       takes wrap's range, as [fin_path3G] does (the producer has it from [dwf]'s [df_wrap]); appended after the tail *)
    /\ - 2 <= ds_wrap X <= 2.

  Definition body_pathG (X : deflate_state) : Prop :=
    ole R X /\ (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathG X)
    /\ (ds_status X = 113 -> blocks_pathG X)
    /\ (ds_status X = 42 -> ds_wrap X = 0 -> blocks_pathG (set_status X BUSY_STATE))
    /\ (ds_status X = 42 -> ds_wrap X <> 0 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ (9 <= ds_w_bits X <= 15 /\ ds_w_size X = 2 ^ ds_w_bits X /\ ds_w_size X = WS) /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= 4 * LB /\ ds_lit_bufsize X = LB /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathG X5))
    /\ (ds_status X = 57 ->
        let X5 := flush_pending (gzhdr_st X) in
        ds_gzhead X = 0 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4
        /\ 0 <= ds_pending X /\ ds_pending X + 10 <= 4 * LB /\ ds_lit_bufsize X = LB
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (gzhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathG X5)).

  Definition defl_pathG (d : deflate_state) : Prop :=
    let s1 := set_last_flush d flush in
    ole R d /\ (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666) /\ 0 <= cs_avail_in (ds_strm d) < 2^31
    /\ 0 <= cs_next_in (ds_strm d) <= Z.of_nat (length inp)
    /\ (ds_status d = 666 /\ flush <> 4 -> R = (fst (err_return d Z_STREAM_ERROR), -2))
    /\ (~ (ds_status d = 666 /\ flush <> 4) ->
        0 <= cs_avail_out (ds_strm d) < 2^31 /\ - 2 <= ds_last_flush d <= 5 /\ 0 <= ds_pending d <= 4 * LB /\ ds_lit_bufsize d = LB
        /\ (cs_avail_out (ds_strm d) = 0 -> R = (fst (err_return d Z_BUF_ERROR), -5))
        /\ (cs_avail_out (ds_strm d) <> 0 ->
            (ds_pending d <> 0 ->
             let s2 := flush_pending s1 in
             fp_ok s1 /\ 0 <= ds_status s2 < 1000 /\ ole R s2
             /\ (cs_avail_out (ds_strm s2) = 0 -> R = (set_last_flush s2 (-1), 0))
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathG s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathG s1)))).

End PathDefsG.

(** ** the generalisation check: at the 15 / 8 geometry a G path is a live [Dp6_path] path *)

Lemma pow2_w15 : forall w, 9 <= w <= 15 -> 32768 = 2 ^ w -> w = 15.
Proof.
  intros w Hw E.
  destruct (Z.lt_ge_cases w 15) as [L|G]; [|lia].
  assert (2 ^ w <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia). change (2 ^ 14) with 16384 in H. lia.
Qed.

Lemma blocks_pathG_inst : forall inp flush R X,
  blocks_pathG 32768 32768 16384 inp flush R X -> blocks_pathg5w inp flush R X.
(* 1.4 stage 2 (              ): the non-G blocks_pathg5w takes the same appended wrap range, so the two shapes are
   identical at 32768 / 32768 / 16384 again and live's identity proof is back *)
Proof. intros inp flush R X H. exact H. Qed.

Lemma body_pathG_inst : forall inp flush R X,
  body_pathG 32768 32768 16384 inp flush R X -> body_pathg5w inp flush R X.
Proof.
  intros inp flush R X (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  unfold body_pathg5w.
  split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|].
  split; [intros S A; exact (blocks_pathG_inst _ _ _ _ (B5 S A))|].
  split; [intros S; exact (blocks_pathG_inst _ _ _ _ (B6 S))|].
  split; [intros S W; exact (blocks_pathG_inst _ _ _ _ (B7 S W))|].
  split.
  - intros S42 W0. cbv zeta. specialize (B8 S42 W0). cbv zeta in B8.
    destruct B8 as (C1 & (Wr & Ew & Ews) & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14).
    split; [exact C1|]. split; [apply pow2_w15; [exact Wr| rewrite <- Ews; exact Ew]|].
    do 13 (split; [assumption|]). intros P0. exact (blocks_pathG_inst _ _ _ _ (E14 P0)).
  - intros S57. cbv zeta. specialize (B9 S57). cbv zeta in B9.
    destruct B9 as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13).
    do 12 (split; [assumption|]). intros P0. exact (blocks_pathG_inst _ _ _ _ (D13 P0)).
Qed.

Lemma defl_pathG_inst : forall inp flush R d,
  defl_pathG 32768 32768 16384 inp flush R d -> defl_pathg5w inp flush R d.
Proof.
  intros inp flush R d H. unfold defl_pathG in H. unfold defl_pathg5w. cbv zeta in H |- *.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6).
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  intros N. destruct (A6 N) as (C1 & C2 & C3 & C4 & C5 & C6).
  split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|].
  intros AO. destruct (C6 AO) as [P1 P0]. split.
  - intros Hp. destruct (P1 Hp) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
    intros Z0. exact (body_pathG_inst _ _ _ _ (Q5 Z0)).
  - intros Hp. destruct (P0 Hp) as [Q1 Q2]. split; [exact Q1|].
    intros NR. exact (body_pathG_inst _ _ _ _ (Q2 NR)).
Qed.
