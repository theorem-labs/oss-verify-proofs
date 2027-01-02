(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflFast6 RefDeflSlow6 RefDeflSafeS SendModel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_path Zg_defl_path Zg_fast_fe Zg_defl_path2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* deflate's block_done arm for Z_FULL_FLUSH, up to its flush_pending call: _tr_stored_block(s, 0, 0, 0), CLEAR_HASH,
   and, when lookahead = 0, strstart = block_start = insert = 0 *)
Definition ff_st (X1 : deflate_state) : deflate_state :=
  let s := clear_hash (tr_stored_block X1 None 0 0) in
  if Z.eqb (ds_lookahead s) 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s.

Section PathDefs3.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).

  Definition bd_tail (X2 : deflate_state) : Prop :=
    fp_ok X2 /\ ds_lit_bufsize X2 = 16384 /\ ole R (flush_pending X2)
    /\ 0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31
    /\ (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> R = (set_last_flush (flush_pending X2) (-1), 0))
    /\ (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> fin_path flush R (flush_pending X2)).

  Definition ff_pre (X1 : deflate_state) : Prop :=
    BINV 65536 X1 /\ ds_pending (tr_stored_block X1 None 0 0) <= 65536 /\ ds_hash_size X1 = 32768
    /\ 0 <= ds_lookahead (clear_hash (tr_stored_block X1 None 0 0)) < 2^31.

  Definition blocks_pathg3 (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (dblk2 X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ din_tieg inp X
        /\ ds_w_size X = 32768 /\ ds_hash_size X = 32768 /\ ds_lit_bufsize X = 16384 /\ ds_wrap X <> 2 /\ ds_wrap X <> 0 /\ - 2 <= ds_wrap X <= 2
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
        /\ (1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
        /\ (4 <= ds_level X -> slow_safe X flush /\ sbs_ok (lz_fuel X) X flush /\ slow_fe X flush)
        /\ ole R X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (dblk2 X flush) = finish_done -> fin_path flush R (set_status X1 FINISH_STATE))
        /\ (snd (dblk2 X flush) = block_done ->
            (flush = 5 /\ bd_tail X1)
            \/ (flush = 3 /\ ff_pre X1 /\ bd_tail (ff_st X1))))
    /\ (blk_cond X flush = false -> fin_path flush R X).

  Definition body_pathg3 (X : deflate_state) : Prop :=
    ole R X /\ (ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg3 X)
    /\ (ds_status X = 113 -> blocks_pathg3 X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ ds_w_bits X = 15 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= 65536 /\ ds_lit_bufsize X = 16384 /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg3 X5)).

  Definition defl_pathg3 (d : deflate_state) : Prop :=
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
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg3 s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg3 s1)))).

  (* path2 is the flush = 5-only case of path3 *)
  Lemma blocks3_of_2 : forall X, blocks_pathg2 inp flush R X -> blocks_pathg3 X.
  Proof.
    intros X (A1 & A2 & A3 & A4 & P & F). unfold blocks_pathg3. split; [exact A1|]. split; [exact A2|].
    split; [exact A3|]. split; [exact A4|]. split; [|exact F].
    intros C. cbv zeta. pose proof (P C) as H. cbv zeta in H.
    destruct H as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21).
    repeat (split; [assumption|]). intros BD. left. destruct (B21 BD) as (F5 & T). split; [exact F5| exact T].
  Qed.

  Lemma body3_of_2 : forall X, body_pathg2 inp flush R X -> body_pathg3 X.
  Proof.
    intros X (A1 & A2 & A3 & A4 & A5 & A6 & A7). unfold body_pathg3. split; [exact A1|]. split; [exact A2|].
    split; [exact A3|]. split; [exact A4|].
    split; [intros E C; exact (blocks3_of_2 _ (A5 E C))|]. split; [intros E; exact (blocks3_of_2 _ (A6 E))|].
    intros E. cbv zeta. pose proof (A7 E) as H. cbv zeta in H.
    destruct H as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16).
    exact (conj B1 (conj B2 (conj B3 (conj B4 (conj B5 (conj B6 (conj B7 (conj B8 (conj B9 (conj B10 (conj B11 (conj B12
            (conj B13 (conj B14 (conj B15 (fun P0 => blocks3_of_2 _ (B16 P0))))))))))))))))).
  Qed.

  Lemma path3_of_path2 : forall d, defl_pathg2 inp flush R d -> defl_pathg3 d.
  Proof.
    intros d H. unfold defl_pathg2 in H. unfold defl_pathg3. cbv zeta in *.
    destruct H as (A1 & A2 & A3 & A4 & A5 & A6). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
    split; [exact A4|]. split; [exact A5|].
    intros NE. destruct (A6 NE) as (B1 & B2 & B3 & B4 & B5 & B6). do 5 (split; [assumption|]).
    intros AN. destruct (B6 AN) as (C1 & C2). split.
    - intros PN. destruct (C1 PN) as (D1 & D2 & D3 & D4 & D5). do 4 (split; [assumption|]).
      intros AN2. exact (body3_of_2 _ (D5 AN2)).
    - intros P0. destruct (C2 P0) as (E1 & E2). split; [exact E1|]. intros NR. exact (body3_of_2 _ (E2 NR)).
  Qed.
End PathDefs3.
