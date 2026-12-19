(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from part of projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_defl_path.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with lemmas of its own, for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflFast1 RefDeflFast6 RefDeflSlow6 RefDeflSafeS RefDeflSafeI2 BoundFw BoundSlow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zp_defl_iface Zg_fast_fe Zgp_hr_fe Zgp_huff_model Zgp_rle_model Zgp_defl_path2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Definition dblk3 (X : deflate_state) (flush : Z) : deflate_state * block_state :=
  if ds_strategy X =? 2 then deflate_huff X flush
  else if ds_strategy X =? 3 then deflate_rle X flush
  else dblk2 X flush.
Lemma dblk3_huff : forall X flush, ds_strategy X = 2 -> dblk3 X flush = deflate_huff X flush.
Proof. intros X flush E. unfold dblk3. rewrite E. reflexivity. Qed.
Lemma dblk3_rle : forall X flush, ds_strategy X = 3 -> dblk3 X flush = deflate_rle X flush.
Proof. intros X flush E. unfold dblk3. rewrite E. reflexivity. Qed.
Lemma dblk3_other : forall X flush, ds_strategy X <> 2 -> ds_strategy X <> 3 -> dblk3 X flush = dblk2 X flush.
Proof.
  intros X flush N2 N3. unfold dblk3.
  replace (ds_strategy X =? 2) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (ds_strategy X =? 3) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.
Lemma dblk3_fast : forall X flush, ds_strategy X <> 2 -> ds_strategy X <> 3 -> 1 <= ds_level X <= 3 -> dblk3 X flush = deflate_fast X flush.
Proof. intros X flush N2 N3 E. rewrite (dblk3_other X flush N2 N3). apply dblk2_fast. exact E. Qed.
Lemma dblk3_slow : forall X flush, ds_strategy X <> 2 -> ds_strategy X <> 3 -> 4 <= ds_level X -> dblk3 X flush = deflate_slow X flush.
Proof. intros X flush N2 N3 E. rewrite (dblk3_other X flush N2 N3). apply dblk2_slow. exact E. Qed.
Section PathDefs3.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).
  Variables (ws hs lb : Z).
  Local Notation ole := (ole R).
  Local Notation fin_path := (fin_path flush R lb).
  Definition blocks_pathg3 (X : deflate_state) : Prop :=
    ole X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (dblk3 X flush) in
        1 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ din_tieg inp X
        /\ ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lb /\ ds_wrap X = 1
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_strategy X = 2 -> huff_safe X flush /\ hbs_ok (lz_fuel X) X flush /\ huff_fe X flush)
        /\ (ds_strategy X = 3 -> rle_safe X flush /\ rbs_ok (lz_fuel X) X flush /\ rle_fe X flush)
        /\ (ds_strategy X <> 2 -> ds_strategy X <> 3 -> 1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
        /\ (ds_strategy X <> 2 -> ds_strategy X <> 3 -> 4 <= ds_level X -> slow_safe X flush /\ Zp_defl_iface.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush)
        /\ ole X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (dblk3 X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (dblk3 X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (dblk3 X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (dblk3 X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (dblk3 X flush) = finish_done -> fin_path (set_status X1 FINISH_STATE))
        /\ (snd (dblk3 X flush) = block_done ->
            flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = lb /\ ole (flush_pending X1)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> R = (set_last_flush (flush_pending X1) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> fin_path (flush_pending X1))))
    /\ (blk_cond X flush = false -> fin_path X).
  Definition body_pathg3 (X : deflate_state) : Prop :=
    ole X /\ (ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg3 X)
    /\ (ds_status X = 113 -> blocks_pathg3 X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ 9 <= ds_w_bits X <= 15 /\ 1 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= lb * 4 /\ ds_lit_bufsize X = lb /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg3 X5)).
  Definition defl_pathg3 (d : deflate_state) : Prop :=
    let s1 := set_last_flush d flush in
    ole d /\ (ds_status d = 42 \/ ds_status d = 113 \/ ds_status d = 666) /\ 0 <= cs_avail_in (ds_strm d) < 2^31
    /\ 0 <= cs_next_in (ds_strm d) <= Z.of_nat (length inp)
    /\ (ds_status d = 666 /\ flush <> 4 -> R = (fst (err_return d Z_STREAM_ERROR), -2))
    /\ (~ (ds_status d = 666 /\ flush <> 4) ->
        0 <= cs_avail_out (ds_strm d) < 2^31 /\ - 2 <= ds_last_flush d <= 5 /\ 0 <= ds_pending d <= lb * 4 /\ ds_lit_bufsize d = lb
        /\ (cs_avail_out (ds_strm d) = 0 -> R = (fst (err_return d Z_BUF_ERROR), -5))
        /\ (cs_avail_out (ds_strm d) <> 0 ->
            (ds_pending d <> 0 ->
             let s2 := flush_pending s1 in
             fp_ok s1 /\ 0 <= ds_status s2 < 1000 /\ ole s2
             /\ (cs_avail_out (ds_strm s2) = 0 -> R = (set_last_flush s2 (-1), 0))
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg3 s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg3 s1)))).
End PathDefs3.
