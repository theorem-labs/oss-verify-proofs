(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflFast6 RefDeflSlow6 RefDeflSafeS RefDeflSafeI2 BoundFw BoundSlow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zp_defl_iface Zg_fast_fe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition din_tieg (inp : list Z) (d : deflate_state) : Prop :=
  cs_input (ds_strm d) = arr_of_list inp /\ Forall (fun b => 0 <= b < 256) inp.

Definition dblk2 (X : deflate_state) (flush : Z) : deflate_state * block_state :=
  if ds_level X <=? 3 then deflate_fast X flush else deflate_slow X flush.

Lemma dblk2_fast : forall X flush, 1 <= ds_level X <= 3 -> dblk2 X flush = deflate_fast X flush.
Proof.
  intros X flush E. unfold dblk2.
  replace (ds_level X <=? 3) with true by (symmetry; apply Z.leb_le; lia). cbv iota. reflexivity.
Qed.

Lemma dblk2_slow : forall X flush, 4 <= ds_level X -> dblk2 X flush = deflate_slow X flush.
Proof.
  intros X flush E. unfold dblk2.
  replace (ds_level X <=? 3) with false by (symmetry; apply Z.leb_gt; lia). cbv iota. reflexivity.
Qed.

Definition blk_cond (X : deflate_state) (flush : Z) : bool :=
  negb (Z.eqb (cs_avail_in (ds_strm X)) 0) || negb (Z.eqb (ds_lookahead X) 0)
  || (negb (Z.eqb flush Z_NO_FLUSH) && negb (Z.eqb (ds_status X) FINISH_STATE)).

Section PathDefs2.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).

  Variables (ws hs lb : Z).

  Definition ole (X : deflate_state) : Prop :=
    (length (cs_out_rev (ds_strm X)) <= length (cs_out_rev (ds_strm (fst R))))%nat /\ fwT (fst R) = fwT X.

  Definition fin_path (X : deflate_state) : Prop :=
    ole X /\ - 2 <= ds_wrap X <= 2 /\ ds_wrap X <> 2
    /\ (flush <> 4 -> R = (X, 0))
    /\ (flush = 4 -> ds_wrap X <= 0 -> R = (X, 1))
    /\ (flush = 4 -> 0 < ds_wrap X ->
        let s2 := flush_pending (put_adler X) in
        0 <= ds_pending X /\ ds_pending X + 4 <= lb * 4 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = lb
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
        /\ ds_wrap s2 = ds_wrap X /\ 0 <= ds_pending s2 < 2^64 /\ ole s2
        /\ (ds_pending s2 = 0 -> R = (set_wrap s2 (- ds_wrap s2), 1))
        /\ (ds_pending s2 <> 0 -> R = (set_wrap s2 (- ds_wrap s2), 0))).

  Definition blocks_pathg2 (X : deflate_state) : Prop :=
    ole X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ (blk_cond X flush = true ->
        let X1 := fst (dblk2 X flush) in
        1 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ din_tieg inp X
        /\ ds_w_size X = ws /\ ds_hash_size X = hs /\ ds_lit_bufsize X = lb /\ ds_wrap X <> 2
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
        /\ (4 <= ds_level X -> slow_safe X flush /\ Zp_defl_iface.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush)
        /\ ole X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (dblk2 X flush) = finish_done -> fin_path (set_status X1 FINISH_STATE))
        /\ (snd (dblk2 X flush) = block_done ->
            flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = lb /\ ole (flush_pending X1)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> R = (set_last_flush (flush_pending X1) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> fin_path (flush_pending X1))))
    /\ (blk_cond X flush = false -> fin_path X).

  Definition body_pathg2 (X : deflate_state) : Prop :=
    ole X /\ (ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg2 X)
    /\ (ds_status X = 113 -> blocks_pathg2 X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ 9 <= ds_w_bits X <= 15 /\ 1 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= lb * 4 /\ ds_lit_bufsize X = lb /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg2 X5)).

  Definition defl_pathg2 (d : deflate_state) : Prop :=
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
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg2 s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg2 s1)))).
End PathDefs2.

Lemma ole_strm : forall (R : deflate_state * Z) X, ds_strm (fst R) = ds_strm X -> ole R X.
Proof. intros R X E. unfold ole, fwT. rewrite E. split; [lia| reflexivity]. Qed.

Lemma ole_step : forall (R : deflate_state * Z) X Y, OUTLE X Y -> fwT Y = fwT X -> ole R Y -> ole R X.
Proof. intros R X Y O E [H1 H2]. pose proof (OUTLE_len _ _ O). split; [lia| rewrite H2; exact E]. Qed.

Lemma fwT_flush_pending : forall s, fwT (flush_pending s) = fwT s.
Proof. intros s. exact (proj2 (proj2 (proj2 (proj2 (CF_fields _ _ (CF_flush_pending s)))))). Qed.
Lemma fwT_put_adler : forall s, fwT (put_adler s) = fwT s. Proof. reflexivity. Qed.
Lemma ole_err : forall s e rc, ole (fst (err_return s e), rc) s.
Proof. intros s e rc. unfold ole, fwT, err_return. cbn [fst]. split; [apply Nat.le_refl| reflexivity]. Qed.
