(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateSafe.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 69 of its 118 lines of code are new or changed and 1632 lines of the source are left out. *)
(** * GzDA.DA_Model: model side of deflate()'s arms gzio_fuzzer reaches beyond the source's kit

    gzio's gzflush hands deflate() any flush 0..4 (gz_comp; deflateParams adds 5), and gzopen/gzsetparams
    reach the strategies Z_HUFFMAN_ONLY (2), Z_RLE (3) and Z_FIXED (4).  The kit composes deflate() for flush
    0, 4, 5 and strategies 0, 1 only.  This file names, over the reference model ([Z.Deflate], [Z.DeflateBlk]):
    - [bd_st]: deflate()'s block_done arm before its flush_pending ([Deflate.deflate_blocks]): _tr_align at
      Z_PARTIAL_FLUSH, the empty stored block otherwise (but Z_BLOCK), and at Z_FULL_FLUSH CLEAR_HASH and the
      lookahead == 0 reset; [bd_ok], what its calls need;
    - [huff_safe] and [rle_safe]: what the machine runs of deflate_huff and deflate_rle need, in the shape of
      the kit's [RefDeflFast6.fast_safe] (a per-trip condition along the model's loop, then the tail).
      PROVISIONAL: the machine proofs (rows 5, 6) may add conjuncts; any change is posted to . *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel RefDeflFast1 RefDeflFast6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The block_done arm (rows 1-3) *)

Definition bd_reset (s : deflate_state) : deflate_state :=
  if Z.eqb (ds_lookahead s) 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s.

Definition bd_st (X : deflate_state) (flush : Z) : deflate_state :=
  if Z.eqb flush Z_PARTIAL_FLUSH then tr_align X
  else if negb (Z.eqb flush Z_BLOCK) then
    let s := tr_stored_block X None 0 0 in
    if Z.eqb flush Z_FULL_FLUSH then bd_reset (clear_hash s) else s
  else X.

Definition bd_ok (X : deflate_state) (flush : Z) : Prop :=
  (flush = Z_PARTIAL_FLUSH -> BINV 65536 X /\ ds_pending (tr_align X) <= 65536)
  /\ (flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> BINV 65536 X /\ ds_pending (tr_stored_block X None 0 0) <= 65536)
  /\ (flush = Z_FULL_FLUSH -> ds_hash_size X = 32768 /\ 0 <= ds_lookahead X < 2 ^ 31).

(** [bd_st] is deflate_blocks' block_done arm *)
Lemma deflate_blocks_bdone : forall s flush,
  negb (Z.eqb (cs_avail_in (ds_strm s)) 0) || negb (Z.eqb (ds_lookahead s) 0)
  || (negb (Z.eqb flush Z_NO_FLUSH) && negb (Z.eqb (ds_status s) FINISH_STATE)) = true ->
  snd (run_compress_func s flush) = block_done ->
  deflate_blocks s flush =
    (let s2 := flush_pending (bd_st (fst (run_compress_func s flush)) flush) in
     if Z.eqb (cs_avail_out (ds_strm s2)) 0 then (set_last_flush s2 (-1), Some Z_OK) else (s2, None)).
Proof.
  intros s flush HC HB. unfold deflate_blocks. rewrite HC.
  destruct (run_compress_func s flush) as [X b]. cbn [fst snd] in HB |- *. subst b. cbn [block_state_eqb orb].
  unfold bd_st, bd_reset. reflexivity.
Qed.

(** ** deflate_huff (row 5) *)

(** the loop's fill step, as [deflate_huff_body] has it *)
Definition hu_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if Z.eqb (ds_lookahead s) 0 then
    let s := fill_window s in
    if Z.eqb (ds_lookahead s) 0 then
      if Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more)) else (s, Some LBreak)
    else (s, None)
  else (s, None).

Definition huff_trip_ok (ws hs : Z) (s : deflate_state) (flush : Z) : Prop :=
  0 <= ds_lookahead s <= 2 * ws /\ (ds_lookahead s = 0 -> fw_wf ws hs s)
  /\ 0 <= ds_lookahead (fst (hu_fill s flush)) <= 2 * ws
  /\ (snd (hu_fill s flush) = None ->
      let s1 := set_match_length (fst (hu_fill s flush)) 0 in
      trip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
      /\ (snd (st_lit s1) = true -> flush_ok (fst (st_lit s1)) 0)).

Fixpoint huff_loop_ok (ws hs : Z) (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => False
  | S f => huff_trip_ok ws hs s flush
           /\ match snd (deflate_huff_body s flush) with
              | LCont => huff_loop_ok ws hs f (fst (deflate_huff_body s flush)) flush
              | _ => True
              end
  end.

(** the tail of deflate_huff and deflate_rle: insert = 0, then [DeflateBlk.deflate_tail] *)
Definition hr_tail_ok (ws : Z) (s : deflate_state) (flush : Z) : Prop :=
  0 <= ds_strstart s <= 2 * ws /\ 0 <= ds_sym_next s < 2 ^ 31
  /\ (flush = Z_FINISH -> flush_ok (set_insert s 0) 1)
  /\ (flush <> Z_FINISH -> ds_sym_next s <> 0 -> flush_ok (set_insert s 0) 0).

Definition huff_safe (ds : deflate_state) (flush : Z) : Prop :=
  RefDeflFast1.DWF ds /\ huff_loop_ok (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_huff_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => hr_tail_ok (ds_w_size ds) (fst (deflate_huff_loop (lz_fuel ds) ds flush)) flush
     end.

(** ** deflate_rle (row 6) *)

Definition rl_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if Z.leb (ds_lookahead s) MAX_MATCH then
    let s := fill_window s in
    if Z.leb (ds_lookahead s) MAX_MATCH && Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more))
    else if Z.eqb (ds_lookahead s) 0 then (s, Some LBreak)
    else (s, None)
  else (s, None).

(** the run scan: the state after it (match_length set), as [deflate_rle_body] has it *)
Definition rl_scan (s : deflate_state) : deflate_state :=
  let s := set_match_length s 0 in
  if Z.leb MIN_MATCH (ds_lookahead s) && Z.ltb 0 (ds_strstart s) then
    let w := ds_window s in
    let scan := ds_strstart s - 1 in
    let prev := arr_get w scan in
    let '(scan, ok) := rle_cmpk 3%nat w prev scan in
    if ok then
      let strend := ds_strstart s + MAX_MATCH in
      let scan := rle_cmp_loop 33%nat w prev scan strend in
      let s := set_match_length s (MAX_MATCH - (strend - scan)) in
      if Z.ltb (ds_lookahead s) (ds_match_length s) then set_match_length s (ds_lookahead s) else s
    else s
  else s.

(** the tally step: a match at distance 1, or a literal *)
Definition rl_tally (s : deflate_state) : deflate_state * bool :=
  if Z.leb MIN_MATCH (ds_match_length s) then
    let '(s, bflush) := tr_tally_dist s 1 (ds_match_length s - MIN_MATCH) in
    let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
    let s := set_strstart s (ds_strstart s + ds_match_length s) in
    (set_match_length s 0, bflush)
  else st_lit s.

Definition rle_trip_ok (ws hs : Z) (s : deflate_state) (flush : Z) : Prop :=
  0 <= ds_lookahead s <= 2 * ws /\ (ds_lookahead s <= MAX_MATCH -> fw_wf ws hs s)
  /\ 0 <= ds_lookahead (fst (rl_fill s flush)) <= 2 * ws
  /\ (snd (rl_fill s flush) = None ->
      let s1 := fst (rl_fill s flush) in
      let s2 := rl_scan s1 in
      trip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
      /\ (MIN_MATCH <= ds_lookahead s1 -> 0 < ds_strstart s1 -> ds_strstart s1 + MAX_MATCH < 2 * ws)
      /\ trip_inv s2
      /\ (MIN_MATCH <= ds_match_length s2 ->
          ds_match_length s2 <= ds_lookahead s2 /\ ds_strstart s2 + ds_match_length s2 <= 2 * ws)
      /\ (snd (rl_tally s2) = true -> flush_ok (fst (rl_tally s2)) 0)).

Fixpoint rle_loop_ok (ws hs : Z) (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => False
  | S f => rle_trip_ok ws hs s flush
           /\ match snd (deflate_rle_body s flush) with
              | LCont => rle_loop_ok ws hs f (fst (deflate_rle_body s flush)) flush
              | _ => True
              end
  end.

Definition rle_safe (ds : deflate_state) (flush : Z) : Prop :=
  RefDeflFast1.DWF ds /\ rle_loop_ok (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_rle_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => hr_tail_ok (ds_w_size ds) (fst (deflate_rle_loop (lz_fuel ds) ds flush)) flush
     end.
