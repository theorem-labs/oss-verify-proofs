(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateSafe.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 51 of its 98 lines of code are new or changed and 389 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_Model.v of this fuzz target, with its module paths changed. *)
(** * GzDAA.DAA_Model: the model side of deflate_huff and deflate_rle for gzio's ASan proofs

    The ASan twin of the plain [GzDA.DA_Model]'s huff / rle part: the same definitions over the same reference
    model ([Z.DeflateBlk]), so that in a tree holding both overlays each constant here is equal to its plain
    twin by [reflexivity].  [huff_safe] / [rle_safe] are what the machine runs of deflate_huff and deflate_rle
    need, in the shape of the kit's [RefDeflFast6.fast_safe]: a per-trip condition along the model's loop, then
    the tail.  The block_done arm uses [Z.DeflateSafe.bdone_st] / [bdone_ok] directly. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel RefDeflFast1 RefDeflFast6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The block_done arm: what its calls need ([Z.DeflateSafe.bdone_st] is the arm) *)

Definition bd_ok (X : deflate_state) (flush : Z) : Prop :=
  (flush = Z_PARTIAL_FLUSH -> BINV 65536 X /\ ds_pending (tr_align X) <= 65536)
  /\ (flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> BINV 65536 X /\ ds_pending (tr_stored_block X None 0 0) <= 65536)
  /\ (flush = Z_FULL_FLUSH -> ds_hash_size X = 32768 /\ 0 <= ds_lookahead X < 2 ^ 31).

(** ** deflate_huff *)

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

(** ** deflate_rle *)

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
