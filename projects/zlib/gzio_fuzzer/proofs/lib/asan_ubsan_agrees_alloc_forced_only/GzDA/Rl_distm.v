(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflFast6.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 18 of its 36 lines of code are new or changed and 528 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/Rl_distm.v of this fuzz target, with its module paths changed. *)
(** * GzDA.Rl_distm: deflate_rle's match tally, the model side (row 6)

    A run of match_length >= 3 is tallied as a match at distance 1 ([DA_Model.rl_tally]'s first arm,
    [Trees.tr_tally_dist s 1 (match_length - 3)]): the three sym_buf bytes 1, 0, len and the dyn_ltree count
    ([rdist1], in the shape of the kit's [RefDeflFast3.tdist1]), then the dyn_dtree count of d_code 0, the
    lookahead and strstart moved by the run and match_length = 0 ([rdist2]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition rdist1 (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let dist := wrap16 1 in
  let len := wrap8 (ds_match_length X - 3) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 dist)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 (Z.shiftr dist 8))) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 len)) in
  let code := arr_get length_code_a len + 257 in
  set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) code (wrap16 (arr_get (ds_dyn_ltree_fc X) code + 1))).

Definition rdist2 (X : deflate_state) : deflate_state :=
  let dc := arr_get dist_code_a 0 in
  let X1 := set_dyn_dtree_fc X (arr_set (ds_dyn_dtree_fc X) dc (wrap16 (arr_get (ds_dyn_dtree_fc X) dc + 1))) in
  set_match_length (set_strstart (set_lookahead X1 (ds_lookahead X - ds_match_length X)) (ds_strstart X + ds_match_length X)) 0.

Lemma rl_dcode0 : d_code (wrap16 (wrap16 1 - 1)) = arr_get dist_code_a 0.
Proof. reflexivity. Qed.

Lemma rl_tally_dist_eq : forall Y, MIN_MATCH <= ds_match_length Y ->
  fst (rl_tally Y) = rdist2 (rdist1 Y) /\ snd (rl_tally Y) = Z.eqb (ds_sym_next Y + 3) (ds_sym_end Y).
Proof.
  intros Y H. unfold rl_tally. replace (MIN_MATCH <=? ds_match_length Y) with true by (symmetry; apply Z.leb_le; exact H).
  unfold tr_tally_dist, MIN_MATCH, LITERALS. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  rewrite rl_dcode0.
  split.
  - unfold rdist2, rdist1. cbv zeta. dsred. symmetry. mpeel.
  - dsred. f_equal. lia.
Qed.
