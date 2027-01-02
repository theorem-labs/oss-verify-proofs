(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeS.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 5 of its 628 lines of code are new or changed and 4 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored7.RefDeflStored3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored7.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeS () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored76so_inv00C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored76vi_strC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored75vi_bsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored76vi_wszI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored76vi_insC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored76vi_matC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_matchesC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored75vi_niC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored78vi_inlenC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored75vi_aiC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z3eqbI47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_block_startC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;set_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface9arr_sliceC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk3MINC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCds_pending_buf_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cs_total_outI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_out_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm00K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool01C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z8leb_specI47Corelib4Init9Datatypes8BoolSpec00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflSafeSAslice_input_bytesC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr03C46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored76so_inv01K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflSafeS=arr_upd_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflSafeSBslice_window_bytesC56Stdlib6ZArith6BinInt1Z8ltb_specC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored1<arr_blit_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface4parrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored5:ins_add_eqK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored57ins_addC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored67st_wupdC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflSafeS9bits_same".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).






Record st_entry (s : deflate_state) : Prop := {
  se_inv : so_inv s;
  se_pend : ds_pending s = 0;
  se_pout : ds_pending_out s = 0;
  se_bibuf : 0 <= ds_bi_buf s < 2 ^ 16;
  se_pbs : ds_pending_buf_size s = ds_lit_bufsize s * 4;
  se_ao : 0 <= cs_avail_out (ds_strm s) < 2 ^ 32 }.


Definition TI (s : deflate_state) : Prop := st_entry s.





Lemma byte_list_slice : forall (a : arr) ofs n,
  (forall i, ofs <= i < ofs + n -> 0 <= arr_get a i < 256) ->
  forall b, In b (arr_slice a ofs n) -> 0 <= b < 256.
Proof. intros a ofs n H b Hb. exact (arr_slice_In a ofs n b H Hb). Qed.

Lemma arr_upd_bytes : forall (w : arr) ofs (l : list Z) (N : Z),
  (forall j, 0 <= j < N -> 0 <= arr_get w j < 256) ->
  (forall b, In b l -> 0 <= b < 256) ->
  forall j, 0 <= j < N -> 0 <= arr_get (arr_upd w ofs l) j < 256.
Proof.
  intros w ofs l N Hw Hl j Hj. rewrite (arr_get_upd l w ofs j 0).
  destruct (_ && _) eqn:E; [| apply Hw; exact Hj].
  apply Bool.andb_true_iff in E. destruct E as [E _]. apply Bool.andb_true_iff in E. destruct E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  apply Hl. apply nth_In. unfold zlength in E2. lia.
Qed.

Lemma arr_slice_bytes : forall (a : arr) ofs n,
  (forall i, ofs <= i < ofs + n -> 0 <= arr_get a i < 256) ->
  forall b, In b (arr_slice a ofs n) -> 0 <= b < 256.
Proof. intros. eapply arr_slice_In; eassumption. Qed.





Lemma sb_hdr_eq' : forall s, 0 <= ds_bi_valid s <= 16 -> tsb_hP s + 4 = ds_pending s + sb_hdr s.
Proof.
  intros s H. unfold tsb_hP, sb_hdr. rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.leb_spec (ds_bi_valid s) 5); [| destruct (Z.leb_spec (ds_bi_valid s) 13)];
    (Z.to_euclidean_division_equations; lia).
Qed.


Lemma tsb_none_facts : forall s last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  let s1 := tr_stored_block s None 0 last in
  ds_pending s1 = ds_pending s + sb_hdr s /\ ds_bi_valid s1 = 0 /\ ds_bi_buf s1 = 0
  /\ ds_pending_out s1 = ds_pending_out s /\ ds_strm s1 = ds_strm s /\ ds_window s1 = ds_window s
  /\ ds_lit_bufsize s1 = ds_lit_bufsize s /\ ds_pending_buf_size s1 = ds_pending_buf_size s
  /\ ds_w_size s1 = ds_w_size s /\ ds_strstart s1 = ds_strstart s /\ ds_block_start s1 = ds_block_start s
  /\ ds_insert s1 = ds_insert s /\ ds_matches s1 = ds_matches s /\ ds_high_water s1 = ds_high_water s
  /\ ds_window_size s1 = ds_window_size s /\ ds_wrap s1 = ds_wrap s /\ ds_hash_size s1 = ds_hash_size s.
Proof.
  intros s last Hbv Hbb s1. subst s1. rewrite (tr_stored_block_eq s None 0 last Hbv Hbb).
  pose proof (sb_hdr_eq' s Hbv) as E.
  unfold tsb_tail, upd4. cbn [negb Z.eqb]. dsred. repeat split; try reflexivity. lia.
Qed.


Lemma sb_patch_facts : forall s len,
  let s1 := sb_patch s len in
  ds_pending s1 = ds_pending s /\ ds_bi_valid s1 = ds_bi_valid s /\ ds_bi_buf s1 = ds_bi_buf s
  /\ ds_pending_out s1 = ds_pending_out s /\ ds_strm s1 = ds_strm s /\ ds_window s1 = ds_window s
  /\ ds_lit_bufsize s1 = ds_lit_bufsize s /\ ds_pending_buf_size s1 = ds_pending_buf_size s
  /\ ds_w_size s1 = ds_w_size s /\ ds_strstart s1 = ds_strstart s /\ ds_block_start s1 = ds_block_start s
  /\ ds_insert s1 = ds_insert s /\ ds_matches s1 = ds_matches s /\ ds_high_water s1 = ds_high_water s
  /\ ds_window_size s1 = ds_window_size s /\ ds_wrap s1 = ds_wrap s /\ ds_hash_size s1 = ds_hash_size s.
Proof. intros s len s1. subst s1. unfold sb_patch. dsred. repeat split; reflexivity. Qed.


Lemma tr_flush_bits_0 : forall s, ds_bi_valid s = 0 -> tr_flush_bits s = s.
Proof.
  intros s H. unfold tr_flush_bits, bi_flush. rewrite H. reflexivity.
Qed.

Lemma fp_len_all : forall s, 0 <= ds_pending s <= cs_avail_out (ds_strm s) -> ds_pending s < 2 ^ 32 -> fp_len s = ds_pending s.
Proof.
  intros s H H2. unfold fp_len. rewrite wrap32_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (ds_pending s)); lia.
Qed.


Lemma fp_tail_facts : forall s len, len = ds_pending s ->
  let s1 := fp_tail s len in
  ds_pending s1 = 0 /\ ds_pending_out s1 = 0 /\ ds_bi_valid s1 = ds_bi_valid s /\ ds_bi_buf s1 = ds_bi_buf s
  /\ cs_avail_out (ds_strm s1) = cs_avail_out (ds_strm s) - len
  /\ cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s) /\ cs_next_in (ds_strm s1) = cs_next_in (ds_strm s)
  /\ cs_input (ds_strm s1) = cs_input (ds_strm s) /\ cs_total_in (ds_strm s1) = cs_total_in (ds_strm s)
  /\ cs_total_out (ds_strm s1) = wrap64 (cs_total_out (ds_strm s) + len) /\ cs_adler (ds_strm s1) = cs_adler (ds_strm s)
  /\ Z.of_nat (length (cs_out_rev (ds_strm s1))) = Z.of_nat (length (cs_out_rev (ds_strm s))) + Z.max 0 len
  /\ ds_window s1 = ds_window s
  /\ ds_lit_bufsize s1 = ds_lit_bufsize s /\ ds_pending_buf_size s1 = ds_pending_buf_size s
  /\ ds_w_size s1 = ds_w_size s /\ ds_strstart s1 = ds_strstart s /\ ds_block_start s1 = ds_block_start s
  /\ ds_insert s1 = ds_insert s /\ ds_matches s1 = ds_matches s /\ ds_high_water s1 = ds_high_water s
  /\ ds_window_size s1 = ds_window_size s /\ ds_wrap s1 = ds_wrap s /\ ds_hash_size s1 = ds_hash_size s.
Proof.
  intros s len Hl s1. subst s1. unfold fp_tail. rewrite <- Hl, Z.sub_diag. cbn [Z.eqb]. unfold cs_emit. dsred.
  repeat split; try reflexivity; try lia.
  rewrite List.rev_append_rev, List.length_app, List.length_rev. unfold arr_slice. rewrite arr_slice_nat_length. lia.
Qed.





Definition lz_same (a b : deflate_state) : Prop :=
  ds_window b = ds_window a /\ ds_lit_bufsize b = ds_lit_bufsize a /\ ds_pending_buf_size b = ds_pending_buf_size a
  /\ ds_w_size b = ds_w_size a /\ ds_strstart b = ds_strstart a /\ ds_block_start b = ds_block_start a
  /\ ds_insert b = ds_insert a /\ ds_matches b = ds_matches a /\ ds_high_water b = ds_high_water a
  /\ ds_window_size b = ds_window_size a /\ ds_wrap b = ds_wrap a /\ ds_hash_size b = ds_hash_size a.

Definition in_same (a b : cstrm) : Prop :=
  cs_avail_in b = cs_avail_in a /\ cs_next_in b = cs_next_in a /\ cs_input b = cs_input a
  /\ cs_total_in b = cs_total_in a /\ cs_adler b = cs_adler a.

Lemma lz_same_refl : forall a, lz_same a a.
Proof. intros a. repeat split; reflexivity. Qed.
Lemma in_same_refl : forall a, in_same a a.
Proof. intros a. repeat split; reflexivity. Qed.

Lemma lz_same_trans : forall a b c, lz_same a b -> lz_same b c -> lz_same a c.
Proof.
  intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
  unfold lz_same. rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12. repeat split; assumption.
Qed.
Lemma in_same_trans : forall a b c, in_same a b -> in_same b c -> in_same a c.
Proof.
  intros a b c (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5).
  unfold in_same. rewrite B1, B2, B3, B4, B5. repeat split; assumption.
Qed.

Lemma so_inv_transport : forall a b, so_inv a -> lz_same a b -> in_same (ds_strm a) (ds_strm b) ->
  0 <= cs_total_out (ds_strm b) < 2 ^ 64 -> 0 <= ds_bi_valid b <= 16 -> so_inv b.
Proof.
  intros a b HV (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12) (B1 & B2 & B3 & B4 & B5) Hto Hbv.
  destruct HV. constructor; rewrite ?A1, ?A2, ?A3, ?A4, ?A5, ?A6, ?A7, ?A8, ?A9, ?A10, ?A11, ?A12, ?B1, ?B2, ?B3, ?B4, ?B5; try assumption.
Qed.

Lemma tsb_none_same : forall s last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  lz_same s (tr_stored_block s None 0 last) /\ ds_strm (tr_stored_block s None 0 last) = ds_strm s.
Proof.
  intros s last Hbv Hbb. pose proof (tsb_none_facts s last Hbv Hbb) as F. cbv zeta in F.
  destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17).
  split; [| exact F5]. unfold lz_same. repeat split; assumption.
Qed.

Lemma sb_patch_same : forall s len, lz_same s (sb_patch s len) /\ ds_strm (sb_patch s len) = ds_strm s.
Proof. intros s len. unfold lz_same, sb_patch. dsred. repeat split; reflexivity. Qed.

Lemma fp_tail_same : forall s len, lz_same s (fp_tail s len) /\ in_same (ds_strm s) (ds_strm (fp_tail s len)).
Proof. intros s len. unfold lz_same, in_same, fp_tail. destruct (_ =? 0); dsred; repeat split; reflexivity. Qed.





Lemma st_emit1_eq' : forall s flush,
  st_emit1 s flush
  = (let X3 := tr_flush_bits (sb_patch (tr_stored_block s None 0 (sb_lastv s flush)) (sb_len s)) in
     if fp_len X3 =? 0 then X3 else fp_tail X3 (fp_len X3)).
Proof. intros. unfold st_emit1. rewrite flush_pending_eq. reflexivity. Qed.

Lemma emit1_facts : forall s flush, TI s -> sb_hdr s <= cs_avail_out (ds_strm s) ->
  let s4 := st_emit1 s flush in
  lz_same s s4 /\ in_same (ds_strm s) (ds_strm s4)
  /\ ds_pending s4 = 0 /\ ds_pending_out s4 = 0 /\ ds_bi_valid s4 = 0 /\ ds_bi_buf s4 = 0
  /\ cs_avail_out (ds_strm s4) = cs_avail_out (ds_strm s) - sb_hdr s
  /\ 0 <= cs_total_out (ds_strm s4) < 2 ^ 64
  /\ Z.of_nat (length (cs_out_rev (ds_strm s4))) = Z.of_nat (length (cs_out_rev (ds_strm s))) + sb_hdr s
  /\ 5 <= sb_hdr s <= 7.
Proof.
  intros s flush [HV Hp Hpo Hbb Hpbs Hao] Hh s4. subst s4. rewrite st_emit1_eq'. cbv zeta.
  pose proof (vi_bv _ HV) as Hbv. pose proof (sb_hdr_eq s Hbv) as [Eh Hhr]. rewrite <- Eh in Hhr.
  pose proof (tsb_none_facts s (sb_lastv s flush) Hbv Hbb) as F. cbv zeta in F.
  destruct F as (F1 & F2 & F3 & F4 & F5 & _).
  pose proof (tsb_none_same s (sb_lastv s flush) Hbv Hbb) as [S1 _].
  revert F1 F2 F3 F4 F5 S1. generalize (tr_stored_block s None 0 (sb_lastv s flush)). intros X1 F1 F2 F3 F4 F5 S1.
  pose proof (sb_patch_facts X1 (sb_len s)) as G. cbv zeta in G. destruct G as (G1 & G2 & G3 & G4 & G5 & _).
  pose proof (sb_patch_same X1 (sb_len s)) as [S2 _].
  revert G1 G2 G3 G4 G5 S2. generalize (sb_patch X1 (sb_len s)). intros X2 G1 G2 G3 G4 G5 S2.
  rewrite (tr_flush_bits_0 X2) by (rewrite G2; exact F2).
  assert (EP : ds_pending X2 = sb_hdr s) by (rewrite G1, F1, Hp; lia).
  rewrite (fp_len_all X2) by (rewrite ?EP, ?G5, ?F5; lia).
  replace (ds_pending X2 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite EP; lia).
  pose proof (fp_tail_facts X2 (ds_pending X2) eq_refl) as K. cbv zeta in K.
  destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & _).
  pose proof (fp_tail_same X2 (ds_pending X2)) as [S3 S3'].
  split; [exact (lz_same_trans _ _ _ (lz_same_trans _ _ _ S1 S2) S3)|].
  split; [rewrite <- F5, <- G5; exact S3'|].
  split; [exact K1|]. split; [exact K2|]. split; [rewrite K3, G2; exact F2|]. split; [rewrite K4, G3; exact F3|].
  split; [rewrite K5, G5, F5, EP; reflexivity|].
  split; [rewrite K10; apply wrap64_range|].
  split; [rewrite K12, G5, F5, EP; lia | exact Hhr].
Qed.





Lemma lcopy_facts : forall s len, 0 <= len ->
  let s5 := st_lcopy s len in
  in_same (ds_strm s) (ds_strm s5)
  /\ ds_pending s5 = ds_pending s /\ ds_pending_out s5 = ds_pending_out s /\ ds_bi_valid s5 = ds_bi_valid s /\ ds_bi_buf s5 = ds_bi_buf s
  /\ cs_avail_out (ds_strm s5) = cs_avail_out (ds_strm s) - len
  /\ 0 <= cs_total_out (ds_strm s5) < 2 ^ 64
  /\ Z.of_nat (length (cs_out_rev (ds_strm s5))) = Z.of_nat (length (cs_out_rev (ds_strm s))) + len
  /\ ds_block_start s5 = ds_block_start s + len
  /\ ds_window s5 = ds_window s /\ ds_lit_bufsize s5 = ds_lit_bufsize s /\ ds_pending_buf_size s5 = ds_pending_buf_size s
  /\ ds_w_size s5 = ds_w_size s /\ ds_strstart s5 = ds_strstart s
  /\ ds_insert s5 = ds_insert s /\ ds_matches s5 = ds_matches s /\ ds_high_water s5 = ds_high_water s
  /\ ds_window_size s5 = ds_window_size s /\ ds_wrap s5 = ds_wrap s /\ ds_hash_size s5 = ds_hash_size s.
Proof.
  intros s len Hlen s5. subst s5. unfold st_lcopy, in_same, cs_emit. dsred.
  repeat split; try reflexivity; try lia; try apply wrap64_range.
  rewrite List.rev_append_rev, List.length_app, List.length_rev. unfold arr_slice. rewrite arr_slice_nat_length. lia.
Qed.

Lemma lcopy_so_inv : forall s len, so_inv s -> 0 <= len -> ds_block_start s + len <= ds_strstart s -> so_inv (st_lcopy s len).
Proof.
  intros s len HV Hlen Hbs. destruct HV. unfold st_lcopy, cs_emit. constructor; dsred; try assumption; try lia.
  apply wrap64_range.
Qed.

Lemma rdo_facts : forall s n, 0 < n <= cs_avail_in (ds_strm s) ->
  let s6 := st_rdo s n in
  lz_same s s6
  /\ ds_pending s6 = ds_pending s /\ ds_pending_out s6 = ds_pending_out s /\ ds_bi_valid s6 = ds_bi_valid s /\ ds_bi_buf s6 = ds_bi_buf s
  /\ cs_avail_out (ds_strm s6) = cs_avail_out (ds_strm s) - n
  /\ cs_avail_in (ds_strm s6) = cs_avail_in (ds_strm s) - n /\ cs_next_in (ds_strm s6) = cs_next_in (ds_strm s) + n
  /\ cs_input (ds_strm s6) = cs_input (ds_strm s)
  /\ 0 <= cs_total_in (ds_strm s6) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm s6) < 2 ^ 64
  /\ Z.of_nat (length (cs_out_rev (ds_strm s6))) = Z.of_nat (length (cs_out_rev (ds_strm s))) + n
  /\ cs_adler (ds_strm s6) = (if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)
                             else if ds_wrap s =? 2 then crc32_upd (cs_adler (ds_strm s)) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)
                             else cs_adler (ds_strm s)).
Proof.
  intros s n Hn s6. subst s6. rewrite (st_rdo_eq s n Hn). unfold st_rbfin, rb_mid, lz_same, cs_emit. cbv zeta.
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred;
    (repeat split; try reflexivity; try lia; try apply wrap64_range;
     rewrite List.rev_append_rev, List.length_app, List.length_rev; unfold arr_slice; rewrite arr_slice_nat_length; lia).
Qed.

Lemma adler_range_upd : forall s n,
  so_inv s -> 0 < n <= cs_avail_in (ds_strm s) ->
  1 <= ds_wrap s ->
  0 <= (if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)
        else if ds_wrap s =? 2 then crc32_upd (cs_adler (ds_strm s)) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)
        else cs_adler (ds_strm s)) < 2 ^ 64.
Proof.
  intros s n HV Hn Hw. pose proof (vi_ib _ HV) as Vib. pose proof (vi_ni _ HV) as Vni. pose proof (vi_inlen _ HV) as Vinlen.
  assert (Hb : forall b, In b (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n) -> 0 <= b < 256).
  { intros b Hb. eapply arr_slice_In; [| exact Hb]. intros i Hi. apply Vib. lia. }
  destruct (Z.eqb_spec (ds_wrap s) 1); [apply adler32_upd_range; exact Hb|].
  destruct (Z.eqb_spec (ds_wrap s) 2); [pose proof (crc32_upd_range (cs_adler (ds_strm s)) _ Hb); lia|].
  apply (vi_ad _ HV). exact Hw.
Qed.

Lemma rdo_so_inv : forall s n, so_inv s -> 0 < n <= cs_avail_in (ds_strm s) -> so_inv (st_rdo s n).
Proof.
  intros s n HV Hn. pose proof (rdo_facts s n Hn) as F. cbv zeta in F.
  destruct F as (S1 & _ & _ & F3 & _ & _ & F6 & F7 & F8 & F9 & F10 & _ & F12).
  pose proof (adler_range_upd s n HV Hn) as Had. rewrite <- F12 in Had.
  destruct S1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  pose proof HV as HV'. destruct HV.
  constructor; rewrite ?A1, ?A2, ?A3, ?A4, ?A5, ?A6, ?A7, ?A8, ?A9, ?A10, ?A11, ?A12, ?F3, ?F6, ?F7, ?F8; try assumption; try lia.
Qed.

Lemma st_rdo_0' : forall s, st_rdo s 0 = s.
Proof. reflexivity. Qed.





Lemma sb_left_eq : forall s, so_inv s -> ds_w_size s <= 32768 -> sb_left s = ds_strstart s - ds_block_start s.
Proof.
  intros s HV Hws. pose proof (vi_str _ HV). pose proof (vi_bs _ HV).
  unfold sb_left. rewrite wrap32_mod. apply Z.mod_small. lia.
Qed.


Lemma copy_facts : forall s4 left len, so_inv s4 -> 0 <= left -> left = ds_strstart s4 - ds_block_start s4 -> 0 <= len ->
  let s5 := fst (st_copy s4 left len) in
  let n2 := snd (st_copy s4 left len) in
  so_inv s5 /\ in_same (ds_strm s4) (ds_strm s5)
  /\ ds_pending s5 = ds_pending s4 /\ ds_pending_out s5 = ds_pending_out s4 /\ ds_bi_valid s5 = ds_bi_valid s4 /\ ds_bi_buf s5 = ds_bi_buf s4
  /\ cs_avail_out (ds_strm s5) = cs_avail_out (ds_strm s4) - (len - n2)
  /\ Z.of_nat (length (cs_out_rev (ds_strm s5))) = Z.of_nat (length (cs_out_rev (ds_strm s4))) + (len - n2)
  /\ 0 <= n2 <= len /\ (left = 0 -> n2 = len) /\ (left <> 0 -> n2 = len - lc_len left len /\ (n2 <> 0 -> n2 = len - left))
  /\ ds_block_start s4 <= ds_block_start s5 <= ds_strstart s5
  /\ ds_window s5 = ds_window s4 /\ ds_lit_bufsize s5 = ds_lit_bufsize s4 /\ ds_pending_buf_size s5 = ds_pending_buf_size s4
  /\ ds_w_size s5 = ds_w_size s4 /\ ds_strstart s5 = ds_strstart s4
  /\ ds_insert s5 = ds_insert s4 /\ ds_matches s5 = ds_matches s4 /\ ds_high_water s5 = ds_high_water s4
  /\ ds_window_size s5 = ds_window_size s4 /\ ds_wrap s5 = ds_wrap s4 /\ ds_hash_size s5 = ds_hash_size s4.
Proof.
  intros s4 left len HV Hl0 Hleft Hlen s5 n2. subst s5 n2. unfold st_copy.
  pose proof (vi_bs _ HV) as Vbs.
  destruct (Z.eqb_spec left 0) as [Hz|Hnz]; cbn [negb fst snd].
  - split; [exact HV|]. split; [apply in_same_refl|]. repeat split; try reflexivity; try lia.
  - assert (Hlc : 0 <= lc_len left len <= len /\ lc_len left len <= left /\ (len - lc_len left len <> 0 -> lc_len left len = left)).
    { unfold lc_len. destruct (Z.ltb_spec len left); lia. }
    pose proof (lcopy_facts s4 (lc_len left len) ltac:(lia)) as F. cbv zeta in F.
    destruct F as (F0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19).
    split; [apply lcopy_so_inv; [exact HV | lia | lia]|].
    split; [exact F0|].
    rewrite F1, F2, F3, F4, F5, F7, F8, F13. repeat split; try reflexivity; try assumption; try lia.
Qed.


Lemma trip_facts : forall s flush, TI s -> ds_w_size s <= 32768 -> sb_hdr s <= cs_avail_out (ds_strm s) ->
  let s' := st_trip s flush in
  TI s' /\ lz_same s (set_block_start s' (ds_block_start s))
  /\ ds_block_start s <= ds_block_start s' <= ds_strstart s'
  /\ cs_input (ds_strm s') = cs_input (ds_strm s)
  /\ cs_avail_in (ds_strm s') + cs_next_in (ds_strm s') = cs_avail_in (ds_strm s) + cs_next_in (ds_strm s)
  /\ 0 <= cs_avail_in (ds_strm s') <= cs_avail_in (ds_strm s)
  /\ 0 <= cs_avail_out (ds_strm s') <= cs_avail_out (ds_strm s) - 5
  /\ Z.of_nat (length (cs_out_rev (ds_strm s'))) + cs_avail_out (ds_strm s')
     = Z.of_nat (length (cs_out_rev (ds_strm s))) + cs_avail_out (ds_strm s)
  /\ ds_bi_valid s' = 0.
Proof.
  intros s flush HT Hws Hh s'. pose proof HT as [HV Hp Hpo Hbb Hpbs Hao].
  pose proof (vi_ai _ HV) as Vai. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr.
  pose proof (sb_left_eq s HV Hws) as Eleft. pose proof (sb_left_range s) as Hleft.
  pose proof (sb_len_range s ltac:(lia) Hh) as (Hlen & Hlen2 & Hlen3).
  pose proof (sb_len1_eq s ltac:(lia)) as (_ & _ & Hlen1).
  pose proof (emit1_facts s flush HT Hh) as E. cbv zeta in E.
  destruct E as (S4 & I4 & P4 & PO4 & BV4 & BB4 & AO4 & TO4 & OL4 & Hhr).
  subst s'. unfold st_trip. cbv zeta.
  revert S4 I4 P4 PO4 BV4 BB4 AO4 TO4 OL4. generalize (st_emit1 s flush). intros s4 S4 I4 P4 PO4 BV4 BB4 AO4 TO4 OL4.
  pose proof S4 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  pose proof I4 as (B1 & B2 & B3 & B4 & B5).
  assert (HV4 : so_inv s4) by (apply (so_inv_transport s s4 HV S4 I4 TO4); rewrite BV4; lia).
  pose proof (copy_facts s4 (sb_left s) (sb_len s) HV4 ltac:(lia) ltac:(rewrite A5, A6; exact Eleft) ltac:(lia)) as C. cbv zeta in C.
  revert C. generalize (snd (st_copy s4 (sb_left s) (sb_len s))) as n2. generalize (fst (st_copy s4 (sb_left s) (sb_len s))) as s5.
  intros s5 n2 (HV5 & I5 & P5 & PO5 & BV5 & BB5 & AO5 & OL5 & Hn2 & Hz & Hnz & Hbs5 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
  pose proof I5 as (D1 & D2 & D3 & D4 & D5).
  assert (Hn2ai : n2 <= cs_avail_in (ds_strm s5)).
  { rewrite D1, B1. destruct (Z.eq_dec (sb_left s) 0) as [Hl|Hl]; [rewrite (Hz Hl); lia|].
    destruct (Hnz Hl) as [E1 E2]. destruct (Z.eq_dec n2 0); [lia|]. pose proof (E2 ltac:(assumption)). lia. }
  destruct (Z.eq_dec n2 0) as [En|En].
  - rewrite En, st_rdo_0'.
    split. { constructor; [exact HV5 | rewrite P5; exact P4 | rewrite PO5; exact PO4 | rewrite BB5, BB4; lia | rewrite C3, C2, A2, A3; exact Hpbs | rewrite AO5, AO4; lia]. }
    split. { unfold lz_same. dsred. rewrite C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, A1, A2, A3, A4, A5, A7, A8, A9, A10, A11, A12. repeat split; reflexivity. }
    split; [lia|].
    split; [rewrite D3, B3; reflexivity|]. split; [rewrite D1, D2, B1, B2; reflexivity|]. split; [rewrite D1, B1; lia|].
    split; [rewrite AO5, AO4; lia|]. split; [rewrite OL5, AO5, OL4, AO4; lia | rewrite BV5; exact BV4].
  - pose proof (rdo_facts s5 n2 ltac:(lia)) as R. cbv zeta in R.
    destruct R as (S6 & P6 & PO6 & BV6 & BB6 & AO6 & AI6 & NI6 & IN6 & TI6 & TO6 & OL6 & AD6).
    pose proof (rdo_so_inv s5 n2 HV5 ltac:(lia)) as HV6.
    revert S6 P6 PO6 BV6 BB6 AO6 AI6 NI6 IN6 TI6 TO6 OL6 AD6 HV6. generalize (st_rdo s5 n2). intros s6 S6 P6 PO6 BV6 BB6 AO6 AI6 NI6 IN6 TI6 TO6 OL6 AD6 HV6.
    pose proof S6 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12).
    split. { constructor; [exact HV6 | rewrite P6, P5; exact P4 | rewrite PO6, PO5; exact PO4 | rewrite BB6, BB5, BB4; lia | rewrite G3, G2, C3, C2, A2, A3; exact Hpbs | rewrite AO6, AO5, AO4; lia]. }
    split. { unfold lz_same. dsred. rewrite G1, G2, G3, G4, G5, G7, G8, G9, G10, G11, G12, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, A1, A2, A3, A4, A5, A7, A8, A9, A10, A11, A12. repeat split; reflexivity. }
    split; [lia|].
    split; [rewrite IN6, D3, B3; reflexivity|]. split; [rewrite AI6, NI6, D1, D2, B1, B2; lia|]. split; [rewrite AI6, D1, B1; lia|].
    split; [rewrite AO6, AO5, AO4; lia|]. split; [rewrite OL6, AO6, OL5, AO5, OL4, AO4; lia | rewrite BV6, BV5; exact BV4].
Qed.

Lemma so_trip_ok_TI : forall s flush mb, TI s -> ds_w_size s <= 32768 -> so_trip_ok s flush mb.
Proof.
  intros s flush mb HT Hws. pose proof HT as [HV Hp Hpo Hbb Hpbs Hao].
  pose proof (vi_ai _ HV) as Vai. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr. pose proof (vi_bv _ HV) as Vbv.
  pose proof (vi_pbs _ HV) as Vpbs. pose proof (vi_to _ HV) as Vto.
  split; [exact HV|]. intros Hb.
  assert (Hh : sb_hdr s <= cs_avail_out (ds_strm s)).
  { unfold sb_broke in Hb. apply Bool.orb_false_elim in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb. exact Hb. }
  pose proof (sb_left_eq s HV Hws) as Eleft. pose proof (sb_left_range s) as Hleft.
  pose proof (sb_len_range s ltac:(lia) Hh) as (Hlen & Hlen2 & Hlen3).
  pose proof (sb_len1_eq s ltac:(lia)) as (_ & _ & Hlen1).
  pose proof (sb_hdr_eq s Vbv) as [Eh Hhr]. rewrite <- Eh in Hhr.
  split.
  { 
    unfold so_emit_ok, so_fp_ok. cbv zeta.
    pose proof (tsb_none_facts s (sb_lastv s flush) Vbv Hbb) as F. cbv zeta in F. destruct F as (F1 & F2 & F3 & F4 & F5 & _).
    revert F1 F2 F3 F4 F5. generalize (tr_stored_block s None 0 (sb_lastv s flush)). intros X1 F1 F2 F3 F4 F5.
    pose proof (sb_patch_facts X1 (sb_len s)) as G. cbv zeta in G. destruct G as (G1 & G2 & G3 & G4 & G5 & _).
    revert G1 G2 G3 G4 G5. generalize (sb_patch X1 (sb_len s)). intros X2 G1 G2 G3 G4 G5.
    rewrite (tr_flush_bits_0 X2) by (rewrite G2; exact F2).
    assert (EP : ds_pending X2 = sb_hdr s) by (rewrite G1, F1, Hp; lia).
    pose proof (fp_len_eq X2 ltac:(rewrite EP; lia) ltac:(rewrite G5, F5; lia)) as (_ & Hfl & _).
    unfold BINV. rewrite ?EP, ?G2, ?G3, ?G4, ?G5, ?F1, ?F2, ?F3, ?F4, ?F5, ?Hpo, ?Hp. repeat split; lia. }
  pose proof (emit1_facts s flush HT Hh) as E. cbv zeta in E.
  destruct E as (S4 & I4 & P4 & PO4 & BV4 & BB4 & AO4 & TO4 & OL4 & _).
  unfold so_copy_ok, so_rdo_ok, st_trip. cbv zeta.
  revert S4 I4 P4 PO4 BV4 BB4 AO4 TO4 OL4. generalize (st_emit1 s flush). intros s4 S4 I4 P4 PO4 BV4 BB4 AO4 TO4 OL4.
  pose proof S4 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  pose proof I4 as (B1 & B2 & B3 & B4 & B5).
  assert (HV4 : so_inv s4) by (apply (so_inv_transport s s4 HV S4 I4 TO4); rewrite BV4; lia).
  split.
  { intros Hl0. assert (Hlc : 0 <= lc_len (sb_left s) (sb_len s) <= sb_len s /\ lc_len (sb_left s) (sb_len s) <= sb_left s).
    { unfold lc_len. destruct (Z.ltb_spec (sb_len s) (sb_left s)); lia. }
    rewrite A6, A4, AO4. repeat split; lia. }
  pose proof (copy_facts s4 (sb_left s) (sb_len s) HV4 ltac:(lia) ltac:(rewrite A5, A6; exact Eleft) ltac:(lia)) as C. cbv zeta in C.
  revert C. generalize (snd (st_copy s4 (sb_left s) (sb_len s))) as n2. generalize (fst (st_copy s4 (sb_left s) (sb_len s))) as s5.
  intros s5 n2 (HV5 & I5 & P5 & PO5 & BV5 & BB5 & AO5 & OL5 & Hn2 & Hz & Hnz & Hbs5 & _).
  pose proof I5 as (D1 & D2 & D3 & D4 & D5).
  assert (Hn2ai : n2 <= cs_avail_in (ds_strm s5)).
  { rewrite D1, B1. destruct (Z.eq_dec (sb_left s) 0) as [Hl|Hl]; [rewrite (Hz Hl); lia|].
    destruct (Hnz Hl) as [E1 E2]. destruct (Z.eq_dec n2 0); [lia|]. pose proof (E2 ltac:(assumption)). lia. }
  split. { split; [exact HV5|]. intros En. rewrite AO5, AO4. lia. }
  destruct (Z.eq_dec n2 0) as [En|En]; [rewrite En, st_rdo_0'; exact HV5|].
  apply rdo_so_inv; [exact HV5 | lia].
Qed.


Lemma loop_TI : forall fuel s flush mb, TI s -> ds_w_size s <= 32768 -> cs_avail_out (ds_strm s) + 1 <= Z.of_nat fuel ->
  so_loop_ok fuel s flush mb
  /\ let sL := fst (deflate_stored_loop fuel s flush mb) in
     let last := snd (deflate_stored_loop fuel s flush mb) in
     TI sL /\ lz_same s (set_block_start sL (ds_block_start s))
     /\ ds_block_start s <= ds_block_start sL <= ds_strstart sL
     /\ cs_input (ds_strm sL) = cs_input (ds_strm s)
     /\ cs_avail_in (ds_strm sL) + cs_next_in (ds_strm sL) = cs_avail_in (ds_strm s) + cs_next_in (ds_strm s)
     /\ 0 <= cs_avail_in (ds_strm sL) <= cs_avail_in (ds_strm s)
     /\ 0 <= cs_avail_out (ds_strm sL) <= cs_avail_out (ds_strm s)
     /\ Z.of_nat (length (cs_out_rev (ds_strm sL))) + cs_avail_out (ds_strm sL)
        = Z.of_nat (length (cs_out_rev (ds_strm s))) + cs_avail_out (ds_strm s)
     /\ 0 <= last <= 1 /\ (0 <= ds_bi_valid sL <= 16).
Proof.
  induction fuel as [|f IH]; intros s flush mb HT Hws Hfuel.
  { pose proof (se_ao _ HT). lia. }
  pose proof HT as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv.
  assert (BASE : TI s /\ lz_same s (set_block_start s (ds_block_start s)) /\ ds_block_start s <= ds_block_start s <= ds_strstart s
                 /\ cs_input (ds_strm s) = cs_input (ds_strm s)
                 /\ cs_avail_in (ds_strm s) + cs_next_in (ds_strm s) = cs_avail_in (ds_strm s) + cs_next_in (ds_strm s)
                 /\ 0 <= cs_avail_in (ds_strm s) <= cs_avail_in (ds_strm s)
                 /\ 0 <= cs_avail_out (ds_strm s) <= cs_avail_out (ds_strm s)
                 /\ Z.of_nat (length (cs_out_rev (ds_strm s))) + cs_avail_out (ds_strm s) = Z.of_nat (length (cs_out_rev (ds_strm s))) + cs_avail_out (ds_strm s)).
  { split; [exact HT|]. split; [unfold lz_same; dsred; repeat split; reflexivity|]. repeat split; lia. }
  rewrite so_loop_ok_S, sloop_S'. cbv zeta.
  split.
  { split; [apply so_trip_ok_TI; assumption|]. intros Hb Hl.
    assert (Hh : sb_hdr s <= cs_avail_out (ds_strm s)).
    { unfold sb_broke in Hb. apply Bool.orb_false_elim in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb. exact Hb. }
    pose proof (trip_facts s flush HT Hws Hh) as T. cbv zeta in T. destruct T as (HT' & S' & _ & _ & _ & _ & AO' & _).
    pose proof S' as (_ & _ & _ & W' & _). dsred in W'.
    apply (proj1 (IH _ flush mb HT' ltac:(rewrite W'; exact Hws) ltac:(lia))). }
  destruct (sb_broke s flush mb) eqn:Hb.
  { cbn [fst snd]. destruct BASE as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8). repeat (split; [assumption|]). split; lia. }
  assert (Hh : sb_hdr s <= cs_avail_out (ds_strm s)).
  { unfold sb_broke in Hb. apply Bool.orb_false_elim in Hb. destruct Hb as [Hb' _]. apply Z.ltb_ge in Hb'. exact Hb'. }
  pose proof (trip_facts s flush HT Hws Hh) as T. cbv zeta in T. destruct T as (HT' & S' & BS' & IN' & AN' & AI' & AO' & OL' & BV').
  pose proof (sb_lastv_range s flush) as Hlr.
  destruct (Z.eqb_spec (sb_lastv s flush) 0) as [Hl|Hl].
  2: { cbn [fst snd]. split; [exact HT'|]. split; [exact S'|]. repeat (split; [first [assumption | lia]|]). lia. }
  pose proof S' as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12). dsred in W4. dsred in W5.
  destruct (IH (st_trip s flush) flush mb HT' ltac:(rewrite W4; exact Hws) ltac:(lia)) as [_ R]. cbv zeta in R.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
  split; [exact R1|].
  split. { revert S' R2. generalize (fst (deflate_stored_loop f (st_trip s flush) flush mb)). generalize (st_trip s flush).
           intros a b Sa Sb. unfold lz_same in Sa, Sb |- *. dsred in Sa. dsred in Sb. dsred.
           destruct Sa as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12).
           destruct Sb as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12).
           rewrite Q1, Q2, Q3, Q4, Q5, Q7, Q8, Q9, Q10, Q11, Q12. repeat split; first [assumption | reflexivity]. }
  split; [lia|]. split; [rewrite R4; exact IN'|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. exact (conj R9 R10).
Qed.





Lemma slice_input_bytes : forall s ofs n, so_inv s -> 0 <= ofs -> ofs + n <= arr_len (cs_input (ds_strm s)) ->
  forall b, In b (arr_slice (cs_input (ds_strm s)) ofs n) -> 0 <= b < 256.
Proof. intros s ofs n HV Ho Hn b Hb. eapply arr_slice_In; [| exact Hb]. intros i Hi. apply (vi_ib _ HV). lia. Qed.

Lemma slice_window_bytes : forall s ofs n, so_inv s -> 0 <= ofs -> ofs + n <= 2 * ds_w_size s ->
  forall b, In b (arr_slice (ds_window s) ofs n) -> 0 <= b < 256.
Proof. intros s ofs n HV Ho Hn b Hb. eapply arr_slice_In; [| exact Hb]. intros i Hi. apply (vi_wb _ HV). lia. Qed.


Definition bits_same (a b : deflate_state) : Prop :=
  ds_pending b = ds_pending a /\ ds_pending_out b = ds_pending_out a /\ ds_bi_valid b = ds_bi_valid a /\ ds_bi_buf b = ds_bi_buf a
  /\ ds_lit_bufsize b = ds_lit_bufsize a /\ ds_pending_buf_size b = ds_pending_buf_size a /\ ds_w_size b = ds_w_size a
  /\ cs_avail_out (ds_strm b) = cs_avail_out (ds_strm a) /\ cs_total_out (ds_strm b) = cs_total_out (ds_strm a)
  /\ cs_out_rev (ds_strm b) = cs_out_rev (ds_strm a) /\ cs_input (ds_strm b) = cs_input (ds_strm a).

Lemma hw_st_so_inv : forall s, so_inv s -> ds_w_size s <= 32768 ->
  so_inv (hw_st s) /\ bits_same s (hw_st s) /\ ds_strm (hw_st s) = ds_strm s
  /\ ds_strstart (hw_st s) = ds_strstart s /\ ds_block_start (hw_st s) = ds_block_start s /\ ds_window_size (hw_st s) = ds_window_size s
  /\ ds_w_size (hw_st s) = ds_w_size s.
Proof.
  intros s HV Hws. pose proof (vi_str _ HV). pose proof (vi_bs _ HV). unfold hw_st, bits_same.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s)); [| split; [exact HV|]; repeat split; reflexivity].
  split; [| dsred; repeat split; reflexivity].
  destruct HV; constructor; dsred; try assumption. lia.
Qed.


Lemma wupd_so_inv : forall s used, so_inv s -> ds_w_size s <= 32768 -> 0 <= used <= cs_next_in (ds_strm s) ->
  so_inv (st_wupd s used) /\ bits_same s (st_wupd s used) /\ ds_strm (st_wupd s used) = ds_strm s
  /\ ds_w_size (st_wupd s used) = ds_w_size s.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflSafeS ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g001TS11g0022S12f1O1g003QS13g003mS14f2O1g005KS15g005iS16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16g006NS17O1O1S18O1S19O1S1:O1S1;O1S1<O1O1S1=O1O1O1O1O1O1O1O1S1>O2g0073S1?Q13g007NS1@f2O2S1AQ13f2g007lS1Bg009KS1Cf3O1O1O2O2g00:gf4f2O2Q13g00<DS1Df4O1g00=dS1EQ15Q16Q17O1O1S1FQ14f4O1O2O2g00>Af5f3O2Q1?Q13Q1@g00?]S1Gf5O1O2Q13Q1Gf5O1Q1Df5O1O2O2g00A@f6f4O2g00B]S1HQ11g00C7S1If6O1Q1EQ1FQ14f6O1O2O3g00DZf7f5O2Q1?Q13Q1@g00F7S1Jf7O1O2Q13Q1Jf7O1Q14f7O1O2O2g00GUf8f6O2Q1?Q13Q1@g00I2S1Kf8O1O2g00JQS1LQ1Kf8O1g00JmS1MQ1FQ15g00KJS1NQ1NQ1NQ1NQ17O1O1S1OO1O1S1PO1S1QO2S1RO2O2g00Kof9f7O2Q13Q1@Q1BQ1Cf9O1O1O2g00MKf:f8O2Q13g00NjS1SQ1BQ1Cf:O1O1g00OGS1TQ1Cf:O1O1O2g00PgS1UQ11g00R=S1VQ1Cf:O1O1O2O2g00SZf;f9O2Q1?Q13Q1@Q1TQ1Cf;O1O1S1WO2Q1LQ1WQ1MQ1FQ15Q1;O1S1XO2S1YO2O2g00U6f;Q1@O2g00UXS1ZQ1HQ11f;Q1@O3g00V;S1[f;Q1@O2O2Q1[f<Q1@O2g00VXS1\Q1ZQ1HQ11f=Q1@O3Q1?Q12Q1\Q10g00W8S1]f1O1g00WVS1^Q1\Q10g00Y:S1_Q14f@O1f?O2S1`g00YWS1ag00[6S1bg00\WS1cg00^6S1df@Q1FO2S1eg00_VS1fQ11g00`lS1gQ1eO1Q1@g00bJS1hQ11Q1VQ1CQ1eO1S1iO1g00cbS1jQ1BQ1iO1Q14Q1eO1S1kO2Q1kO4O4O2S1lQ14Q1lO1O2S1mQ1DQ1mO1O2Q1aQ1bQ1cQ1\Q10Q1_Q1jQ1If@O1Q1Df@O1O2f?O2Q1\Q10g00d?S1nQ1DQ1\Q10Q1nQ1KQ1cQ1bf@Q1jQ1Df@O1Q14f@O1O2O2S1og00d\S1pQ11Q1gQ1oO1S1qQ1@Q1qQ14Q1oO1Q1DQ1oO1O6O2S1rO1S1sQ1FO2Q1dQ1rQ1SQ1sQ15Q17O1O2O2Q1rn0100000020101S1tO1S1uQ1JQ1tO1O2Q1aQ1tQ1uO2Q1tn0100000020101f@n0100000020100S1vQ1fQ11Q1gQ1vO1Q1DQ1vO1Q1hQ11Q1VQ1CQ1vO1S1wO1Q1jQ1BQ1wO1f?O2f?O4O4O2S1xQ1SQ1DQ1xO1f?O2O2S1yQ1SQ1JQ1yO1S1zg00f3S1{f?g00gIS1|Q1jQ14Q1yO1Q1zO2O1O2O2O2n0100000020101S1}Q1DQ1}O1O2S1~f@n0100000020100S20O1Q1?Q1?Q1HQ11g00h^S21Q20O1Q21f@O1O3Q1?Q1HQ11g00j=S22Q20O1Q22f@O1O3Q1?Q1HQ11g00k`S23Q20O1Q23f@O1O3Q1?Q1HQ11g00m@S24Q20O1Q24f@O1O3Q1?Q1HQ11g00n^S25Q20O1Q25f@O1O3Q1?Q1HQ11g010AS26Q20O1Q26f@O1O3Q1?Q1HQ11Q14Q20O1Q14f@O1O3S27Q1?Q1HQ11g011iS28Q1CQ20O1S29O1Q28Q1Cf@O1O1S2:O3Q1?Q1HQ11g013JS2;Q29O1Q2;Q1Cf@O1O1S2<O3Q1?Q1Hg014kS2=Q11O1g015KS2>Q29O1Q2>Q1Cf@O1O1S2?O3Q1Hg016jS2@Q1VQ29O1Q1VQ1Cf@O1O1S2AO3O2O2O2O2O2O2O2O2O2O2Q1?Q1Hg018<S2BQ29Q1Cf@O1O3Q27O2O2O2f1Q1HQ11f>Q1@O3S2Cg019XS2DQ12f@O1Q1?Q1?Q1HQ11Q21f@O1Q21f@O1O3S2EQ1?Q1HQ11Q22f@O1Q22f@O1O3S2FQ1?Q1HQ11Q23f@O1Q23f@O1O3S2GQ1?Q1HQ11Q24f@O1Q24f@O1O3S2HQ1?Q1HQ11Q25f@O1Q25f@O1O3S2IQ1?Q1HQ11Q26f@O1Q26f@O1O3S2JQ1?Q1HQ11Q14f@O1Q14f@O1O3S2KQ1?Q1HQ11Q2:Q2:O3S2LQ1?Q1HQ11Q2<Q2<O3S2MQ1?Q1HQ2=Q11O1Q2?Q2?O3S2NQ1HQ2@Q2AQ2AO3S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YQ1?Q1HQ2BQ1Cf@O1Q1Cf@O1O3S2ZQ2KO2S2[O2f>Q2DQ2YQ2[Q2DQ2EQ2Xg01:3S2\Q11Q21f@O1O2Q2DQ2FQ2WQ2\Q11Q22f@O1O2Q2DQ2GQ2VQ2\Q11Q23f@O1O2Q2DQ2HQ2UQ2\Q11Q24f@O1O2Q2DQ2IQ2TQ2\Q11Q25f@O1O2Q2DQ2JQ2SQ2\Q11Q26f@O1O2Q2DQ2KQ2RQ2\Q11Q14f@O1O2S2]Q2DQ2LQ2QQ2\Q11Q2:O2Q2DQ2MQ2PQ2\Q11Q2<O2Q2DQ2NQ2OQ2\Q2=Q11O1Q2?O2Q2\Q2@Q2AO2O4O4O4O4O4O4O4O4O4O4Q2DQ2ZQ2KQ2\Q2BQ1Cf@O1O2Q2]O4O4O4Q1?Q12Q1\Q10Q1]g01:MS2^O1Q1~f@n0100000020100S2_O1Q1?Q1?Q1HQ11Q21Q2_O1Q21f@O1O3Q1?Q1HQ11Q22Q2_O1Q22f@O1O3Q1?Q1HQ11Q23Q2_O1Q23f@O1O3Q1?Q1HQ11Q24Q2_O1Q24f@O1O3Q1?Q1HQ11Q25Q2_O1Q25f@O1O3Q1?Q1HQ11Q26Q2_O1Q26f@O1O3Q1?Q1HQ11Q14Q2_O1Q14f@O1O3S2`Q1?Q1HQ11Q28Q1CQ2_O1S2aO1Q2:O3Q1?Q1HQ11Q2;Q2aO1Q2<O3Q1?Q1HQ2=Q11O1Q2>Q2aO1Q2?O3Q1HQ2@Q1VQ2aO1Q2AO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ2aQ1Cf@O1O3Q2`O2O2O2ei202HzpB0120f0O1g01:mQ2CO1g01;FS2bQ14f@O1f?O2g01;hS2cQ13Q14f@O1f?O2Q1Lf?Q14f@O1O2Q1`O3Q1_Q14fAO1f@O2Q1\Q2cQ13Q14fBO1fAO2Q1LfAQ14fBO1O2Q1?Q12Q1^Q1\Q10f1Q1aQ1bQ1cQ1dfDQ1FO2S2dQ1fQ11Q1gQ2dO1Q1@Q1hQ11Q1VQ1CQ2dO1S2eO1Q1jQ1BQ2eO1Q14Q2dO1S2fO2Q2fO4O4O2S2gQ14Q2gO1O2S2hQ1DQ2hO1O2S2iQ1aQ1bQ1cQ1\Q10Q1_Q1jQ1IfDO1Q1DfDO1O2S2jfCO2S2kQ1\Q10Q1nQ1DQ1\Q10Q1nQ1KQ1cQ1bfDQ1jQ1DfDO1Q14fDO1O2O2S2lQ1pQ11Q1gQ2lO1S2mQ1@Q2mQ14Q2lO1Q1DQ2lO1O6O2S2nO1S2oQ1FO2Q1dQ2nQ1SQ2oQ15Q17O1O2O2Q2nn0100000020101S2pO1S2qQ1JQ2pO1O2Q1aQ2pQ2qO2Q2pn0100000020101fDn0100000020100S2rQ1fQ11Q1gQ2rO1Q1DQ2rO1Q1hQ11Q1VQ1CQ2rO1S2sO1Q1jQ1BQ2sO1fCO2fCO4O4O2S2tQ1SQ1DQ2tO1fCO2O2S2uQ1SQ1JQ2uO1S2vQ1{fCQ1|Q1jQ14Q2uO1Q2vO2O1O2O2O2S2wn0100000020101S2xQ1DQ2xO1O2S2yO1Q1?Q1?Q1HQ11Q21Q2yO1Q21fDO1O3Q1?Q1HQ11Q22Q2yO1Q22fDO1O3Q1?Q1HQ11Q23Q2yO1Q23fDO1O3Q1?Q1HQ11Q24Q2yO1Q24fDO1O3Q1?Q1HQ11Q25Q2yO1Q25fDO1O3Q1?Q1HQ11Q26Q2yO1Q26fDO1O3Q1?Q1HQ11Q14Q2yO1Q14fDO1O3S2zQ1?Q1HQ11Q28Q1CQ2yO1S2{O1Q28Q1CfDO1O1S2|O3Q1?Q1HQ11Q2;Q2{O1Q2;Q1CfDO1O1S2}O3Q1?Q1HQ2=Q11O1Q2>Q2{O1Q2>Q1CfDO1O1S2~O3Q1HQ2@Q1VQ2{O1Q1VQ1CfDO1O1S30O3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ2{Q1CfDO1O3Q2zO2O2O2f1Q13Q14fCO1fBO2Q2DQ12Q1^Q1aQ1bQ1cQ2dQ1fQ11Q1gfDO1Q1@Q1hQ11Q30Q1jQ1BQ1CfDO1O1Q14fDO1O2S31Q14fDO1O4O4O2Q14fDO1O2Q14fDO1O2Q14fDO1O2O1Q1?Q1?Q1HQ11Q21fDO1Q21fDO1O3S32Q1?Q1HQ11Q22fDO1Q22fDO1O3S33Q1?Q1HQ11Q23fDO1Q23fDO1O3S34Q1?Q1HQ11Q24fDO1Q24fDO1O3S35Q1?Q1HQ11Q25fDO1Q25fDO1O3S36Q1?Q1HQ11Q26fDO1Q26fDO1O3S37Q1?Q1HQ11Q14fDO1Q14fDO1O3S38Q1?Q1HQ11Q2|Q2|O3S39Q1?Q1HQ11Q2}Q2}O3S3:Q1?Q1HQ2=Q11O1Q2~Q2~O3S3;Q1HQ2@Q30Q30O3S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FQ1?Q1HQ2BQ1CfDO1Q1CfDO1O3S3GQ38O2S3HO2g01<LS3IfDQ31Q14fDO1fBg01>2S3JQ1FQ1XO2S3KQ1LQ1@Q1FO2S3LQ13Q1@Q1XO2Q1LQ1@Q1YO2pB1000pB1000S3MQ13Q1@Q1FO2S3Ng01>ZS3Og01?6S3PQ1FQ1Xf1O3pB0000i212HapB0121S3QQ3NQ3OQ13Q1@Q1YO2pB1000pB1121S3RQ3JQ1FQ1QO2S3SQ3LQ13Q1@Q1QO2Q1LQ1@Q1RO2pB1000pB1000S3TQ3NQ3OQ3PQ1FQ1Qf1O3pB0000pB0121S3UQ3NQ3OQ13Q1@Q1RO2pB1000pB1121S3VQ11Q11Q11g01?ZS3Wg01@:S3Xg01@fS3Yg01ARS3ZQ11g01B;S3[Q11g01BdS3\Q3\Q3\Q3\g01CCS3]O1O1S3^O1S3_O1S3`O2S3aQ3ZQ11Q3[Q11Q3\Q3]O1O2Q3[Q11Q3]O2S3bO3O3g01CbS3cO2g01DNS3dQ3XO1O3Q2=Q3XO1g01DnS3eQ11g01ELS3fQ11f2O2S3gf1Q3fQ11f3O2S3hO4S3ig01EjS3jQ11O1g01FHS3kg01FlS3lQ11O1g01GWS3mg01H6S3nQ3ng01HVS3og01I6S3pQ3lQ11O1Q3mQ3nQ3nQ3og01IZS3qQ11g01JES3rQ11Q16Q17O1O2S3sg01JhS3tQ3rQ11Q1NQ17O1O2S3uO4g01KOS3vO7g01KoS3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3og01LQS3xQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3ug01M5S3yg01M\S3zQ11Q1@O2S3{O4Q3vO7O6S3|Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3og01N?S3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ3uO4Q3vO7S3~Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3uQ3tQ3rQ11Q17O2S40O4Q3vO7O7Q3wQ3nO1Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tg01NcS41Q11Q40Q3sO3S42O4Q3vO7S43O8O8O8g01OFQ3lQ11O1Q3oO2S44g01Ohf0f2Q2\Q1\Q2^O2Q1HQ1\g01PZf0f2O2Q2^O3dg01QFQ11Q1@f1O3O4S45i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__x2pB0126i274__x3pB0127Q11Q11Q11Q13f1f2O2S46Q1HQ11f3Q1@O3g01QeS47pB1000S48Q1?Q13Q1@f4O2S49Q13f4f2O2O2Q13Q1@Q1jf3f4O2O2pB1000pB1000pB1000pB1125pB1126pB1127f0fHQ14fIO1Q1BQ1CfIO1O1S4:f5f9fEO6i287__arithpB2128i296__sat0pB2129i2:6__sat1pB212:i2;6__sat2pB212;i2<6__sat3pB212<Q3KQ3MQ3QQ3RQ3SQ3TQ3UQ3Vp-0p-0Q11Q11Q11Q11Q11Q3WQ3XQ3YQ3ZQ11Q3[Q11Q3_O2S4;Q3ZQ11Q3[Q11Q3^O2S4<Q3bO3S4=O3S4>Q3cO2Q3dQ3XO1O3S4?Q2=Q3XO1Q3eQ11Q3eQ11Q3fQ11f4O2S4@f2Q3eQ11Q3fQ11f5O2f5g01RBS4AQ11O1O4S4BO4f1Q3hO4Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3xQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3rQ11Q18O2S4CQ3yQ3{O4Q3vO7O6Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ3rQ11Q16Q1NQ16Q17O1O1S4DO1O2S4EO4Q3vO7S4Fg01R`S4GQ3lQ11O1Q3mQ3nQ3nQ3of7O6S4HO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11g01SDS4IQ11Q40Q4EO3Q3tQ3uO4Q3vO7S4JQ3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ4CO4Q3vO7Q4GQ3lQ11O1Q3mQ3nQ3nQ3of8O6O7Q3wQ3nO1Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q4IQ11Q42Q3sO3Q3tQ3uO4Q3vO7S4KO8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127i2=4__x4pB012=i2>4__x5pB012>i2?4__p1pB012?i2@4__p2pB012@p-0p-0Q11Q11Q11Q11Q11Q48Q1?Q13Q1@f5O2S4Lf6O2S4MQ13Q1Sf2f6O2f4O2Q1?Q13Q1@f6O2S4Nf9O2S4OQ13Q1SQ1jf4f5O2S4Pf5O2f6O2S4QpB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112>pB112?pB112@f0Q13fHQ4:O2Q1LQ1TQ1CfIO1O1S4RQ1YO2Q4RfHQ1UQ11Q1VQ1CfIO1O1S4SO2Q14fIO1Q4:f9f=f>fEO;pB2128pB2129pB212:pB212;pB212<O6Q11g01SgS4TQ11f0Q1hQ11Q1VQ1CfEO1O1Q1jQ1BQ1CfEO1O1Q14fEO1O2Q14fEO1O4O3Q1?Q13Q1@f1O2S4UQ1Lf1Q15Q1=O1S4VO2O2S4WpB1000i2A1bpB112AQ12fEQ12Q1^Q1aQ1bQ1cQ1dfFQ1FO2Q1fQ11Q1gfFO1Q1@Q1hQ11Q1VQ1CfFO1O1Q1jQ1BQ1CfFO1O1Q14fFO1O2Q14fFO1O4O4O2Q14fFO1O2Q14fFO1O2Q14fFO1O2O1fCQ1?Q13Q1@Q23fVO1O2Q13Q23fVO1Q15Q1:O1S4XO2O2Q1?Q13Q1@Q1TQ1CfWO1O1S4YO2Q1LQ4YQ1YO2O2Q13Q1@Q1BQ1CfXO1O1S4ZO2Q13Q1SQ1BQ1CfYO1O1S4[Q1TQ1CfYO1O1O2Q1UQ11Q1VQ1CfYO1O1S4\O2O2Q11Q1?Q13Q1@f0O2S4]Q1Lf0Q1UQ11Q1VQ1Cf[O1O1O2O2O2Q1?Q13Q1@g01T>S4^Q11Q1VQ1Cf\O1O1f1O3S4_O2Q1LQ4_Q4VO2O2pB1000i2B1ipB112BQ1?Q13Q1@g01UTS4`Q1Cf[O1O1S4aO2Q1LQ4aQ1MQ1FQ15Q1<O1S4bO2S4cO2O2Q1?Q13Q1@Q2;Q1Cf\O1O1S4dO2Q1LQ4dQ4cO2O2Q1?Q13Q1@g01W4S4ef]O1O2Q13Q4ef]O1Q1FO2O2Q13Q15Q17O1Q4ef^O1O2Q1?Q13Q1@g01XPS4fQ1Cf_O1O1S4gO2Q1LQ4gQ4cO2O2pB1000Q13Q1Df_O1Q1EQ1FQ14f_O1O2O2Q1?Q13Q1@Q1Gf`O1O2Q13Q1Gf`O1Q1Df`O1O2O2Q1HQ11Q1IfaO1Q1EQ1FQ14faO1O2O3Q1?Q13Q1@Q1JfbO1O2Q13Q1JfbO1Q14fbO1O2O2Q1?Q13Q1@Q1KfcO1O2Q1LQ1KfcO1Q1RO2O2Q1?Q13Q1@g01YmS4hfdO1O2Q1LQ4hfdO1Q4cO2O2Q1?Q13Q15Q1OO1S4iQ26feO1O2Q1LQ26feO1Q1MQ1FQ15Q16Q1PO1O1S4jO2S4kO2O2Q11Q1?Q4]Q1Lf0Q1EQ1FQ14fgO1O2O2O2Q1?Q13Q1@Q4^Q11Q1gfhO1f1O3S4lO2Q1LQ4lQ4VO2O2pB1000i2C1jpB112Cg01[OS4mQ1^Q1aQ1bQ1cQ1dfgQ1FO2Q1fQ11Q1gfgO1Q1@Q1hQ11Q1VQ1CfgO1O1Q1jQ1BQ1CfgO1O1Q14fgO1O2Q14fgO1O4O4O2Q14fgO1O2Q14fgO1O2Q14fgO1O2S4nf@Q1?Q13Q1@Q23Q4nO1S4oO2Q13Q4oQ4XO2O2ef[Q1?Q13Q1@Q1TQ1CQ4nO1S4pO1S4qO2Q1LQ4qQ1YO2O2ef]Q13Q1@Q1BQ4pO1S4rO2ef\Q13Q1SQ4rQ4qO2Q1UQ11Q1VQ4pO1O2O2ef<Q11Q1?Q4]Q1Lf0Q1UQ11Q1VQ1CQ1^Q1aQ1bQ1cQ1dfhQ1FO2Q1fQ11Q1gfhO1Q1@Q1hQ11Q1VQ1CfhO1O1Q1jQ1BQ1CfhO1O1Q14fhO1O2Q14fhO1O4O4O2Q14fhO1O2Q14fhO1O2Q14fhO1O2S4sO1S4tO1O2O2O2Q1?Q13Q1@Q4^Q11Q1VQ1CQ1^Q1aQ1bQ1cQ1dfiQ1FO2Q1fQ11Q1gfiO1Q1@Q1hQ11Q1VQ1CfiO1O1Q1jQ1BQ1CfiO1O1Q14fiO1O2Q14fiO1O4S4uO4O2Q14fiO1O2Q14fiO1O2Q14fiO1O2S4vO1O1f1O3S4wO2Q1LQ4wQ4VO2O2pB1000pB112Bef;Q1?Q13Q1@Q4`Q4pO1S4xO2Q1LQ4xQ4cO2O2ef:Q1?Q13Q1@Q2;Q4pO1S4yO2Q1LQ4yQ4cO2O2ef9Q1?Q13Q1@Q4eQ4nO1S4zO2Q13Q4zQ1FO2O2ef8Q13Q15Q17O1Q4zO2Q1?Q13Q1@Q4fQ4tO1S4{O2Q1LQ4{Q4cO2O2pB1000eQ3KQ3MQ3QQ3RQ3JQ1FQ4jO2S4|Q3LQ13Q1@Q4jO2Q1LQ1@Q4kO2pB1000pB1000S4}Q3NQ3OQ3PQ1FQ4jf1O3pB0000pB0121S4~Q3NQ3OQ13Q1@Q4kO2pB1000pB1121S50Q3SQ3TQ3UQ3VQ3JQ1FQ4bO2S51Q3LQ13Q1@Q4bO2Q1LQ1@Q4cO2pB1000pB1000S52Q3NQ3OQ3PQ1FQ4bf1O3pB0000pB0121S53Q3NQ3OQ13Q1@Q4cO2pB1000pB1121S54p-0Q11Q11Q11Q11Q3WQ3XQ3YQ3ZQ11Q3aQ3ZQ11Q4;Q3ZQ11Q4<g01\nQ11g01]WQ11Q1FO2Q3bO3O3O3O3Q3cO2Q3dQ3XO1O3S55Q2=Q3XO1Q3eQ11Q3eQ11Q4AQ11O1f4Q3eQ11Q3gf4Q4AQ11O1O4O4f1Q3eQ11Q3eQ11Q3eQ11Q4@f4Q4AQ11O1O4S56f4Q4AQ11O1O4S57f4Q3eQ11Q3hf4Q4AQ11O1O4O4O4S58Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3xQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3rQ11Q1NQ19O1O2S59Q3yQ3{O4Q3vO7O6S5:Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ3rQ11Q1NQ4DO1O2S5;O4Q3vO7Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q5;Q3tQ4EO4Q3vO7O7S5<Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q4EQ3tg01^@S5=Q11Q3zQ11Q1FO2S5>Q40O3S5?O4Q3vO7S5@Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ59O4Q3vO7S5AQ4GQ3lQ11O1Q3mQ3nQ3nQ3of6O6S5BO7S5CQ3wQ3nO1Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q40Q3tQ5?O4Q3vO7O8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012?p-0Q11Q11Q11Q11Q48Q1?Q13Q1@f3O2S5DQ13f3f2O2O2S5EQ13f3Q1EQ1Ff2O2O2S5FQ1?Q4Nf7O2S5GQ13f4Q1EQ1Ff4O2S5HO2pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112?f0Q13foQ1BQ1CfpO1O1S5IO2foQ1GfpO1Q1DfpO1Q14fpO1f`fjfkflO9S5JpB2128pB2129pB212:pB212;pB212<i2D6__sat4pB212Di2E6__sat5pB212Ei2F6__sat6pB212Fi2G6__sat7pB212GQ13Q1DQ4nO1S5KQ1EQ1FQ14Q4nO1S5LO2S5MO2eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54p-0Q11Q11Q11Q11Q55Q2=Q3XO1Q58Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ5:Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ5<Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ5@Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ5CQ3wQ3nO1Q3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ40O4Q3vO7S5NQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q40Q3tQ40O4Q3vO7O7O8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012?p-0Q11Q11Q11Q11Q48Q5EQ5FQ5GQ1?Q49Q13f4f4O2O2pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112?Q5JpB2128pB2129pB212:pB212;pB212<pB212DpB212EpB212FpB212GS5OQ1?Q13Q1@Q1GQ4nO1S5PO2Q13Q5PQ5KO2O2ef`Q1HQ11Q1IQ4nO1Q5MO3eQ5OQ1?Q13Q1@Q1JQ4nO1S5QO2Q13Q5QQ5LO2O2eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54Q3dQ3XO1Q2=Q3XO1Q4AQ11O1Q3jQ11O1Q3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ5>O4Q3vO7Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q5>g01^cS5Rg01_JS5SQ11Q5>g01_mS5TQ1PO1O3S5UO4Q3vO7O7Q44Q45pB2122pB2123pB2124Q1?Q3NQ1LQ1FQ1RO2O2f0pB2128pB2129pB212:pB212;pB212<pB212DpB212EpB212FpB212GQ1?Q13Q1@Q1KQ4nO1S5VO2Q1LQ5VQ1RO2O2ef2Q1?Q13Q1@Q4hQ4nO1S5WO2Q1LQ5WQ4cO2O2ef1Q1?Q13Q4iQ26Q4nO1S5XO2Q1LQ5XQ4kO2O2eQ11Q1?Q4]Q1Lf0Q1EQ1FQ14fhO1O2S5YO2O2g01`KS5ZQ1gfiO1Q1@Q4uQ1EQ1FQ14fiO1O2f2fTf1f0O8i2H2HjpB012HpB012CQ11Q1?Q4]Q1Lf0Q1EQ1FQ14Q4sO1O2O2O2Q1?Q13Q1@Q4^Q11Q1gQ4vO1f1O3S5[O2Q1LQ5[Q4VO2O2pB1000pB112CeOBi2I5vi_wbpB012Ii2J6vi_pbspB012Ji2K5vi_hwpB012Ki2L6vi_matpB012Li2M6vi_inspB012Mi2N6vi_wszpB012Ni2O5vi_bspB012Oi2P6vi_strpB012Pi2Q5vi_adpB012Qi2R7vi_wrappB012Ri2S5vi_topB012Si2T5vi_tipB012Ti2U5vi_ibpB012Ui2V8vi_inlenpB012Vi2W5vi_nipB012Wi2X5vi_aipB012Xi2Y5vi_bvpB012Yf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OAn1010000001A112Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12Ii2Z2HbpB212ZQ2DQ3FQ3HQ2DQ32Q3EQ2\Q11Q21fDO1O2Q2DQ33Q3DQ2\Q11Q22fDO1O2Q2DQ34Q3CQ2\Q11Q23fDO1O2Q2DQ35Q3BQ2\Q11Q24fDO1O2Q2DQ36Q3AQ2\Q11Q25fDO1O2Q2DQ37Q3@Q2\Q11Q26fDO1O2Q2DQ38Q3?Q2\Q11Q14fDO1O2S5\Q2DQ39Q3>Q2\Q11Q2|O2Q2DQ3:Q3=Q2\Q11Q2}O2Q2DQ3;Q3<Q2\Q2=Q11O1Q2~O2Q2\Q2@Q30O2O4O4O4O4O4O4O4O4O4O4Q2DQ3GQ38Q2\Q2BQ1CfDO1O2Q5\O4O4O4Q1?Q12Q1^Q2iQ1DQ2iO1O2S5]O1Q1?Q1?Q1HQ11Q21Q5]O1Q21fDO1O3Q1?Q1HQ11Q22Q5]O1Q22fDO1O3Q1?Q1HQ11Q23Q5]O1Q23fDO1O3Q1?Q1HQ11Q24Q5]O1Q24fDO1O3Q1?Q1HQ11Q25Q5]O1Q25fDO1O3Q1?Q1HQ11Q26Q5]O1Q26fDO1O3Q1?Q1HQ11Q14Q5]O1Q14fDO1O3S5^Q1?Q1HQ11Q28Q1CQ5]O1S5_O1Q2|O3Q1?Q1HQ11Q2;Q5_O1Q2}O3Q1?Q1HQ2=Q11O1Q2>Q5_O1Q2~O3Q1HQ2@Q1VQ5_O1Q30O3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ5_Q1CfDO1O3Q5^O2O2O2ei2[4HsuppB012[f0O1Q1LfBQ14fCO1O2Q2bQ2jfCO2Q2cQ13Q2jfCO2Q1LfCQ2jO2Q2kO3Q1_Q1jQ1IfEO1Q1DfEO1O2fDO2Q1\Q2cQ13Q1jQ1IfFO1Q1DfFO1O2S5`fEO2Q1LfEQ5`O2Q1?Q12Q1^Q1aQ1bQ1cQ1\Q10f1Q1\Q10Q1nQ1DQ1\Q10Q1nQ1KQ1cQ1bfHQ1jQ1DfHO1Q14fHO1O2S5aO2S5bQ1pQ11Q1gQ5bO1S5cQ1@Q5cQ14Q5bO1Q1DQ5bO1O6O2S5dO1S5eQ1FO2Q1dQ5dQ1SQ5eQ15Q17O1O2O2Q5dn0100000020101S5fO1S5gQ1JQ5fO1O2Q1aQ5fQ5gO2Q5fn0100000020101S5hfHn0100000020100S5iQ1fQ11Q1gQ5iO1Q1DQ5iO1Q1hQ11Q1VQ1CQ5iO1S5jO1Q1jQ1BQ5jO1fGO2fGO4O4O2S5kQ1SQ1DQ5kO1fGO2O2S5lQ1SQ1JQ5lO1S5mQ1{fGQ1|Q1jQ14Q5lO1Q5mO2O1O2O2O2S5nQ1DQ5nO1O2S5oO1Q1?Q1?Q1HQ11Q21Q5oO1Q21fHO1O3Q1?Q1HQ11Q22Q5oO1Q22fHO1O3Q1?Q1HQ11Q23Q5oO1Q23fHO1O3Q1?Q1HQ11Q24Q5oO1Q24fHO1O3Q1?Q1HQ11Q25Q5oO1Q25fHO1O3Q1?Q1HQ11Q26Q5oO1Q26fHO1O3Q1?Q1HQ11Q14Q5oO1Q14fHO1O3S5pQ1?Q1HQ11Q28Q1CQ5oO1S5qO1Q28Q1CfHO1O1S5rO3Q1?Q1HQ11Q2;Q5qO1Q2;Q1CfHO1O1S5sO3Q1?Q1HQ2=Q11O1Q2>Q5qO1Q2>Q1CfHO1O1S5tO3Q1HQ2@Q1VQ5qO1Q1VQ1CfHO1O1S5uO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ5qQ1CfHO1O3Q5pO2O2O2f1Q13Q1jQ1IfGO1Q1DfGO1O2S5vfFO2g01amfHQ14fHO1Q5afFQ3KQ3MQ3QQ3RQ3SQ3TQ3UQ3Vp-0Q11Q11Q4?Q2=Q3XO1Q3eQ11Q3gf1Q4AQ11O1O4S5wQ3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3sQ5RQ40O4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3xQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3sQ3yQ3{O4Q3vO7O6S5xQ3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ3sO4Q3vO7S5yQ4GQ3lQ11O1Q3mQ3nQ3nQ3of4O6S5zO7Q3wQ3nO1Q5NO8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB012?p-0Q11Q11Q1Lf1f0O2Q1HQ11f2Q1@O3Q47pB1000S5{Q1?Q5Df4O2S5|Q5DpB1000pB1000pB1000pB1125pB1126pB112?f0Q13fLQ1BQ1CfMO1O1S5}O2S5~fLQ14fMO1f9f=fIO6pB2128pB2129pB212:pB212;pB212<Q3KQ3MQ3QQ3RQ3SQ3TQ3UQ3VQ11Q11Q3dQ3XO1Q2=Q3XO1Q5wQ3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3sQ3tQ5?O4Q3vO7Q3wQ3nO1Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q4IQ11Q40Q41Q11Q3sQ40O3O3Q3tQ5?O4Q3vO7O8Q44Q45pB2122pB2123pB2124pB0125pB0126Q11Q11Q13f1Q1EQ1Ff0O2O2Q13Q1Sf1Q1jf2f1O2O2Q1EQ1Ff1O2O2pB1000pB1125pB1126f0Q1DfMO1Q14fMO1fHO3pB2128pB2129pB212:pB212;pB212<O6Q11Q4TQ11f0Q1hQ11Q1gfIO1Q14fIO1Q1jQ1DfIO1Q14fIO1O2O4O3Q4WpB1000pB112AQ3IfIQ1jQ4:fHO2S60fHfGQ3KQ3MQ3QQ3RQ3SQ3TQ3UQ3Vp-0Q11Q11Q3dQ3XO1Q2=Q3XO1Q5wQ3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ5zQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3sQ3tQ40O4Q3vO7O7Q3wQ3nO1Q43O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB012?S61p-0Q11Q11Q1?f2Q13f1f0O2O2Q13Q1@Q1jf1f2O2O2pB1000pB1125pB1126pB112?S62f0Q13Q1@fMO2fMQ1BQ1CfNO1O1S63fJO4pB2128pB212;pB212<pB212DpB212EQ3KQ3MQ3QQ3RQ3SQ3TQ3UQ3Vp-0p-0Q11Q11Q11Q11Q4?Q2=Q3XO1Q3eQ11Q3eQ11Q4AQ11O1f2Q56O4f1Q3hO4Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ5xQ3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ4FQ5BO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ4JQ3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ5yQ4HO7Q3wQ3nO1Q4KO8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012?pB012@S64p-0p-0Q11Q11Q11Q11Q1HQ11f1Q1@O3Q47pB1000S65Q1?Q49f5O2Q13Q1Sf2f5O2f4O2Q1?Q49f8O2Q4QpB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112?pB112@S66f0Q13fMQ63O2S67Q1LQ1TQ1CfNO1O1S68Q1YO2Q68Q1UQ11Q1VQ1CfNO1O1S69O2fMQ63f>fBfCfJO:pB2128pB212;pB212<pB212DpB212EO6Q11Q4TQ11f0Q1hQ11Q1VQ1CfJO1O1Q1jQ1BQ1CfJO1O1fIO2fIO4O3Q4WpB1000pB112Ag01cTS6:Q1KfJO1Q1FO2Q2cQ1LQ1KfJO1Q1FO2Q13Q1FQ1KfJO1O2Q1nQ1KfJO1Q1FO2O3Q1nQ1KfKO1Q1FO2Q1\Q2cQ1LQ1KfLO1Q1FO2Q13Q1FQ1KfLO1O2Q1?Q12Q1^Q1aQ1bQ1cQ1\Q10Q1nQ1DQ1\Q10f1Q1dQ1cQ1bfNQ1jQ1DfNO1Q14fNO1O2S6;O2Q1pQ11Q1gfNO1Q1@Q1gfNO1Q14fNO1Q6;O6O2S6<Q1SQ1KfNO1Q15Q17O1O2O2S6=Q6<n0100000020000S6>O1S6?Q1JQ6>O1O2Q1aQ6>Q6?O2Q6>n0100000020101S6@Q1fQ11Q1gQ6@O1Q1DQ6@O1S6AQ1hQ11Q1VQ1CQ6@O1S6BO1S6CQ1jQ1BQ6BO1fMO2fMO4O4O2Q1SQ6AfMO2S6DO2Q1SQ1JQ6@O1S6EQ1{fMQ1|Q1jQ14Q6@O1S6FQ6EO2O1O2O2O2Q6DO2O1Q1?Q1?Q1HQ11Q21Q6@O1Q21fNO1O3Q1?Q1HQ11Q22Q6@O1Q22fNO1O3Q1?Q1HQ11Q23Q6@O1Q23fNO1O3Q1?Q1HQ11Q24Q6@O1Q24fNO1O3Q1?Q1HQ11Q25Q6@O1Q25fNO1O3Q1?Q1HQ11Q26Q6@O1Q26fNO1O3Q1?Q1HQ11Q6FQ14fNO1O3S6GQ1?Q1HQ11Q28Q6BO1Q28Q1CfNO1O1S6HO3Q1?Q1HQ11Q2;Q6BO1Q2;Q1CfNO1O1S6IO3Q1?Q1HQ2=Q11O1Q2>Q6BO1Q2>Q1CfNO1O1S6JO3Q1HQ2@Q6CQ69O3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ6BQ1CfNO1O3Q6GO2O2O2f1Q1LQ1KfMO1Q1FO2Q6:Q6;Q1JfNO1O2S6KQ2cQ1LQ6;Q1JfNO1O2Q13Q1JfNO1Q6;O2Q1nQ6;Q1JfNO1O2O3S6LQ1nQ1jQ1DfOO1Q14fOO1O2Q1JfOO1O2S6MQ1\Q2cQ1LQ1jQ1DfPO1Q14fPO1O2S6NQ1JfPO1O2S6OQ13Q1JfPO1Q6NO2S6PQ1?Q12Q1^Q1aQ1bQ1cQ1\Q10f1Q1aQ1dQ1cQ1bfRQ1jQ1DfRO1Q14fRO1O2S6QO2Q1pQ11Q1gfRO1Q1@Q1gfRO1Q14fRO1Q6QO6S6RO2S6SQ1SQ1KfRO1Q15Q17O1O2O2S6TQ6QO2S6UQ6Tn0100000020000S6VQ1fQ11Q1gQ6VO1Q1DQ6VO1S6WQ1hQ11Q1VQ1CQ6VO1S6XO1S6YQ1jQ1BQ6XO1fQO2fQO4O4O2Q1SQ6WfQO2S6ZO2Q1SQ1JQ6VO1S6[Q1{fQQ1|Q1jQ14Q6VO1S6\Q6[O2O1O2O2O2Q6ZO2O1Q1?Q1?Q1HQ11Q21Q6VO1Q21fRO1O3Q1?Q1HQ11Q22Q6VO1Q22fRO1O3Q1?Q1HQ11Q23Q6VO1Q23fRO1O3Q1?Q1HQ11Q24Q6VO1Q24fRO1O3Q1?Q1HQ11Q25Q6VO1Q25fRO1O3Q1?Q1HQ11Q26Q6VO1Q26fRO1O3Q1?Q1HQ11Q6\Q14fRO1O3S6]Q1?Q1HQ11Q28Q6XO1Q28Q1CfRO1O1S6^O3Q1?Q1HQ11Q2;Q6XO1Q2;Q1CfRO1O1S6_O3Q1?Q1HQ2=Q11O1Q2>Q6XO1Q2>Q1CfRO1O1S6`O3Q1HQ2@Q6YQ1VQ1CfRO1O1S6aO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ6XQ1CfRO1O3Q6]O2O2O2f1Q1LQ1jQ1DfQO1Q14fQO1O2S6bQ1JfQO1O2S6cQ2DQ12Q1^Q1aQ1bQ1cQ6UQ1fQ11Q6RQ6QQ1hQ11Q6aQ1jQ1BQ1CfRO1O1fQO2fQO4O4S6dO2Q1SQ6QfQO2S6eO2Q1SQ6QQ1{fQQ1|Q1jQ14fRO1Q6QO2O1O2O2S6fO2Q6eO2O1Q1?Q1?Q1HQ11Q21fRO1Q21fRO1O3S6gQ1?Q1HQ11Q22fRO1Q22fRO1O3S6hQ1?Q1HQ11Q23fRO1Q23fRO1O3S6iQ1?Q1HQ11Q24fRO1Q24fRO1O3S6jQ1?Q1HQ11Q25fRO1Q25fRO1O3S6kQ1?Q1HQ11Q26fRO1Q26fRO1O3S6lQ1?Q1HQ11Q14fRO1Q14fRO1O3S6mQ1?Q1HQ11Q6^Q6^O3S6nQ1?Q1HQ11Q6_Q6_O3S6oQ1?Q1HQ2=Q11O1Q6`Q6`O3S6pQ1HQ2@Q6aQ6aO3S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{Q1?Q1HQ2BQ1CfRO1Q1CfRO1O3S6|Q6mO2S6}O2S6~g01d6Q1gfRO1Q1@Q1gfRO1Q14fRO1Q6QO5S70Q1Hg01eYS71Q11O1Q6RQ1fQ11Q1gfRO1Q1@Q1hQ11Q1gfRO1Q14fRO1Q6QO4O4O3S72g01flS73Q1jQ1DfSO1Q14fSO1O2S74fRQ14fSO1Q3KQ3MQ3QQ3RQ3SQ3TQ3UQ3Vp-0Q11Q11Q11Q11Q3WQ3XQ3YQ3ZQ11Q3[Q11Q3\Q3\Q3`O1S75O1S76O2Q3ZQ11Q3[Q11Q75O2S77Q3ZQ11g01hMS78Q11g01i6Q11g01iWQ17O1O2S79Q4;O3Q3bO3O3O3Q3cO2Q3dQ3XO1O3Q2=Q3XO1Q3eQ11Q3eQ11Q4AQ11O1f2Q4@O4f1Q3hO4Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q41Q11Q3rQ11Q16Q1NQ17O1O1S7:O2S7;Q40O3Q3tQ3uO4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3uQ5RQ3sO4Q3vO7S7<Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3|Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q7;Q3yQ5=Q11Q5>Q3sO3S7=O4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q40Q3tQ7=O4Q3vO7S7>Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3~Q5BO7S7?Q3wQ3nO1Q3}Q3lQ11O1Q3mQ3nQ3nQ3oQ43Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q42Q3tQ3sO4Q3vO7O7O8O8O8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012?p-0Q11Q11Q11Q11Q13Q1jf3f0O2S7@f2O2S7AQ1Lf3f2O2S7BQ1HQ11f4Q1@O3Q47pB1000S7CQ1HQ11f6Q5HO3S7DQ13f4Q1EQ1Ff5O2S7EO2Q1?Q13Q1@f7O2f9O2Q1?Q13Q1@Q1jf6f7O2S7FO2Q13Q7Ff7O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112?f0Q13fWQ4ZO2S7GQ1IfXO1fWQ14fXO1Q1DfXO1f@fDfHfQfSfTO;pB2128pB212<pB212DpB212EpB212FQ3KQ3MQ3QQ3RQ3SQ3TQ3UQ3VQ11Q3dQ3XO1Q2=Q3XO1Q3fQ11f1O2S7HQ3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q40Q3tQ3zQ11Q1>O2O4Q3vO7Q3wQ3nO1Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q40Q5RQ5SQ11Q5>Q5TQ1;O1O3O4Q3vO7O8Q44Q45pB2122pB2123pB2124pB0125S7IQ11Q13f0Q1>O2Q1Lf1Q1YO2pB1000pB1125S7Jf0Q14fXO1fUO2pB2128pB212<pB212DpB212EpB212FS7KQ3KQ3MQ3QQ3RQ3SQ3TQ3UQ3Vp-0Q11Q3dQ3XO1Q2=Q3XO1Q7HQ3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ5NQ4GQ3lQ11O1Q3mQ3nQ3nQ3of3O6O7Q3wQ3nO1Q5NO8Q44Q45pB2122pB2123pB2124pB0125pB012?S7Lp-0Q11Q1?Q4]f1O2Q4UpB1000pB1125pB112?S7Mf0Q7GfWfTO3pB2128pB212<pB212DpB212EpB212FS7NO6S7OQ1?Q1HQ11g01j5S7PQ74fRQ14fSO1O3S7QQ1SQ74Q1\Q11Q1nfRQ1jQ14fSO1Q74O2S7RO2fRQ7Rn0100000020000O2O3Q1?Q13Q74Q7QO2Q13Q7QQ14fSO1O2O2O2S7SQ1?Q1HQ11Q7PQ1jQ1DfTO1Q14fTO1O2S7TfSQ14fTO1O3S7UQ1SQ7TQ1\Q11Q1nfSQ1jQ14fTO1Q7TO2S7VO2fSQ7Vn0100000020000O2O3S7WQ1?Q13Q7TQ7UO2Q13Q7UQ14fTO1O2O2S7XQ12Q1^Q1aQ1bQ1cQ1aQ1dQ1cQ1bfUQ1jQ1DfUO1Q14fUO1O2S7YO2Q1pQ11Q1gfUO1Q1@Q1gfUO1Q14fUO1Q7YO6S7ZO2S7[Q1SQ1KfUO1Q15Q17O1O2O2S7\Q7YO2Q1fQ11Q7ZQ7YQ1hQ11Q1VQ1CfUO1O1Q1jQ1BQ1CfUO1O1fTO2fTO4O4S7]O2Q1SQ7YfTO2S7^O2Q1SQ7YQ1{fTQ1|Q1jQ14fUO1Q7YO2O1O2O2S7_O2Q7^O2O1f0Q1HQ11Q7PQ1jQ1DfVO1Q14fVO1O2S7`fUQ14fVO1O3Q1SQ7`Q1\Q11Q1nfUQ1jQ14fVO1Q7`O2S7aO2fUQ7an0100000020000O2O3S7bQ1?Q13Q1jQ1DfWO1Q14fWO1O2S7cQ7PQ7cfVQ14fWO1O3S7dO2Q13Q7dQ14fWO1O2O2S7eQ12fXQ12Q1^Q1aQ1bQ1cQ1aQ1dQ1cQ1bfYQ1jQ1DfYO1Q14fYO1O2S7fO2Q1pQ11Q1gfYO1Q1@Q1gfYO1Q14fYO1Q7fO6S7gO2S7hQ1SQ1KfYO1Q15Q17O1O2O2S7iQ7fO2Q1fQ11Q7gQ7fQ1hQ11Q4\Q1jQ4[fXO2fXO4O4S7jO2Q1SQ7ffXO2S7kO2Q1SQ7fQ1{fXQ1|Q1jQ14fYO1Q7fO2O1O2O2S7lO2Q7kO2O1fVQ1?Q13Q1@Q23fiO1O2Q13Q23fiO1Q4XO2O2S7mQ1?Q13Q1@Q1TQ1CfjO1O1S7nO2Q1LQ7nQ1YO2O2S7oQ13Q1@Q1BQ1CfkO1O1O2S7pQ13Q1SQ1BQ1CflO1O1Q1TQ1CflO1O1O2Q1UQ11Q1VQ1CflO1O1O2O2S7qQ11Q1?Q4]Q1Lf0Q1UQ11Q1VQ1CfnO1O1O2O2O2Q1?Q13Q1@Q4^Q11Q1VQ1CfoO1O1f1O3S7rO2Q1LQ7rQ4VO2O2pB1000pB112BS7sQ1?Q13Q1@Q4`Q1CfnO1O1S7tO2Q1LQ7tQ4cO2O2S7uQ1?Q13Q1@Q2;Q1CfoO1O1S7vO2Q1LQ7vQ4cO2O2S7wQ1?Q13Q1@Q4efpO1O2Q13Q4efpO1Q1FO2O2S7xQ13Q15Q17O1Q4efqO1O2Q1?Q13Q1@Q4fQ1CfrO1O1S7yO2Q1LQ7yQ4cO2O2pB1000S7zQ13Q1DfrO1Q1EQ1FQ14frO1O2S7{O2S7|Q1?Q13Q1@Q1GfsO1O2Q13Q1GfsO1Q1DfsO1O2O2S7}Q1HQ11Q1IftO1Q1EQ1FQ14ftO1O2O3S7~Q1?Q13Q1@Q1JfuO1O2Q13Q1JfuO1Q14fuO1O2O2S80Q1?Q13Q1@Q1KfvO1O2Q1LQ1KfvO1Q1RO2O2S81Q1?Q13Q1@Q4hfwO1O2Q1LQ4hfwO1Q4cO2O2S82Q1?Q13Q4iQ26fxO1O2Q1LQ26fxO1Q4kO2O2S83Q11Q1?Q4]Q1Lf0Q1EQ1FQ14fzO1O2O2O2Q1?Q13Q1@Q4^Q11Q1gf{O1f1O3S84O2Q1LQ84Q4VO2O2pB1000pB112CS85Q4mQ1^Q1aQ1bQ1cQ1aQ1dQ1cQ1bfzQ1jQ1DfzO1Q14fzO1O2S86O2Q1pQ11Q1gfzO1Q1@Q1gfzO1Q14fzO1Q86O6S87O2S88Q1SQ1KfzO1Q15Q17O1O2O2S89Q86O2Q1fQ11Q87Q86Q1hQ11Q1VQ1CfzO1O1Q1jQ1BQ1CfzO1O1fyO2fyO4O4S8:O2Q1SQ86fyO2S8;O2Q1SQ86Q1{fyQ1|Q1jQ14fzO1Q86O2O1O2O2S8<O2Q8;O2S8=f@Q1?Q13Q1@Q23Q8=O1S8>O2Q13Q8>Q4XO2O2efnQ1?Q13Q1@Q1TQ1CQ8=O1S8?O1S8@O2Q1LQ8@Q1YO2O2efpQ13Q1@Q1BQ8?O1S8AO2efoQ13Q1SQ8AQ8@O2Q1UQ11Q1VQ8?O1O2O2ef<Q11Q1?Q4]Q1Lf0Q1UQ11Q1VQ1CQ1^Q1aQ1bQ1cQ1aQ1dQ1cQ1bf{Q1jQ1Df{O1Q14f{O1O2S8BO2Q1pQ11Q1gf{O1Q1@Q1gf{O1Q14f{O1Q8BO6S8CO2S8DQ1SQ1Kf{O1Q15Q17O1O2O2S8EQ8BO2Q1fQ11Q8CQ8BQ1hQ11Q1VQ1Cf{O1O1Q1jQ1BQ1Cf{O1O1fzO2fzO4O4S8FO2Q1SQ8BfzO2S8GO2Q1SQ8BQ1{fzQ1|Q1jQ14f{O1Q8BO2O1O2O2S8HO2Q8GO2S8IO1S8JO1O2O2O2Q1?Q13Q1@Q4^Q11Q1VQ1CQ1^Q1aQ1bQ1cQ1aQ1dQ1cQ1bf|Q1jQ1Df|O1Q14f|O1O2S8KO2Q1pQ11Q1gf|O1Q1@Q1gf|O1Q14f|O1Q8KO6S8LO2S8MQ1SQ1Kf|O1Q15Q17O1O2O2S8NQ8KO2Q1fQ11Q8LQ8KQ1hQ11Q1VQ1Cf|O1O1Q1jQ1BQ1Cf|O1O1f{O2f{O4S8OO4S8PO2Q1SQ8Kf{O2S8QO2Q1SQ8KQ1{f{Q1|Q1jQ14f|O1Q8KO2O1O2O2S8RO2Q8QO2S8SO1O1f1O3S8TO2Q1LQ8TQ4VO2O2pB1000pB112Bef;Q1?Q13Q1@Q4`Q8?O1S8UO2Q1LQ8UQ4cO2O2ef:Q1?Q13Q1@Q2;Q8?O1S8VO2Q1LQ8VQ4cO2O2ef9Q1?Q13Q1@Q4eQ8=O1S8WO2Q13Q8WQ1FO2O2ef8Q13Q15Q17O1Q8WO2Q1?Q13Q1@Q4fQ8JO1S8XO2Q1LQ8XQ4cO2O2pB1000eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54p-0p-0Q11Q11Q11Q11Q3WQ3XQ3YQ3ZQ11Q77Q3ZQ11Q3aQ4=O3S8YO3Q3cO2Q3dQ3XO1O3Q2=Q3XO1Q3eQ11Q3eQ11Q4AQ11O1f2Q3eQ11Q4AQ11O1f4Q4@O4S8ZO4f1Q3hO4S8[Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q42Q5RQ3rQ11Q16Q1OO1O2S8\O4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ7<Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3|Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ5BQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q8\Q3tQ3sO4Q3vO7O7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3~Q4HO7S8]Q3wQ3nO1Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q4IQ11Q42Q3uO3S8^Q3tQ7=O4Q3vO7S8_O8O8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012?pB012@p-0p-0Q11Q11Q11Q11Q1LQ1jf0f1O2S8`f3O2Q7BQ7CQ1?f7Q13f6f4O2O2Q4OQ13Q1SQ1jf5f6O2f7O2S8aQ1EQ1Ff6O2S8bO2pB1000pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112?pB112@f0Q13p+01CQ1BQ1Cp+01DO1O1O2S8cQ13Q1@Q1Jp+01DO1O2Q1Jp+01DO1p+01CQ14p+01DO1Q1Dp+01DO1fafofsf{p+01@O;pB2128pB212<pB212DpB212EpB212FpB212Gi2\6__sat8pB212\i2]6__sat9pB212]i2^7__sat10pB212^S8dQ13Q1DQ8=O1S8eQ1EQ1FQ14Q8=O1S8fO2S8gO2eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54p-0Q11Q11Q11Q11Q3WQ3XQ3YQ3ZQ11Q77Q3ZQ11Q3aQ3ZQ11Q4;Q3ZQ11Q78Q11Q79Q4<O3Q3bO3S8hO3O3O3Q3cO2Q3dQ3XO1O3Q2=Q3XO1Q3eQ11Q3gf1Q3eQ11Q8Zf3Q4AQ11O1O4O4S8iQ3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q41Q11Q3rQ11Q1NQ7:O1O2S8jQ40O3S8kQ3tQ3uO4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ7<Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3|Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q8jQ3yQ7=O4Q3vO7S8lQ3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ7?Q3wQ3nO1Q3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ8^O4Q3vO7S8mQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q8^Q3tQ8^O4Q3vO7O7S8nO8O8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012?p-0Q11Q11Q11Q11Q7AQ7BQ7CQ7DQ1?Q4Nf8O2S8oQ1?Q13Q1@Q8aO2Q13Q8aQ8aO2O2pB1000pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112?f0Q8cQ1Ip+01DO1p+01CQ14p+01DO1Q1Dp+01DO1fkfofsf|p+01@O:pB2128pB212<pB212DpB212EpB212FpB212GpB212\pB212]pB212^S8pQ1?Q13Q1@Q1GQ8=O1S8qO2Q13Q8qQ8eO2O2efsQ1HQ11Q1IQ8=O1Q8gO3eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54p-0Q11Q11Q11Q11Q11Q3WQ3XQ3YQ3ZQ11Q3[Q11Q3\Q76O1O2Q3ZQ11Q77Q3ZQ11Q3aQ8hO3O3O3Q3cO2Q3dQ3XO1O3Q2=Q3XO1Q3eQ11Q3eQ11Q4AQ11O1f2Q3eQ11Q4Bf5Q4AQ11O1O4O4f1Q3eQ11Q3eQ11Q4AQ11O1f5Q4@O4f3Q4AQ11O1O4O4Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q42Q3tQ8^O4Q3vO7Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q8^Q3tQ3sO4Q3vO7S8rO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q8kQ3tQ3rQ11Q16Q1NQ18O1O1O2S8sO4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q8sQ5RQ3sO4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3xQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q8sQ3yQ3{O4Q3vO7O6S8tQ3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ8lQ3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ8sO4Q3vO7Q4HO7S8uQ3wQ3nO1Q3}Q3lQ11O1Q3mQ3nQ3nQ3oQ8mQ8rO7O8O8O8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012>pB012?p-0Q11Q11Q11Q11Q11Q1?Q13Q8`Q1SQ8`f2O2S8vO2Q13Q8vf1O2O2Q13Q1jf4f1O2f5O2Q1Lf6f3O2Q1HQ11f7Q1@O3Q47pB1000Q1HQ11f7Q7EO3Q1?Q13Q1@f9O2f:O2Q1?Q13Q1@Q1SQ7Ff8O2S8wO2Q13Q8wf7O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112>pB112?f0Q8cp+01CQ1Ip+01DO1Q1{p+01CQ1|Q1jQ14p+01DO1Q1jQ1Dp+01DO1Q14p+01DO1O2O2O1O2Q14p+01DO1Q1Dp+01DO1f[fkfofsf|p+01@O<pB2128pB212<pB212DpB212EpB212FpB212GpB212\pB212]pB212^S8xQ1?Q13Q1@Q1JQ8=O1S8yO2Q13Q8yQ8fO2O2eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54p-0p-0Q11Q11Q3dQ3XO1Q2=Q3XO1Q3eQ11Q4AQ11O1f1Q3eQ11Q3eQ11Q3eQ11Q3gf2Q4AQ11O1O4f2Q4AQ11O1O4f2Q4AQ11O1O4O4Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q40Q5RQ5>O4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ5:Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ5AQ5zO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ5NQ4GQ3lQ11O1Q3mQ3nQ3nQ3of5O6S8zO7Q3wQ3nO1Q3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ4IQ11Q40Q3zQ11Q15Q17O1O2O3S8{O4Q3vO7Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q8{Q5RQ5UO4Q3vO7O7O8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB012?pB012@p-0p-0Q11Q11Q1Lf0Q1FO2Q5{Q5|Q1?Q5Df6O2Q1?Q13Q1@Q1Sf4Q15Q17O1O2S8|O2Q1LQ8|Q1RO2O2pB1000pB1000pB1000pB1000pB1125pB1126pB112?pB112@f0Q1LQ1Kp+01DO1Q1RO2Q8cp+01CQ1Kp+01DO1fefsp+01@f<O8pB2128pB212<pB212DpB212EpB212FpB212GpB212\pB212]pB212^S8}Q1?Q13Q1@Q1KQ8=O1S8~O2Q1LQ8~Q1RO2O2ef2Q1?Q13Q1@Q4hQ8=O1S90O2Q1LQ90Q4cO2O2ef1Q1?Q13Q4iQ26Q8=O1S91O2Q1LQ91Q4kO2O2eQ11Q1?Q4]Q1Lf0Q1EQ1FQ14f{O1O2O2O2Q5ZQ8LQ8KQ8OQ1EQ1FQ14f|O1O2Q11Q1?Q4]Q1Lf0Q1EQ1FQ14f}O1O2O2O2g01kSQ71Q11O1Q1fQ11Q1gf~O1Q1@Q1hQ11Q1gf~O1Q14f~O1Q1jQ1Df~O1Q14f~O1O2S92O4S93O4Q71Q11O1Q1?Q13Q1@Q4^Q11f0f2O3S94O2Q1LQ94Q4VO2O2i2_1ppB012_Q5ZQ1gf~O1Q1@Q93Q1EQ1FQ14f~O1O2f4fef1f0O8Q1pQ11Q1gf~O1Q1@Q1gf~O1Q14f~O1Q92O6f[O6i2`3Hj'pB012`i2a2j'pB012afbf1f0O8pB012HpB012CS95Q11Q1?Q4]Q1Lf0Q1EQ1FQ14Q8IO1O2O2O2Q1?Q13Q1@Q4^Q11Q1gQ8SO1f1O3S96O2Q1LQ96Q4VO2O2pB1000pB112CeOBpB012IpB012JpB012KpB012LpB012MpB012NpB012OpB012PpB012QpB012RpB012SpB012TpB012UpB012VpB012WpB012XpB012Yf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OAn1010000101A112Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12Ii2b3HiapB012bi2c2_HpB012cf1f0O2n2001000010121000000i2d2H1pB212di2e2EBpB212eQ2DQ6{Q6}Q2DQ6gQ6zQ2\Q11Q21fRO1O2Q2DQ6hQ6yQ2\Q11Q22fRO1O2Q2DQ6iQ6xQ2\Q11Q23fRO1O2Q2DQ6jQ6wQ2\Q11Q24fRO1O2Q2DQ6kQ6vQ2\Q11Q25fRO1O2Q2DQ6lQ6uQ2\Q11Q26fRO1O2Q2DQ6mQ6tQ2\Q11Q14fRO1O2S97Q2DQ6nQ6sQ2\Q11Q6^O2Q2DQ6oQ6rQ2\Q11Q6_O2Q2DQ6pQ6qQ2\Q2=Q11O1Q6`O2Q2\Q2@Q6aO2O4O4O4O4O4O4O4O4O4O4Q2DQ6|Q6mQ2\Q2BQ1CfRO1O2Q97O4O4S98O4Q1?Q12Q1^Q1aQ1bQ1cQ6UQ1fQ11Q1gQ6UO1Q1DQ6UO1S99Q1hQ11Q1VQ1CQ6UO1S9:O1S9;Q1jQ1BQ9:O1fQO2fQO4O4O2Q1SQ99fQO2S9<O2Q1SQ1JQ6UO1S9=Q1{fQQ1|Q1jQ14Q6UO1S9>Q9=O2O1O2O2O2Q9<O2O1Q1?Q1?Q1HQ11Q21Q6UO1Q21fRO1O3Q1?Q1HQ11Q22Q6UO1Q22fRO1O3Q1?Q1HQ11Q23Q6UO1Q23fRO1O3Q1?Q1HQ11Q24Q6UO1Q24fRO1O3Q1?Q1HQ11Q25Q6UO1Q25fRO1O3Q1?Q1HQ11Q26Q6UO1Q26fRO1O3Q1?Q1HQ11Q9>Q14fRO1O3S9?Q1?Q1HQ11Q28Q9:O1Q6^O3Q1?Q1HQ11Q2;Q9:O1Q6_O3Q1?Q1HQ2=Q11O1Q2>Q9:O1Q6`O3Q1HQ2@Q9;Q6aO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ9:Q1CfRO1O3Q9?O2O2O2ei2f2H0pB012ff0O1Q13Q1JfQO1Q6bO2S9@Q2DQ12Q1^Q1aQ1bQ1cQ6TQ6dO2Q6eO2Q1SQ1JfRO1Q1{fQQ1|Q1jQ14fRO1Q1JfRO1O2O1O2O2S9AO2Q6eO2O1Q6~Q70Q72Q73Q1JfSO1fRQ14fSO1Q3KQ3MQ3QQ3RQ3SQ3TQ3UQ3VQ11Q11Q3dQ3XO1Q2=Q3XO1Q5wQ3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ5NQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q40Q3tQ3sO4Q3vO7O7S9BQ3wQ3nO1Q9BO8Q44Q45pB2122pB2123pB2124pB0125pB0126S9CQ11Q11Q1?Q4]Q13f0f1O2O2Q1?Q4UQ46O2pB1000pB1125pB1126S9Df0Q14fXO1Q1JfXO1fPO3pB2128pB212<pB212DpB212EpB212FQ7KQ7NO6S9EQ1?Q1HQ11Q7PQ1JfSO1fRQ14fSO1O3S9FQ1SQ1JfSO1Q1\Q11Q1nfRQ1jQ14fSO1Q1JfSO1O2S9GO2fRQ9Gn0100000020000O2O3Q1?Q13Q1JfSO1Q9FO2Q13Q9FQ14fSO1O2O2O2S9HQ1?Q1HQ11Q7PQ1JfTO1fSQ14fTO1O3S9IQ1SQ1JfTO1Q1\Q11Q1nfSQ1jQ14fTO1Q1JfTO1O2S9JO2fSQ9Jn0100000020000O2O3S9KQ1?Q13Q1JfTO1Q9IO2Q13Q9IQ14fTO1O2O2S9LQ12Q1^Q1aQ1bQ1cQ7\Q7]O2Q7^O2Q1SQ1JfUO1Q1{fTQ1|Q1jQ14fUO1Q1JfUO1O2O1O2O2S9MO2Q7^O2O1f0Q1HQ11Q7PQ1JfVO1fUQ14fVO1O3Q1SQ1JfVO1Q1\Q11Q1nfUQ1jQ14fVO1Q1JfVO1O2S9NO2fUQ9Nn0100000020000O2O3S9OQ1?Q13Q1JfWO1Q7PQ1JfWO1fVQ14fWO1O3S9PO2Q13Q9PQ14fWO1O2O2S9QQ12fXQ12Q1^Q1aQ1bQ1cQ7iQ7jO2Q7kO2Q1SQ1JfYO1Q1{fXQ1|Q1jQ14fYO1Q1JfYO1O2O1O2O2S9RO2Q7kO2O1fVQ7mQ7oQ7pQ7qQ7sQ7uQ7wQ7xQ7zQ7|Q7}Q7~Q80Q81Q82Q83Q85Q4mQ1^Q1aQ1bQ1cQ89Q8:O2Q8;O2Q1SQ1JfzO1Q1{fyQ1|Q1jQ14fzO1Q1JfzO1O2O1O2O2S9SO2Q8;O2S9Tf@Q1?Q13Q1@Q23Q9TO1S9UO2Q13Q9UQ4XO2O2efnQ1?Q13Q1@Q1TQ1CQ9TO1S9VO1S9WO2Q1LQ9WQ1YO2O2efpQ13Q1@Q1BQ9VO1S9XO2efoQ13Q1SQ9XQ9WO2Q1UQ11Q1VQ9VO1O2O2ef<Q11Q1?Q4]Q1Lf0Q1UQ11Q1VQ1CQ1^Q1aQ1bQ1cQ8EQ8FO2Q8GO2Q1SQ1Jf{O1Q1{fzQ1|Q1jQ14f{O1Q1Jf{O1O2O1O2O2S9YO2Q8GO2S9ZO1S9[O1O2O2O2Q1?Q13Q1@Q4^Q11Q1VQ1CQ1^Q1aQ1bQ1cQ8NQ8PO2Q8QO2Q1SQ1Jf|O1Q1{f{Q1|Q1jQ14f|O1Q1Jf|O1O2O1O2O2S9\O2Q8QO2S9]O1O1f1O3S9^O2Q1LQ9^Q4VO2O2pB1000pB112Bef;Q1?Q13Q1@Q4`Q9VO1S9_O2Q1LQ9_Q4cO2O2ef:Q1?Q13Q1@Q2;Q9VO1S9`O2Q1LQ9`Q4cO2O2ef9Q1?Q13Q1@Q4eQ9TO1S9aO2Q13Q9aQ1FO2O2ef8Q13Q15Q17O1Q9aO2Q1?Q13Q1@Q4fQ9[O1S9bO2Q1LQ9bQ4cO2O2pB1000eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54p-0Q11Q11Q11Q3WQ3XQ3YQ8YQ3cO2Q3dQ3XO1O3S9cQ2=Q3XO1Q3iQ3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ7<Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3|Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ7>Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3~Q8zO7Q3wQ3nO1Q8_O8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012?p-0Q11Q11Q11Q1Lf2f1O2Q48Q13f2Q1EQ1Ff3O2O2Q4MQ13Q1SQ4Pf6O2S9dQ7EO2pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112?f0Q8cp+01CQ14p+01DO1Q1Dp+01DO1fofsf~p+01@O8pB2128pB212<pB212DpB212EpB212FpB212GpB212\pB212]pB212^S9eQ13Q1DQ9TO1S9fQ1EQ1FQ14Q9TO1S9gO2S9hO2eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54p-0p-0Q11Q11Q11Q11Q3WQ3XQ3YQ3ZQ11Q3aQ4>O3Q3cO2Q3dQ3XO1O3S9iQ2=Q3XO1Q8[Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q8\Q3tQ42O4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3|Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ8\O4Q3vO7Q5BO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ8]Q3wQ3nO1Q8nO8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012?pB012@p-0p-0Q11Q11Q11Q11Q13f3Q8`O2Q48Q4MQ1?Q4Lf8O2Q1?Q13Q1@Q9dO2Q13Q9dQ9dO2O2pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112?pB112@f0Q8cQ13Q1Jp+01DO1Q14p+01DO1O2S9jQ1Jp+01DO1p+01CQ14p+01DO1Q1Dp+01DO1fafsf{p+01@O:pB2128pB212<pB212DpB212EpB212FpB212GpB212\pB212]pB212^Q1?Q13Q1@Q1GQ9TO1S9kO2Q13Q9kQ9fO2O2efsQ1HQ11Q1IQ9TO1Q9hO3eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54p-0p-0Q11Q11Q11Q11Q3WQ3XQ3YQ3ZQ11Q77Q4=O3Q3cO2Q3dQ3XO1O3Q2=Q3XO1Q3eQ11Q3eQ11Q4AQ11O1f2Q57O4f1Q3hO4Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q40Q3tQ4IQ11Q40Q3sO3S9lO4Q3vO7Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q9lQ3tQ3uO4Q3vO7S9mO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ8tQ3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ5NQ5BO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ8uQ3wQ3nO1Q3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ9lO4Q3vO7S9nQ9mO7O8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012?pB012@S9op-0p-0Q11Q11Q11Q11Q1?Q13f0Q1Sf0f1O2S9pO2Q13Q9pf2O2O2Q7CQ1?Q1Af6O2Q8oQ1?Q13Q1@Q1Sf4f5O2S9qO2Q13Q9qf6O2O2pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112?pB112@S9rf0Q8cQ9jp+01CQ14p+01DO1Q1{p+01CQ1|Q1jQ14p+01DO1Q1Jp+01DO1O2O1O2Q1Jp+01DO1f[fsf{p+01@O:pB2128pB212<pB212DpB212EpB212FpB212GpB212\pB212]pB212^S9sQ1?Q13Q1@Q1JQ9TO1S9tO2Q13Q9tQ9gO2O2eQ8}Q1?Q13Q1@Q1KQ9TO1S9uO2Q1LQ9uQ1RO2O2ef2Q1?Q13Q1@Q4hQ9TO1S9vO2Q1LQ9vQ4cO2O2ef1Q1?Q13Q4iQ26Q9TO1S9wO2Q1LQ9wQ4kO2O2eQ95Q11Q1?Q4]Q1Lf0Q1EQ1FQ14Q9ZO1O2O2O2Q1?Q13Q1@Q4^Q11Q1gQ9]O1f1O3S9xO2Q1LQ9xQ4VO2O2pB1000pB112CeOBpB012IpB012JpB012KpB012LpB012MpB012NpB012OpB012PpB012QpB012RpB012SpB012TpB012UpB012VpB012WpB012XpB012Yf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OAn1010000101A112Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12IpB012bpB012cf1f0O2n2001000010121000000pB212dpB212eQ98O4Q1?Q12Q1^Q1aQ1bQ1cQ6TQ1fQ11Q1gQ6TO1Q1DQ6TO1S9yQ1hQ11Q1VQ1CQ6TO1S9zO1S9{Q1jQ1BQ9zO1fQO2fQO4O4O2Q1SQ9yfQO2S9|O2Q1SQ1JQ6TO1S9}Q1{fQQ1|Q1jQ14Q6TO1S9~Q9}O2O1O2O2O2Q9|O2O1Q1?Q1?Q1HQ11Q21Q6TO1Q21fRO1O3Q1?Q1HQ11Q22Q6TO1Q22fRO1O3Q1?Q1HQ11Q23Q6TO1Q23fRO1O3Q1?Q1HQ11Q24Q6TO1Q24fRO1O3Q1?Q1HQ11Q25Q6TO1Q25fRO1O3Q1?Q1HQ11Q26Q6TO1Q26fRO1O3Q1?Q1HQ11Q9~Q14fRO1O3S:0Q1?Q1HQ11Q28Q9zO1Q6^O3Q1?Q1HQ11Q2;Q9zO1Q6_O3Q1?Q1HQ2=Q11O1Q2>Q9zO1Q6`O3Q1HQ2@Q9{Q6aO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ9zQ1CfRO1O3Q:0O2O2O2epB012ff0O1n200212A00001021100011000i2g2b0pB212gpB212AQ1?Q12Q1^Q1aQ1bQ1cQ1\Q10Q1nQ1DQ6=O1S:1Q1JQ6=O1O2Q1aQ6=Q:1O2Q6=n0100000020100S:2Q1fQ11Q1gQ:2O1Q1DQ:2O1S:3Q1hQ11Q1VQ1CQ:2O1S:4O1S:5Q1jQ1BQ:4O1fMO2fMO4O4O2Q1SQ:3fMO2S:6O2Q1SQ1JQ:2O1S:7Q1{fMQ1|Q1jQ14Q:2O1S:8Q:7O2O1O2O2O2Q:6O2O1Q1?Q1?Q1HQ11Q21Q:2O1Q21fNO1O3Q1?Q1HQ11Q22Q:2O1Q22fNO1O3Q1?Q1HQ11Q23Q:2O1Q23fNO1O3Q1?Q1HQ11Q24Q:2O1Q24fNO1O3Q1?Q1HQ11Q25Q:2O1Q25fNO1O3Q1?Q1HQ11Q26Q:2O1Q26fNO1O3Q1?Q1HQ11Q:8Q14fNO1O3S:9Q1?Q1HQ11Q28Q:4O1Q6HO3Q1?Q1HQ11Q2;Q:4O1Q6IO3Q1?Q1HQ2=Q11O1Q2>Q:4O1Q6JO3Q1HQ2@Q:5Q69O3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ:4Q1CfNO1O3Q:9O2O2O2ei2h1HpB012hf0O1Q13Q1FQ1KfMO1O2Q6KQ6LQ6MQ1\Q2cQ6OQ6PQ1?Q12Q1^Q1aQ1bQ1cQ1\Q10f1Q1aQ6SQ6QO2S::Q6Sn0100000020000S:;Q1fQ11Q1gQ:;O1Q1DQ:;O1S:<Q1hQ11Q1VQ1CQ:;O1S:=O1S:>Q1jQ1BQ:=O1fQO2fQO4O4O2Q1SQ:<fQO2S:?O2Q1SQ1JQ:;O1S:@Q1{fQQ1|Q1jQ14Q:;O1S:AQ:@O2O1O2O2O2Q:?O2O1Q1?Q1?Q1HQ11Q21Q:;O1Q21fRO1O3Q1?Q1HQ11Q22Q:;O1Q22fRO1O3Q1?Q1HQ11Q23Q:;O1Q23fRO1O3Q1?Q1HQ11Q24Q:;O1Q24fRO1O3Q1?Q1HQ11Q25Q:;O1Q25fRO1O3Q1?Q1HQ11Q26Q:;O1Q26fRO1O3Q1?Q1HQ11Q:AQ14fRO1O3S:BQ1?Q1HQ11Q28Q:=O1Q6^O3Q1?Q1HQ11Q2;Q:=O1Q6_O3Q1?Q1HQ2=Q11O1Q2>Q:=O1Q6`O3Q1HQ2@Q:>Q6aO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ:=Q1CfRO1O3Q:BO2O2O2f1Q6cQ2DQ12Q1^Q1aQ1bQ1cQ::Q6dO2Q6eO2Q6fO2Q6eO2O1Q6~Q70Q72Q7OQ7SQ1?Q7WQ7XQ12Q1^Q1aQ1bQ1cQ1aQ7[Q7YO2Q7]O2Q7^O2Q7_O2Q7^O2O1f0Q7bQ7eQ12fXQ12Q1^Q1aQ1bQ1cQ1aQ7hQ7fO2Q7jO2Q7kO2Q7lO2Q7kO2O1fVQ7mQ7oQ7pQ7qQ7sQ7uQ7wQ7xQ7zQ7|Q7}Q7~Q80Q81Q82Q83Q85Q4mQ1^Q1aQ1bQ1cQ1aQ88Q86O2Q8:O2Q8;O2Q8<O2Q8;O2S:Cf@Q1?Q13Q1@Q23Q:CO1S:DO2Q13Q:DQ4XO2O2efnQ1?Q13Q1@Q1TQ1CQ:CO1S:EO1S:FO2Q1LQ:FQ1YO2O2efpQ13Q1@Q1BQ:EO1S:GO2efoQ13Q1SQ:GQ:FO2Q1UQ11Q1VQ:EO1O2O2ef<Q11Q1?Q4]Q1Lf0Q1UQ11Q1VQ1CQ1^Q1aQ1bQ1cQ1aQ8DQ8BO2Q8FO2Q8GO2Q8HO2Q8GO2S:HO1S:IO1O2O2O2Q1?Q13Q1@Q4^Q11Q1VQ1CQ1^Q1aQ1bQ1cQ1aQ8MQ8KO2Q8PO2Q8QO2Q8RO2Q8QO2S:JO1O1f1O3S:KO2Q1LQ:KQ4VO2O2pB1000pB112Bef;Q1?Q13Q1@Q4`Q:EO1S:LO2Q1LQ:LQ4cO2O2ef:Q1?Q13Q1@Q2;Q:EO1S:MO2Q1LQ:MQ4cO2O2ef9Q1?Q13Q1@Q4eQ:CO1S:NO2Q13Q:NQ1FO2O2ef8Q13Q15Q17O1Q:NO2Q1?Q13Q1@Q4fQ:IO1S:OO2Q1LQ:OQ4cO2O2pB1000eQ8dQ13Q1DQ:CO1S:PQ1EQ1FQ14Q:CO1S:QO2S:RO2eQ8pQ1?Q13Q1@Q1GQ:CO1S:SO2Q13Q:SQ:PO2O2efsQ1HQ11Q1IQ:CO1Q:RO3eQ8xQ1?Q13Q1@Q1JQ:CO1S:TO2Q13Q:TQ:QO2O2efqQ1?Q13Q1@Q1KQ:CO1S:UO2Q1LQ:UQ1RO2O2ef2Q1?Q13Q1@Q4hQ:CO1S:VO2Q1LQ:VQ4cO2O2ef1Q1?Q13Q4iQ26Q:CO1S:WO2Q1LQ:WQ4kO2O2eQ95Q11Q1?Q4]Q1Lf0Q1EQ1FQ14Q:HO1O2O2O2Q1?Q13Q1@Q4^Q11Q1gQ:JO1f1O3S:XO2Q1LQ:XQ4VO2O2pB1000pB112CeOBpB012IpB012JpB012KpB012LpB012MpB012NpB012OpB012PpB012QpB012RpB012SpB012TpB012UpB012VpB012WpB012XpB012Yf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OAn1010000101A112Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12IpB012bpB012cf1f0O2n2001000010121000000pB212dpB212eQ98O4Q1?Q12Q1^Q1aQ1bQ1cQ::Q1fQ11Q1gQ::O1Q1DQ::O1S:YQ1hQ11Q1VQ1CQ::O1S:ZO1S:[Q1jQ1BQ:ZO1fQO2fQO4O4O2Q1SQ:YfQO2S:\O2Q1SQ1JQ::O1S:]Q1{fQQ1|Q1jQ14Q::O1S:^Q:]O2O1O2O2O2Q:\O2O1Q1?Q1?Q1HQ11Q21Q::O1Q21fRO1O3Q1?Q1HQ11Q22Q::O1Q22fRO1O3Q1?Q1HQ11Q23Q::O1Q23fRO1O3Q1?Q1HQ11Q24Q::O1Q24fRO1O3Q1?Q1HQ11Q25Q::O1Q25fRO1O3Q1?Q1HQ11Q26Q::O1Q26fRO1O3Q1?Q1HQ11Q:^Q14fRO1O3S:_Q1?Q1HQ11Q28Q:ZO1Q6^O3Q1?Q1HQ11Q2;Q:ZO1Q6_O3Q1?Q1HQ2=Q11O1Q2>Q:ZO1Q6`O3Q1HQ2@Q:[Q6aO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ:ZQ1CfRO1O3Q:_O2O2O2epB012ff0O1Q9@Q2DQ12Q1^Q1aQ1bQ1cQ6SQ6dO2Q6eO2Q9AO2Q6eO2O1Q6~Q70Q72Q9EQ9HQ1?Q9KQ9LQ12Q1^Q1aQ1bQ1cQ7[Q7]O2Q7^O2Q9MO2Q7^O2O1f0Q9OQ9QQ12fXQ12Q1^Q1aQ1bQ1cQ7hQ7jO2Q7kO2Q9RO2Q7kO2O1fVQ7mQ7oQ7pQ7qQ7sQ7uQ7wQ7xQ7zQ7|Q7}Q7~Q80Q81Q82Q83Q85Q4mQ1^Q1aQ1bQ1cQ88Q8:O2Q8;O2Q9SO2Q8;O2S:`f@Q1?Q13Q1@Q23Q:`O1S:aO2Q13Q:aQ4XO2O2efnQ1?Q13Q1@Q1TQ1CQ:`O1S:bO1S:cO2Q1LQ:cQ1YO2O2efpQ13Q1@Q1BQ:bO1S:dO2efoQ13Q1SQ:dQ:cO2Q1UQ11Q1VQ:bO1O2O2ef<Q11Q1?Q4]Q1Lf0Q1UQ11Q1VQ1CQ1^Q1aQ1bQ1cQ8DQ8FO2Q8GO2Q9YO2Q8GO2S:eO1S:fO1O2O2O2Q1?Q13Q1@Q4^Q11Q1VQ1CQ1^Q1aQ1bQ1cQ8MQ8PO2Q8QO2Q9\O2Q8QO2S:gO1O1f1O3S:hO2Q1LQ:hQ4VO2O2pB1000pB112Bef;Q1?Q13Q1@Q4`Q:bO1S:iO2Q1LQ:iQ4cO2O2ef:Q1?Q13Q1@Q2;Q:bO1S:jO2Q1LQ:jQ4cO2O2ef9Q1?Q13Q1@Q4eQ:`O1S:kO2Q13Q:kQ1FO2O2ef8Q13Q15Q17O1Q:kO2Q1?Q13Q1@Q4fQ:fO1S:lO2Q1LQ:lQ4cO2O2pB1000eQ9eQ13Q1DQ:`O1S:mQ1EQ1FQ14Q:`O1S:nO2S:oO2eQ8pQ1?Q13Q1@Q1GQ:`O1S:pO2Q13Q:pQ:mO2O2efsQ1HQ11Q1IQ:`O1Q:oO3eQ9sQ1?Q13Q1@Q1JQ:`O1S:qO2Q13Q:qQ:nO2O2efqQ1?Q13Q1@Q1KQ:`O1S:rO2Q1LQ:rQ1RO2O2ef2Q1?Q13Q1@Q4hQ:`O1S:sO2Q1LQ:sQ4cO2O2ef1Q1?Q13Q4iQ26Q:`O1S:tO2Q1LQ:tQ4kO2O2eQ95Q11Q1?Q4]Q1Lf0Q1EQ1FQ14Q:eO1O2O2O2Q1?Q13Q1@Q4^Q11Q1gQ:gO1f1O3S:uO2Q1LQ:uQ4VO2O2pB1000pB112CeOBpB012IpB012JpB012KpB012LpB012MpB012NpB012OpB012PpB012QpB012RpB012SpB012TpB012UpB012VpB012WpB012XpB012Yf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OAn1010000101A112Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12IpB012bpB012cf1f0O2n2001000010121000000pB212dpB212eQ98O4Q1?Q12Q1^Q1aQ1bQ1cQ6SQ1fQ11Q1gQ6SO1Q1DQ6SO1S:vQ1hQ11Q1VQ1CQ6SO1S:wO1S:xQ1jQ1BQ:wO1fQO2fQO4O4O2Q1SQ:vfQO2S:yO2Q1SQ1JQ6SO1S:zQ1{fQQ1|Q1jQ14Q6SO1S:{Q:zO2O1O2O2O2Q:yO2O1Q1?Q1?Q1HQ11Q21Q6SO1Q21fRO1O3Q1?Q1HQ11Q22Q6SO1Q22fRO1O3Q1?Q1HQ11Q23Q6SO1Q23fRO1O3Q1?Q1HQ11Q24Q6SO1Q24fRO1O3Q1?Q1HQ11Q25Q6SO1Q25fRO1O3Q1?Q1HQ11Q26Q6SO1Q26fRO1O3Q1?Q1HQ11Q:{Q14fRO1O3S:|Q1?Q1HQ11Q28Q:wO1Q6^O3Q1?Q1HQ11Q2;Q:wO1Q6_O3Q1?Q1HQ2=Q11O1Q2>Q:wO1Q6`O3Q1HQ2@Q:xQ6aO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ:wQ1CfRO1O3Q:|O2O2O2epB012ff0O1n200212A00001021100011000pB212gpB212AQ1?Q12Q1^Q1aQ1bQ1cQ1\Q10Q1nQ1DQ6<O1S:}Q1JQ6<O1O2Q1aQ6<Q:}O2Q6<n0100000020100S:~Q1fQ11Q1gQ:~O1Q1DQ:~O1S;0Q1hQ11Q1VQ1CQ:~O1S;1O1S;2Q1jQ1BQ;1O1fMO2fMO4O4O2Q1SQ;0fMO2S;3O2Q1SQ1JQ:~O1S;4Q1{fMQ1|Q1jQ14Q:~O1S;5Q;4O2O1O2O2O2Q;3O2O1Q1?Q1?Q1HQ11Q21Q:~O1Q21fNO1O3Q1?Q1HQ11Q22Q:~O1Q22fNO1O3Q1?Q1HQ11Q23Q:~O1Q23fNO1O3Q1?Q1HQ11Q24Q:~O1Q24fNO1O3Q1?Q1HQ11Q25Q:~O1Q25fNO1O3Q1?Q1HQ11Q26Q:~O1Q26fNO1O3Q1?Q1HQ11Q;5Q14fNO1O3S;6Q1?Q1HQ11Q28Q;1O1Q6HO3Q1?Q1HQ11Q2;Q;1O1Q6IO3Q1?Q1HQ2=Q11O1Q2>Q;1O1Q6JO3Q1HQ2@Q;2Q69O3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ;1Q1CfNO1O3Q;6O2O2O2epB012hf0O1n200212A00001021100011000pB212gpB212Ai2i3Hb2pB212ii2j3Hb1pB212jQ1?Q12Q1^Q1aQ1bQ1cQ5hQ1fQ11Q1gQ5hO1Q1DQ5hO1Q1hQ11Q1VQ1CQ5hO1S;7O1Q1jQ1BQ;7O1fGO2fGO4O4O2S;8Q1SQ1DQ;8O1fGO2O2S;9Q1SQ1JQ;9O1S;:Q1{fGQ1|Q1jQ14Q;9O1Q;:O2O1O2O2O2S;;Q1DQ;;O1O2S;<O1Q1?Q1?Q1HQ11Q21Q;<O1Q21fHO1O3Q1?Q1HQ11Q22Q;<O1Q22fHO1O3Q1?Q1HQ11Q23Q;<O1Q23fHO1O3Q1?Q1HQ11Q24Q;<O1Q24fHO1O3Q1?Q1HQ11Q25Q;<O1Q25fHO1O3Q1?Q1HQ11Q26Q;<O1Q26fHO1O3Q1?Q1HQ11Q14Q;<O1Q14fHO1O3S;=Q1?Q1HQ11Q28Q1CQ;<O1S;>O1Q5rO3Q1?Q1HQ11Q2;Q;>O1Q5sO3Q1?Q1HQ2=Q11O1Q2>Q;>O1Q5tO3Q1HQ2@Q1VQ;>O1Q5uO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ;>Q1CfHO1O3Q;=O2O2O2ei2k3HslpB012kf0O1Q1LfFQ5vO2Q2DQ12Q1^Q1aQ1bQ1cfHQ1fQ11Q1gfHO1Q1DfHO1Q1hQ11Q5uQ1jQ1BQ1CfHO1O1fGO2S;?fGO4O4O2S;@Q1SQ1DfHO1fGO2S;AO2Q1SQ1JfHO1Q1{fGQ1|Q1jQ14fHO1Q1JfHO1O2O1O2O2O2Q;AO2O1Q1?Q1?Q1HQ11Q21fHO1Q21fHO1O3S;BQ1?Q1HQ11Q22fHO1Q22fHO1O3S;CQ1?Q1HQ11Q23fHO1Q23fHO1O3S;DQ1?Q1HQ11Q24fHO1Q24fHO1O3S;EQ1?Q1HQ11Q25fHO1Q25fHO1O3S;FQ1?Q1HQ11Q26fHO1Q26fHO1O3S;GQ1?Q1HQ11Q14fHO1Q14fHO1O3S;HQ1?Q1HQ11Q5rQ5rO3S;IQ1?Q1HQ11Q5sQ5sO3S;JQ1?Q1HQ2=Q11O1Q5tQ5tO3S;KQ1HQ2@Q5uQ5uO3S;LO2S;MO2S;NO2S;OO2S;PO2S;QO2S;RO2S;SO2S;TO2S;UO2S;VQ1?Q1HQ2BQ1CfHO1Q1CfHO1O3S;WQ;HO2S;XO2Q3IfHQ;?fGfFQ3KQ3MQ3QQ3RQ3SQ3TQ3UQ3VQ61Q62f0Q13Q1@fLO2fLQ5}fIO4pB2128pB2129pB212:pB212;pB212<Q3KQ3MQ3QQ3RQ3SQ3TQ3UQ3VQ64Q66f0Q5~Q1LQ1TQ1CfMO1O1S;YQ1YO2Q;YQ1UQ11Q1VQ1CfMO1O1O2fLQ5}f=fAfBfIO:pB2128pB2129pB212:pB212;pB212<O6Q11Q4TQ11f0Q1hQ11Q4SQ60fHO4O3Q4WpB1000pB112AQ73Q1JfIO1fHQ14fIO1Q3KQ3MQ3QQ3RQ3SQ3TQ3UQ3VQ9CQ9Df0Q14fNO1Q1JfNO1fFO3pB2128pB212<pB212DpB212EpB212FQ3KQ3MQ3QQ3RQ3SQ3TQ3UQ3VQ7IQ7Jf0Q14fNO1fKO2pB2128pB212<pB212DpB212EpB212FQ3KQ3MQ3QQ3RQ3SQ3TQ3UQ3VQ7LQ7Mf0Q67fMfJO3pB2128pB212<pB212DpB212EpB212FO6Q1?Q1HQ11Q7PQ1JfIO1fHQ14fIO1O3S;ZQ1SQ1JfIO1Q1\Q11Q1nfHQ1jQ14fIO1Q1JfIO1O2S;[O2fHQ;[n0100000020000O2O3Q1?Q13Q1JfIO1Q;ZO2Q13Q;ZQ14fIO1O2O2O2Q1?Q1HQ11Q7PQ1JfJO1fIQ14fJO1O3S;\Q1SQ1JfJO1Q1\Q11Q1nfIQ1jQ14fJO1Q1JfJO1O2S;]O2fIQ;]n0100000020000O2O3Q1?Q13Q1JfJO1Q;\O2Q13Q;\Q14fJO1O2O2Q12Q1^Q1aQ1bQ1cfKQ1fQ11Q1gfKO1Q1DfKO1Q1hQ11Q1VQ1CfKO1O1Q1jQ1BQ1CfKO1O1fJO2fJO4O4O2Q1SQ1DfKO1fJO2S;^O2Q1SQ1JfKO1Q1{fJQ1|Q1jQ14fKO1Q1JfKO1O2O1O2O2O2Q;^O2O1f0Q1HQ11Q7PQ1JfLO1fKQ14fLO1O3Q1SQ1JfLO1Q1\Q11Q1nfKQ1jQ14fLO1Q1JfLO1O2S;_O2fKQ;_n0100000020000O2O3Q1?Q13Q1JfMO1Q7PQ1JfMO1fLQ14fMO1O3S;`O2Q13Q;`Q14fMO1O2O2Q12fNQ12Q1^Q1aQ1bQ1cfOQ1fQ11Q1gfOO1Q1DfOO1Q1hQ11Q1VQ1CfOO1O1Q1jQ1BQ1CfOO1O1fNO2fNO4O4O2Q1SQ1DfOO1fNO2S;aO2Q1SQ1JfOO1Q1{fNQ1|Q1jQ14fOO1Q1JfOO1O2O1O2O2O2Q;aO2O1fLQ1?Q13Q1@Q23f_O1O2Q13Q23f_O1Q4XO2O2Q1?Q13Q1@Q1TQ1Cf`O1O1S;bO2Q1LQ;bQ1YO2O2Q13Q1@Q1BQ1CfaO1O1O2Q13Q1SQ1BQ1CfbO1O1Q1TQ1CfbO1O1O2Q1UQ11Q1VQ1CfbO1O1O2O2Q11Q1?Q4]Q1Lf0Q1UQ11Q1VQ1CfdO1O1O2O2O2Q1?Q13Q1@Q4^Q11Q1VQ1CfeO1O1f1O3S;cO2Q1LQ;cQ4VO2O2pB1000pB112BQ1?Q13Q1@Q4`Q1CfdO1O1S;dO2Q1LQ;dQ4cO2O2Q1?Q13Q1@Q2;Q1CfeO1O1S;eO2Q1LQ;eQ4cO2O2Q1?Q13Q1@Q4effO1O2Q13Q4effO1Q1FO2O2Q13Q15Q17O1Q4efgO1O2Q1?Q13Q1@Q4fQ1CfhO1O1S;fO2Q1LQ;fQ4cO2O2pB1000Q13Q1DfhO1Q5YO2Q1?Q13Q1@Q1GfiO1O2Q13Q1GfiO1Q1DfiO1O2O2Q1HQ11Q1IfjO1Q1EQ1FQ14fjO1O2O3Q1?Q13Q1@Q1JfkO1O2Q13Q1JfkO1Q14fkO1O2O2Q1?Q13Q1@Q1KflO1O2Q1LQ1KflO1Q1RO2O2Q1?Q13Q1@Q4hfmO1O2Q1LQ4hfmO1Q4cO2O2Q1?Q13Q4iQ26fnO1O2Q1LQ26fnO1Q4kO2O2Q11Q1?Q4]Q1Lf0Q1EQ1FQ14fpO1O2O2O2Q1?Q13Q1@Q4^Q11Q1gfqO1f1O3S;gO2Q1LQ;gQ4VO2O2pB1000pB112CQ4mQ1^Q1aQ1bQ1cfpQ1fQ11Q1gfpO1Q1DfpO1Q1hQ11Q1VQ1CfpO1O1Q1jQ5IfoO2foO4O4O2Q1SQ1DfpO1foO2S;hO2Q1SQ1JfpO1Q1{foQ1|Q1jQ14fpO1Q1JfpO1O2O1O2O2O2Q;hO2S;if@Q1?Q13Q1@Q23Q;iO1S;jO2Q13Q;jQ4XO2O2efdQ1?Q13Q1@Q1TQ1CQ;iO1S;kO1S;lO2Q1LQ;lQ1YO2O2effQ13Q1@Q1BQ;kO1S;mO2efeQ13Q1SQ;mQ;lO2Q1UQ11Q1VQ;kO1O2O2ef<Q11Q1?Q4]Q1Lf0Q1UQ11Q1VQ1CQ1^Q1aQ1bQ1cfqQ1fQ11Q1gfqO1Q1DfqO1Q1hQ11Q1VQ1CfqO1O1Q1jQ1BQ1CfqO1O1fpO2fpO4O4O2Q1SQ1DfqO1fpO2S;nO2Q1SQ1JfqO1Q1{fpQ1|Q1jQ14fqO1Q1JfqO1O2O1O2O2O2Q;nO2S;oO1S;pO1O2O2O2Q1?Q13Q1@Q4^Q11Q1VQ1CQ1^Q1aQ1bQ1cfrQ1fQ11Q1gfrO1Q1DfrO1Q1hQ11Q1VQ1CfrO1O1Q1jQ1BQ1CfrO1O1fqO2fqO4S;qO4O2Q1SQ1DfrO1fqO2S;rO2Q1SQ1JfrO1Q1{fqQ1|Q1jQ14frO1Q1JfrO1O2O1O2O2O2Q;rO2S;sO1O1f1O3S;tO2Q1LQ;tQ4VO2O2pB1000pB112Bef;Q1?Q13Q1@Q4`Q;kO1S;uO2Q1LQ;uQ4cO2O2ef:Q1?Q13Q1@Q2;Q;kO1S;vO2Q1LQ;vQ4cO2O2ef9Q1?Q13Q1@Q4eQ;iO1S;wO2Q13Q;wQ1FO2O2ef8Q13Q15Q17O1Q;wO2Q1?Q13Q1@Q4fQ;pO1S;xO2Q1LQ;xQ4cO2O2pB1000eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54p-0Q11Q11Q11Q11Q9cQ2=Q3XO1Q8iQ3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3sQ5RQ8kO4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ5xQ3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q8jQ3yQ5=Q11Q5>Q3uO3S;yO4Q3vO7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ5yQ5BO7Q3wQ3nO1Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q9lQ3tQ;yO4Q3vO7O8O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012?p-0Q11Q11Q11Q11Q1Lf1Q7@O2Q5{Q1HQ11f5Q5HO3Q1?Q49f7O2Q13Q9qQ8bO2pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112?f0Q13fxQ1BQ1CfyO1O1O2S;zQ1IfyO1Q14fyO1fxQ1DfyO1fafifrfuO9pB2128pB212<pB212DpB212EpB212FpB212GpB212\pB212]pB212^Q13Q1DQ;iO1S;{Q1EQ1FQ14Q;iO1S;|O2S;}O2eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54p-0Q11Q11Q11Q9iQ2=Q3XO1Q3eQ11Q3eQ11Q3eQ11Q4AQ11O1f3Q3hO4f2Q4AQ11O1O4f1Q4AQ11O1O4Q3jQ11O1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ5xQ3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q3{Q3tQ3rQ11Q16Q7:O1O2S;~O4Q3vO7Q3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q;~Q3tQ40O4Q3vO7O7Q3wQ3nO1Q3kQ3lQ11O1Q3mQ3nQ3nQ3oQ3}Q3lQ11O1Q3mQ3nQ3nQ3oQ5yQ8zO7Q3wQ3nO1Q3}Q3lQ11O1Q3mQ3nQ3nQ3oQ9nQ3pQ3lQ11O1Q3mQ3nQ3nQ3oQ3qQ11Q9lQ3tQ9lO4Q3vO7O7O8O8O8Q44Q45pB2122pB2123pB2124pB0125pB0126pB0127pB012?p-0Q11Q11Q11Q65Q1?Q5DQ13f3f1O2O2Q1?Q5Df5O2Q1?Q13Q1@Q1Sf3f4O2S<0O2Q13Q<0Q<0O2O2pB1000pB1000pB1000pB1125pB1126pB1127pB112?f0Q;zQ1GfyO1fxQ1DfyO1fifsfuO7pB2128pB212<pB212DpB212EpB212FpB212GpB212\pB212]pB212^Q1?Q13Q1@Q1GQ;iO1S<1O2Q13Q<1Q;{O2O2efiQ1HQ11Q1IQ;iO1Q;}O3eQ3KQ3MQ3QQ3RQ4|Q4}Q4~Q50Q3SQ3TQ3UQ3VQ51Q52Q53Q54Q9oQ9rf0Q;zQ13Q1JfyO1Q14fyO1O2fxQ14fyO1Q1{fxQ1|Q1jQ14fyO1Q1JfyO1O2O1O2Q1JfyO1f[fifqfuO:pB2128pB212<pB212DpB212EpB212FpB212GpB212\pB212]pB212^Q1?Q13Q1@Q1JQ;iO1S<2O2Q13Q<2Q;|O2O2efgQ1?Q13Q1@Q1KQ;iO1S<3O2Q1LQ<3Q1RO2O2ef2Q1?Q13Q1@Q4hQ;iO1S<4O2Q1LQ<4Q4cO2O2ef1Q1?Q13Q4iQ26Q;iO1S<5O2Q1LQ<5Q4kO2O2eQ11Q1?Q4]Q1Lf0Q1EQ1FQ14fqO1O2O2O2Q5ZQ1gfrO1Q1DfrO1Q;qQ7{f2fYf1f0O8pB012HpB012CQ11Q1?Q4]Q1Lf0Q1EQ1FQ14Q;oO1O2O2O2Q1?Q13Q1@Q4^Q11Q1gQ;sO1f1O3S<6O2Q1LQ<6Q4VO2O2pB1000pB112CeOBpB012IpB012JpB012KpB012LpB012MpB012NpB012OpB012PpB012QpB012RpB012SpB012TpB012UpB012VpB012WpB012XpB012Yf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OAn1010000101A112Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12IpB012bpB012cf1f0O2n2001000010121000000pB212hpB212iQ2DQ;VQ;XQ2DQ;BQ;UQ2\Q11Q21fHO1O2Q2DQ;CQ;TQ2\Q11Q22fHO1O2Q2DQ;DQ;SQ2\Q11Q23fHO1O2Q2DQ;EQ;RQ2\Q11Q24fHO1O2Q2DQ;FQ;QQ2\Q11Q25fHO1O2Q2DQ;GQ;PQ2\Q11Q26fHO1O2Q2DQ;HQ;OQ2\Q11Q14fHO1O2S<7Q2DQ;IQ;NQ2\Q11Q5rO2Q2DQ;JQ;MQ2\Q11Q5sO2Q2DQ;KQ;LQ2\Q2=Q11O1Q5tO2Q2\Q2@Q5uO2O4O4O4O4O4O4O4O4O4O4Q2DQ;WQ;HQ2\Q2BQ1CfHO1O2Q<7O4O4O4Q1?Q12Q1^Q1aQ1bQ;@Q1SQ1DQ;@O1fGO2O2S<8Q1SQ1JQ<8O1S<9Q1{fGQ1|Q1jQ14Q<8O1Q<9O2O1O2O2O2S<:Q1DQ<:O1O2S<;O1Q1?Q1?Q1HQ11Q21Q<;O1Q21fHO1O3Q1?Q1HQ11Q22Q<;O1Q22fHO1O3Q1?Q1HQ11Q23Q<;O1Q23fHO1O3Q1?Q1HQ11Q24Q<;O1Q24fHO1O3Q1?Q1HQ11Q25Q<;O1Q25fHO1O3Q1?Q1HQ11Q26Q<;O1Q26fHO1O3Q1?Q1HQ11Q14Q<;O1Q14fHO1O3S<<Q1?Q1HQ11Q28Q1CQ<;O1S<=O1Q5rO3Q1?Q1HQ11Q2;Q<=O1Q5sO3Q1?Q1HQ2=Q11O1Q2>Q<=O1Q5tO3Q1HQ2@Q1VQ<=O1Q5uO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ<=Q1CfHO1O3Q<<O2O2O2epB012kf0O1n200212A00001021100011000pB212gpB212AQ1?Q12Q1^Q2wQ1DQ2wO1O2S<>O1Q1?Q1?Q1HQ11Q21Q<>O1Q21fDO1O3Q1?Q1HQ11Q22Q<>O1Q22fDO1O3Q1?Q1HQ11Q23Q<>O1Q23fDO1O3Q1?Q1HQ11Q24Q<>O1Q24fDO1O3Q1?Q1HQ11Q25Q<>O1Q25fDO1O3Q1?Q1HQ11Q26Q<>O1Q26fDO1O3Q1?Q1HQ11Q14Q<>O1Q14fDO1O3S<?Q1?Q1HQ11Q28Q1CQ<>O1S<@O1Q2|O3Q1?Q1HQ11Q2;Q<@O1Q2}O3Q1?Q1HQ2=Q11O1Q2>Q<@O1Q2~O3Q1HQ2@Q1VQ<@O1Q30O3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ<@Q1CfDO1O3Q<?O2O2O2epB012[f0O1n200212A00001021100011000pB212gpB212AQ1?Q12Q1\Q10Q1]g01l1O1Q1~f@n0100000020100S<AO1Q1?Q1?Q1HQ11Q21Q<AO1Q21f@O1O3Q1?Q1HQ11Q22Q<AO1Q22f@O1O3Q1?Q1HQ11Q23Q<AO1Q23f@O1O3Q1?Q1HQ11Q24Q<AO1Q24f@O1O3Q1?Q1HQ11Q25Q<AO1Q25f@O1O3Q1?Q1HQ11Q26Q<AO1Q26f@O1O3Q1?Q1HQ11Q14Q<AO1Q14f@O1O3S<BQ1?Q1HQ11Q28Q1CQ<AO1S<CO1Q2:O3Q1?Q1HQ11Q2;Q<CO1Q2<O3Q1?Q1HQ2=Q11O1Q2>Q<CO1Q2?O3Q1HQ2@Q1VQ<CO1Q2AO3O2O2O2O2O2O2O2O2O2O2Q1?Q1HQ2BQ<CQ1Cf@O1O3Q<BO2O2O2ei2l3HnzpB012lf0O1i2m1ri2n1ei2o1nn10212A12m01021112n1112opB212ApB212mQ1?Q12g01lQf<f;O2S<DO1Q1?g01mof<Q<DO2Q1?Q1HQ2BQ1CQ<DO1Q1Cf<O1O3Q1HQ11Q14Q<DO1Q14f<O1O3O2O2O2ei2p3VaipB212pi2q6VinlenpB212qi2r3VnipB212ri2s4VmatpB212si2t4VinspB212ti2u4VwszpB212ui2v3VbspB212vi2w4VstrpB212wi2x2HupB012xi2y3HwspB012yi2z2HVpB012zi2{4usedpB012{i2|1spB012|o").
Qed.


Lemma slide3_so_inv : forall s have, so_inv s -> ds_w_size s <= 32768 -> have = 2 * ds_w_size s - ds_strstart s ->
  let s3 := fst (st_slide3 s have) in
  let have' := snd (st_slide3 s have) in
  so_inv s3 /\ bits_same s s3 /\ ds_strm s3 = ds_strm s /\ ds_w_size s3 = ds_w_size s
  /\ have' = 2 * ds_w_size s3 - ds_strstart s3 /\ 0 <= have'.
Proof.
  intros s have HV Hws Eh s3 have'. subst s3 have'.
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_ins _ HV) as Vins. pose proof (vi_mat _ HV) as Vmat.
  destruct ((have <? cs_avail_in (ds_strm s)) && (ds_w_size s <=? ds_block_start s)) eqn:Ec.
  - rewrite (st_slide3_true s have Ec). cbv zeta. cbn [fst snd].
    apply Bool.andb_true_iff in Ec. destruct Ec as [_ Ec]. apply Z.leb_le in Ec.
    pose proof (slice_window_bytes s (ds_w_size s) (ds_strstart s - ds_w_size s) HV ltac:(lia) ltac:(lia)) as Hb1.
    unfold sl_fix, bits_same. dsred.
    rewrite wrap32_mod, Z.mod_small by lia.
    destruct (Z.ltb_spec (ds_matches s) 2); dsred; destruct (Z.ltb_spec (ds_strstart s - ds_w_size s) (ds_insert s)); dsred;
      (split; [| repeat split; try reflexivity; lia]);
      (destruct HV; constructor; dsred; try assumption; try lia;
       intros j Hj; apply (arr_upd_bytes _ _ _ (2 * ds_w_size s)); [exact vi_wb | exact Hb1 | exact Hj]).
  - rewrite (st_slide3_false s have Ec). cbn [fst snd]. split; [exact HV|]. unfold bits_same. repeat split; try reflexivity; lia.
Qed.


Lemma rbw_mid_adler : forall s off n, so_inv s -> 0 < n <= cs_avail_in (ds_strm s) -> 1 <= ds_wrap s ->
  0 <= cs_adler (ds_strm (rbw_mid s off n)) < 2 ^ 64.
Proof.
  intros s off n HV Hn Hw. pose proof (adler_range_upd s n HV Hn Hw) as H.
  unfold rbw_mid. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; exact H.
Qed.

Lemma fillw_so_inv : forall s n, so_inv s -> ds_w_size s <= 32768 -> 0 <= n <= cs_avail_in (ds_strm s) ->
  ds_strstart s + n <= 2 * ds_w_size s ->
  let s4 := st_fillw s n in
  so_inv s4 /\ bits_same s s4 /\ ds_w_size s4 = ds_w_size s.
Proof.
  intros s n HV Hws Hn Hroom s4. subst s4.
  destruct (Z.eq_dec n 0) as [Hz|Hnz].
  { subst n. rewrite st_fillw_0. split; [exact HV|]. unfold bits_same. repeat split; reflexivity. }
  rewrite (st_fillw_eq s s n eq_refl ltac:(lia)).
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_ins _ HV) as Vins.
  pose proof (vi_ni _ HV) as Vni. pose proof (vi_inlen _ HV) as Vinlen. pose proof (vi_wrap _ HV) as Vwr.
  pose proof (slice_input_bytes s (cs_next_in (ds_strm s)) n HV ltac:(lia) ltac:(lia)) as Hb.
  pose proof (ins_add_eq (ds_insert s) n (ds_w_size s) ltac:(lia) ltac:(lia) ltac:(lia)) as [_ Hia].
  pose proof (rbw_mid_adler s (ds_strstart s) n HV ltac:(lia)) as Had.
  revert Had. unfold st_rbw, rbw_mid, bits_same.
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; intros Had;
    (split; [| repeat split; reflexivity]);
    (destruct HV; constructor; dsred; try assumption; try lia; try apply wrap64_range;
     intros j Hj; apply (arr_upd_bytes _ _ _ (2 * ds_w_size s)); [exact vi_wb | exact Hb | exact Hj]).
Qed.


Lemma tsb_facts : forall s buf len last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  let s1 := tr_stored_block s buf len last in
  ds_pending s1 = ds_pending s + sb_hdr s + len /\ ds_bi_valid s1 = 0 /\ ds_bi_buf s1 = 0
  /\ ds_pending_out s1 = ds_pending_out s /\ ds_strm s1 = ds_strm s /\ ds_lit_bufsize s1 = ds_lit_bufsize s
  /\ ds_block_start s1 = ds_block_start s.
Proof.
  intros s buf len last Hbv Hbb s1. subst s1. rewrite (tr_stored_block_eq s buf len last Hbv Hbb).
  pose proof (sb_hdr_eq' s Hbv) as E.
  unfold tsb_tail, upd4. dsred. repeat split; try reflexivity. lia.
Qed.


Lemma final_ok_intro : forall s flush, so_inv s -> ds_lit_bufsize s < 2 ^ 16 ->
  ds_pending s = 0 -> ds_pending_out s = 0 -> 0 <= ds_bi_buf s < 2 ^ 16 -> ds_pending_buf_size s = ds_lit_bufsize s * 4 ->
  0 <= cs_avail_out (ds_strm s) ->
  so_final_ok s flush.
Proof.
  intros s flush HV Hlbs Hp Hpo Hbb Hpbs Hao. unfold so_final_ok, so_fp_ok. cbv zeta. intros Hc.
  pose proof (vi_bv _ HV) as Vbv. pose proof (vi_pbs _ HV) as Vpbs. pose proof (vi_to _ HV) as Vto.
  pose proof (sb_hdr_eq s Vbv) as [Eh Hhr].
  destruct (t_have_eq s Vbv ltac:(lia)) as (Eth & Hth & _). rewrite <- Eh in Eth.
  assert (Hfl : 0 <= fin_len s <= t_have s).
  { unfold fin_len, MIN. pose proof (wrap32_range (ds_strstart s - ds_block_start s)). destruct (Z.ltb_spec (t_have s) (wrap32 (ds_strstart s - ds_block_start s))); lia. }
  assert (Hfl2 : sb_hdr s + fin_len s <= ds_pending_buf_size s).
  { rewrite Eth in Hfl. destruct (Z.ltb_spec (ds_pending_buf_size s - sb_hdr s) 65536); lia. }
  pose proof (tsb_facts s (Some (ds_block_start s)) (fin_len s) (fin_last s flush) Vbv Hbb) as F. cbv zeta in F.
  destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
  revert F1 F2 F3 F4 F5 F6 F7. generalize (tr_stored_block s (Some (ds_block_start s)) (fin_len s) (fin_last s flush)). intros s5 F1 F2 F3 F4 F5 F6 F7.
  rewrite (tr_flush_bits_0 (set_block_start s5 (ds_block_start s5 + fin_len s))) by (dsred; exact F2).
  pose proof (fp_len_eq (set_block_start s5 (ds_block_start s5 + fin_len s)) ltac:(dsred; rewrite F1, Hp; lia) ltac:(dsred; rewrite F5; exact Hao)) as (_ & Hfle & _).
  revert Hfle. unfold BINV. dsred. intros Hfle. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?Hp, ?Hpo in Hfle. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?Hp, ?Hpo. rewrite Hpbs in Hfl2.
  repeat split; lia.
Qed.





Theorem stored_safe_intro : forall s flush, st_entry s -> DWF s -> stored_safe s flush.
Proof.
  intros s flush HE HWF. pose proof HE as [HV Hp Hpo Hbb Hpbs Hao].
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (vi_ni _ HV) as Vni. pose proof (vi_ai _ HV) as Vai.
  unfold stored_safe. cbv zeta. split; [exact HWF|].
  destruct (loop_TI (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))) HE ltac:(lia) ltac:(lia))
    as [HLO R]. cbv zeta in R.
  split; [exact HLO|].
  revert R. generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))) as last.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))) as sL.
  intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL).
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL].
  pose proof SL as (W1 & W2 & W3 & W4 & _). dsred in W4.
  unfold so_tail_ok. cbv zeta.
  split; [lia|]. split; [exact HVL|]. split; [lia|].
  
  destruct (wupd_so_inv sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite W4; lia) ltac:(lia)) as (HV1 & B1 & ST1 & WS1).
  destruct (hw_st_so_inv (st_wupd sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))) HV1 ltac:(rewrite WS1, W4; lia))
    as (HV2 & B2 & ST2 & STR2 & BS2 & WSZ2 & WS2).
  revert HV1 B1 ST1 WS1 HV2 B2 ST2 STR2 BS2 WSZ2 WS2.
  generalize (st_wupd sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))). intros s1 HV1 B1 ST1 WS1.
  generalize (hw_st s1). intros s2 HV2 B2 ST2 STR2 BS2 WSZ2 WS2.
  split; [exact HV2|]. intros Hl0.
  pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2.
  assert (Hws2 : ds_w_size s2 <= 32768) by (rewrite WS2, WS1, W4; lia).
  assert (Ehave : wrap32 (ds_window_size s2 - ds_strstart s2) = 2 * ds_w_size s2 - ds_strstart s2).
  { rewrite Vwsz2, wrap32_mod. apply Z.mod_small. lia. }
  rewrite Ehave.
  
  destruct (slide3_so_inv s2 (2 * ds_w_size s2 - ds_strstart s2) HV2 Hws2 eq_refl) as (HV3 & B3 & ST3 & WS3 & Eh3 & Hh3).
  revert HV3 B3 ST3 WS3 Eh3 Hh3.
  generalize (snd (st_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2))) as have'. generalize (fst (st_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2))) as s3.
  intros s3 have' HV3 B3 ST3 WS3 Eh3 Hh3.
  split; [exact HV3|].
  pose proof (vi_ai _ HV3) as Vai3.
  assert (Hfm : 0 <= fmin have' (cs_avail_in (ds_strm s3)) <= have' /\ fmin have' (cs_avail_in (ds_strm s3)) <= cs_avail_in (ds_strm s3)).
  { unfold fmin. destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) have'); lia. }
  
  destruct (fillw_so_inv s3 (fmin have' (cs_avail_in (ds_strm s3))) HV3 ltac:(rewrite WS3; exact Hws2) ltac:(lia) ltac:(lia)) as (HV4 & B4 & WS4).
  destruct (hw_st_so_inv (st_fillw s3 (fmin have' (cs_avail_in (ds_strm s3)))) HV4 ltac:(rewrite WS4, WS3; exact Hws2))
    as (HV5 & B5 & ST5 & _).
  revert HV4 B4 WS4 HV5 B5 ST5.
  generalize (st_fillw s3 (fmin have' (cs_avail_in (ds_strm s3)))). intros s4 HV4 B4 WS4.
  generalize (hw_st s4). intros s5 HV5 B5 ST5.
  split; [exact HV5|].
  
  destruct B1 as (P1 & PO1 & BV1 & BB1 & LB1 & PBS1 & _ & AO1 & _).
  destruct B2 as (P2 & PO2 & BV2 & BB2 & LB2 & PBS2 & _ & AO2 & _).
  destruct B3 as (P3 & PO3 & BV3 & BB3 & LB3 & PBS3 & _ & AO3 & _).
  destruct B4 as (P4 & PO4 & BV4 & BB4 & LB4 & PBS4 & _ & AO4 & _).
  destruct B5 as (P5 & PO5 & BV5 & BB5 & LB5 & PBS5 & _ & AO5 & _).
  pose proof SL as (_ & LBL & PBSL & _).  dsred in LBL. dsred in PBSL.
  apply final_ok_intro; [exact HV5 | | | | | | ].
  - rewrite LB5, LB4, LB3, LB2, LB1, LBL. lia.
  - rewrite P5, P4, P3, P2, P1. exact HpL.
  - rewrite PO5, PO4, PO3, PO2, PO1. exact HpoL.
  - rewrite BB5, BB4, BB3, BB2, BB1. exact HbbL.
  - rewrite PBS5, PBS4, PBS3, PBS2, PBS1, LB5, LB4, LB3, LB2, LB1. exact HpbsL.
  - rewrite AO5, AO4, AO3, AO2, AO1. lia.
Qed.
