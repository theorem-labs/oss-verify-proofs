(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 461 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_FillWinModel () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z7div_posK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundK46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z3ltbK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07C56Stdlib6ZArith6BinInt1Z3lorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel?lor_shift16_addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz<adler32_len1I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5fw_wf00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel6wf_wsrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5wf_slC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel7wf_lookC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel6wf_insC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5wf_wlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5wf_plC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5wf_hlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5wf_hsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5wf_wsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel6wf_hsrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32K46Stdlib9micromega=RingMicromega3Op201C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface9wrap32_idC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz?slide_hash_loopC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel8fw_constC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_hash_shiftC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_ins_hC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5fw_wf01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<arr_len_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModelCslide_hash_loop_lenK46Stdlib9micromega5Tauto8GFormula03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<wrap32_rangeC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_inbC56Stdlib6ZArith6BinInt1Z8leb_specC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula06K47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<arr_get_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModelDslide_hash_loop_wf16C46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel8fw_slide".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.





Ltac dsred :=
  cbn [set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead
       set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size
       set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start
       set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead
       set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match
       set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc
       set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len
       set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len
       set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk
       set_prev_blk set_head_blk set_pending_buf_blk set_strm
       ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead
       ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size
       ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start
       ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
       ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
       ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc
       ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len
       ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len
       ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk
       ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
       cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
       cset_msg cset_data_type cset_adler
       cs_input cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_msg
       cs_data_type cs_adler
       fst snd].

Tactic Notation "dsred" "in" hyp(H) :=
  cbn [set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead
       set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size
       set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start
       set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead
       set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match
       set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc
       set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len
       set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len
       set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk
       set_prev_blk set_head_blk set_pending_buf_blk set_strm
       ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead
       ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size
       ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start
       ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
       ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
       ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc
       ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len
       ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len
       ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk
       ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
       cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
       cset_msg cset_data_type cset_adler
       cs_input cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_msg
       cs_data_type cs_adler
       fst snd] in H.





Lemma land_mask_range : forall y m, 0 <= m -> 0 <= Z.land y m <= m.
Proof.
  intros y m Hm. split; [apply Z.land_nonneg; right; exact Hm|].
  destruct (Z.eq_dec m 0) as [->|Hm0]; [rewrite Z.land_0_r; lia|].
  
  pose proof (Z.add_nocarry_lxor (Z.land y m) (Z.ldiff m y)) as E.
  assert (D : Z.land (Z.land y m) (Z.ldiff m y) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.land_spec, Z.ldiff_spec, Z.bits_0.
    destruct (Z.testbit y n), (Z.testbit m n); reflexivity. }
  specialize (E D).
  assert (X : Z.lxor (Z.land y m) (Z.ldiff m y) = m).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.lxor_spec, Z.land_spec, Z.ldiff_spec.
    destruct (Z.testbit y n), (Z.testbit m n); reflexivity. }
  rewrite X in E. pose proof (Z.ldiff_nonneg m y) as Hl. lia.
Qed.

Lemma update_hash_range : forall s h c, 0 <= ds_hash_mask s -> 0 <= update_hash s h c <= ds_hash_mask s.
Proof. intros s h c Hm. unfold update_hash. apply land_mask_range. exact Hm. Qed.






Record fw_wf (ws hs : Z) (s : deflate_state) : Prop := FWWF {
  wf_ws    : ds_w_size s = ws;
  wf_wsr   : 512 <= ws <= 32768;
  wf_wl    : arr_len (ds_window s) = 2 * ws;
  wf_wsz   : ds_window_size s = 2 * ws;
  wf_pl    : arr_len (ds_prev s) = ws;
  wf_wmask : ds_w_mask s = ws - 1;
  wf_hs    : ds_hash_size s = hs;
  wf_hsr   : 1 <= hs <= 65536;
  wf_hl    : arr_len (ds_head s) = hs;
  wf_hmask : ds_hash_mask s = hs - 1;
  wf_hshift : 0 <= ds_hash_shift s < 32;
  wf_ins   : 0 <= ds_insert s <= ds_strstart s;
  wf_look  : 0 <= ds_lookahead s;
  wf_sl    : ds_strstart s + ds_lookahead s <= 2 * ws;
  wf_ms    : 0 <= ds_match_start s < 2 ^ 32;
  wf_ih    : 0 <= ds_ins_h s < 2 ^ 32;
  wf_hw    : 0 <= ds_high_water s < 2 ^ 64;
  wf_ni    : 0 <= cs_next_in (ds_strm s);
  wf_ai    : 0 <= cs_avail_in (ds_strm s) < 2 ^ 32;
  wf_inlen : cs_next_in (ds_strm s) + cs_avail_in (ds_strm s) <= arr_len (cs_input (ds_strm s));
  wf_ti    : 0 <= cs_total_in (ds_strm s) < 2 ^ 64;
  wf_wrap  : 0 <= ds_wrap s <= 2;
  wf_ad1   : ds_wrap s = 1 -> 0 <= cs_adler (ds_strm s) < 2 ^ 64;   
  wf_ad2   : ds_wrap s = 2 -> 0 <= cs_adler (ds_strm s) < 2 ^ 64;
  wf_wb    : forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256;
  wf_pb    : forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s) i < 65536;
  wf_hb    : forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s) i < 65536;
  wf_ib    : forall i, 0 <= i < arr_len (cs_input (ds_strm s)) -> 0 <= arr_get (cs_input (ds_strm s)) i < 256
}.






Definition shm (ws m : Z) : Z := wrap16 (if ws <=? m then m - ws else NIL).

Lemma shm_range : forall ws m, 0 <= shm ws m < 65536.
Proof. intros ws m. unfold shm. apply wrap16_range. Qed.

Lemma shm_small : forall ws m, 0 <= ws -> 0 <= m < 65536 ->
  shm ws m = (if ws <=? m then m - ws else 0).
Proof.
  intros ws m Hws Hm. unfold shm, NIL. rewrite wrap16_id; [reflexivity|].
  destruct (Z.leb_spec ws m); lia.
Qed.

Lemma slide_hash_loop_step : forall k a ws, 1 <= k ->
  slide_hash_loop (Z.to_nat k) a k ws =
  (let a' := arr_set a (k - 1) (shm ws (arr_get a (k - 1))) in
   if k - 1 =? 0 then a' else slide_hash_loop (Z.to_nat (k - 1)) a' (k - 1) ws).
Proof.
  intros k a ws Hk. replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia.
  cbn [slide_hash_loop]. unfold shm. destruct (k - 1 =? 0); reflexivity.
Qed.

Lemma slide_hash_loop_len : forall f a n ws, arr_len (slide_hash_loop f a n ws) = arr_len a.
Proof.
  induction f as [|f IH]; intros a n ws; [reflexivity|]. cbn [slide_hash_loop].
  destruct (negb (n - 1 =? 0)); rewrite ?IH, arr_len_set; reflexivity.
Qed.

Lemma slide_hash_loop_get : forall n a ws i (k : Z), k = Z.of_nat n -> k <= arr_len a ->
  arr_get (slide_hash_loop n a k ws) i
  = if (0 <=? i) && (i <? k) then shm ws (arr_get a i) else arr_get a i.
Proof.
  induction n as [|n IH]; intros a ws i k Hk Hlen.
  - cbn [slide_hash_loop]. subst k. change (Z.of_nat 0) with 0.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i 0); cbn [andb]; try reflexivity; lia.
  - cbn [slide_hash_loop]. fold (shm ws (arr_get a (k - 1))).
    destruct (Z.eqb_spec (k - 1) 0) as [E|NE]; cbn [negb].
    + rewrite arr_get_set. unfold arr_inb.
      destruct (Z.eqb_spec (k - 1) i), (Z.leb_spec 0 i), (Z.ltb_spec i k), (Z.leb_spec 0 (k - 1)),
        (Z.ltb_spec (k - 1) (arr_len a)); cbn [andb]; subst; try reflexivity; try lia;
      replace i with 0 by lia; reflexivity.
    + rewrite (IH _ ws i (k - 1)) by (rewrite ?arr_len_set; lia).
      rewrite arr_get_set. unfold arr_inb.
      destruct (Z.leb_spec 0 i), (Z.ltb_spec i (k - 1)), (Z.ltb_spec i k), (Z.eqb_spec (k - 1) i),
        (Z.leb_spec 0 (k - 1)), (Z.ltb_spec (k - 1) (arr_len a)); cbn [andb]; subst; try reflexivity; try lia.
Qed.





Lemma fill_window_insert_step : forall ins s str, 1 <= ins ->
  fill_window_insert (Z.to_nat ins) s str =
    if negb (ds_insert s =? 0) then
      let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
      let s1 := set_ins_h s h in
      let s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) h)) in
      let s3 := set_head s2 (arr_set (ds_head s2) h (wrap16 str)) in
      let str' := str + 1 in
      let s4 := set_insert s3 (ds_insert s3 - 1) in
      if ds_lookahead s4 + ds_insert s4 <? MIN_MATCH then s4
      else fill_window_insert (Z.to_nat (ins - 1)) s4 str'
    else s.
Proof.
  intros ins s str Hins. replace (Z.to_nat ins) with (S (Z.to_nat (ins - 1))) by lia. reflexivity.
Qed.

Lemma fill_window_insert_0 : forall n s str, ds_insert s = 0 -> fill_window_insert n s str = s.
Proof.
  intros [|n] s str H; [reflexivity|]. cbn [fill_window_insert]. rewrite H. reflexivity.
Qed.





Lemma fill_window_loop_step : forall f s ws,
  fill_window_loop (S f) s ws =
  (let '(s', brk) := fill_window_body s ws in
   if brk then s'
   else if (ds_lookahead s' <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s') =? 0)
        then fill_window_loop f s' ws else s').
Proof. reflexivity. Qed.





Lemma crc32_upd_range : forall c buf,
  (forall b, In b buf -> 0 <= b < 256) -> 0 <= crc32_upd c buf < 2 ^ 32.
Proof.
  intros c buf Hb. unfold crc32_upd, crc32_model.
  change (2 ^ 32) with 4294967296. apply lxor_bound32; [|unfold MASK32; lia].
  apply crc_fold_range; [|exact Hb].
  apply lxor_bound32; [|unfold MASK32; lia]. pose proof (wrap32_range c). change (2 ^ 32) with 4294967296 in H. exact H.
Qed.


Lemma lor_shift16_add : forall b x, 0 <= x < 2 ^ 16 -> 0 <= b -> Z.lor (b * 2 ^ 16) x = b * 2 ^ 16 + x.
Proof.
  intros b x Hx Hb.
  assert (Hl : Z.land (b * 2 ^ 16) x = 0).
  { apply Z.bits_inj'; intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.ltb_spec n 16) as [L|L].
    - rewrite <- Z.shiftl_mul_pow2, Z.shiftl_spec_low by lia. reflexivity.
    - assert (Tx : Z.testbit x n = false).
      { apply Z.testbit_false; [lia|]. rewrite Z.div_small; [reflexivity|]. split; [lia|].
        eapply Z.lt_le_trans; [apply (proj2 Hx)|]. apply Z.pow_le_mono_r; lia. }
      rewrite Tx. apply Bool.andb_false_r. }
  rewrite <- Z.lxor_lor by exact Hl.
  symmetry. apply Z.add_nocarry_lxor. exact Hl.
Qed.

Lemma adler32_len1_range : forall a c, 0 <= c < 256 -> 0 <= adler32_len1 a c < 2 ^ 34.
Proof.
  ltac2:(KReplay.run1 (kr_t_FillWinModel ()) [] "p%1p%2p%3p%4p%5p'2g0000S10Q10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002]S17Q17Q17Q17Q17Q17Q17Q17g003BS18O1O1S19O1S1:O1S1;O1S1<O1O1O1S1=O1S1>O2O2g003gS1?f2g004NS1@Q16Q17Q18O1O1S1AQ16Q1;O1S1BO2S1Cg004kS1DQ1AQ1BO2S1EQ15Q13Q1AO2S1FQ12Q13Q1BO2Q15Q13Q1CO2S1GpB1000pB1000S1HQ12Q13Q1AO2S1Ig005SS1Jg005oS1KQ1AQ1Bf1O3pB0000i202HapB0120S1LQ1IQ1JQ12Q13Q1CO2S1MpB1000pB1120S1NQ11Q12Q13f3O2S1OQ15f3Q1>O2S1PQ1Gf2Q12Q13f5O2S1QQ15f6Q1>O2g006SS1Rg0073S1SO1g007_S1TQ1SO1g008?S1UQ10O1g008]S1VQ10O1g009;S1Wg009_S1XQ10O1g00:JS1Yg00:iS1ZQ1Zg00;IS1[g00;iS1\Q10g00<TS1]Q10Q13O2S1^g00=7S1_g00=^S1`Q10Q1]Q10Q1AO2S1ag00>AS1bQ1;O1O3S1cO4g00>_S1dO7g00??Q1XQ10O1Q1[O2S1eg00?af0f2g00@Sg00@mS1fg00AMS1gO2g00AmS1hQ1fg00BGf0f2O2Q1gO3dg00C3Q10Q13f1O3O4S1ii214__ffpB2121i228__varmappB2122i235__witpB2123Q1Gf0i247__arithpB2124S1ji252H0pB0125i261HpB0126f1f0O2n2001000000121000000i276__sat0pB2127i286__sat1pB2128O3Q11Q12Q13g00CRS1kf2Q1CO2S1lO2Q15Q1lQ1CO2O2Q1?f3Q1@Q1AQ16Q1<O1S1mO2S1nQ1DQ1AQ1mO2S1oQ1FQ12Q13Q1mO2Q15Q13Q1nO2S1ppB1000pB1000S1qQ1IQ1JQ1KQ1AQ1mf1O3pB0000pB0120S1rQ1IQ1JQ12Q13Q1nO2S1spB1000pB1120S1tg00D2S1uf5Q1CO2Q1QQ1MQ12Q13Q1kf7Q1CO2O2pB1000pB1000Q1EQ1HQ1LQ1Ng00DcS1vf8Q1CO2g00EDS1wQ1hQ10Q1CQ13O3S1xO1S1yQ1hQ10f9g00E]S1zg00F:S1{Q1Cg00FWS1|f9Q1CO2O2Q1kf9Q1CO2O2O3pB1000Q1?f9Q1CO2Q1GQ11Q12Q13Q1kf:Q1CO2S1}O2Q15Q1}Q1CO2O2pB1000g00G4S1~f:Q1CO2Q15Q1CQ13O2S20Q11Q15Q1CQ1kf;Q1CO2S21O2Q12Q21Q13O2O2pB1000g00G[S22f;Q1CO2Q1xQ1hQ10Q1|f<Q1CO2Q13O3pB1000g00HAS23f<Q1CO2Q1xQ1hQ10Q1kf=Q1CO2f=O3pB1000Q1|f=Q1CO2Q10Q1kf>Q1CO2Q10Q11Q14Q15f0Q1CO2S24Q1pf<Q12Q13f2O2S25Q15f3Q1CO2S26Q11Q12Q13fBO2S27Q15fBQ1>O2Q1pfAQ12Q13fDO2S28Q15fEQ1>O2Q1RQ1SO1Q1TQ1SO1Q1UQ10O1Q1VQ10O1Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q1^Q1_Q1`Q10Q1aQ1bQ1<O1O3S29O4Q1dO7Q1eQ1ipB2121pB2122pB2123Q1pf0pB2124i292H7pB0129i2:2H6pB012:f1f0O2n2001000000121000000i2;2H5pB012;i2<2H4pB012<f1f0O2n2001000000121000000i2=1rpB212=i2>1qpB212>i2?2H3pB212?i2@2H2pB212@i2A2H1pB212ApB2125pB2126i2B7__sat17pB212Bi2C7__sat18pB212Ci2D7__sat19pB212Di2E7__sat20pB212Ei2F7__sat21pB212FO3Q11Q12Q13Q1kf3Q1nO2S2:O2Q15Q2:Q1nO2O2g00HgQ12Q13Q1|Q1kf4Q1nO2S2;Q1CO2S2<O2S2=Q15Q2<Q1CO2S2>g00IBQ2;Q1CQ1oQ1qQ1rQ1tQ1uf6Q1CO2S2?Q12Q13f6O2S2@Q1MQ12Q13Q1kf8Q1CO2O2pB1000pB1000S2AQ1EQ1HQ1LQ1NQ1uf9Q1nO2S2BQ12Q13f9O2S2CQ1sQ12Q13Q1kf;Q1nO2S2DO2pB1000pB1000S2EQ1vf:Q1nO2S2FQ1wQ1hQ10Q1nQ13O3S2GO1S2HQ1hQ10f;Q1zQ1{Q1nQ1|f;Q1nO2O2Q2DO2O3pB1000S2IQ1?f;Q1nO2S2JQ1pQ11Q12Q13Q1kf<Q1nO2S2KO2Q15Q2KQ1nO2O2pB1000S2LQ1~f<Q1nO2S2MQ15Q1nQ13O2S2NQ11Q15Q1nQ1kf=Q1nO2S2OO2Q12Q2OQ13O2O2pB1000S2PQ22f=Q1nO2S2QQ2GQ1hQ10Q1|f>Q1nO2Q13O3pB1000S2RQ23f>Q1nO2S2SQ2GQ1hQ10Q1kf?Q1nO2f?O3pB1000S2TQ1|f?Q1nO2S2UQ10Q1kf@Q1nO2S2VQ10Q1vfAQ1CO2S2WQ1yQ1hQ10fBQ1zQ1{Q1CQ1|fBQ1CO2O2Q1kfBQ1CO2O2O3pB1000S2XQ1?fBQ1CO2S2YQ1GQ11Q12Q13Q1kfCQ1CO2S2ZO2Q15Q2ZQ1CO2O2pB1000S2[Q1~fCQ1CO2S2\Q20Q11Q15Q1CQ1kfDQ1CO2S2]O2Q12Q2]Q13O2O2pB1000S2^Q22fDQ1CO2S2_Q1xQ1hQ10Q1|fEQ1CO2Q13O3pB1000S2`Q23fEQ1CO2S2aQ1xQ1hQ10Q1kfFQ1CO2fFO3pB1000S2bQ1|fFQ1CO2S2cQ10Q1kfGQ1CO2S2dQ10Q11Q12Q13f7O2S2eQ15f7Q1nO2S2fQ12Q13f8O2S2gfDQ2CQ15f:Q1nO2S2hQ11Q12Q13f4O2S2iQ15f4Q1CO2S2jQ12Q13f<O2S2kfIQ2@Q15f7Q1CO2S2lQ11Q12Q13fOO2S2mQ15fOQ1>O2S2nQ12Q13f@O2S2ofNQ12Q13fQO2S2pQ15fRQ1>O2S2qQ10Q1RQ1SO1Q1TQ1SO1g00IcS2rQ10f1O2S2sQ1VQ10O1g00JAS2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q1^g00JeS2ug00KLS2vQ10Q18O2S2wO4Q1dO7S2xg00KoS2yQ1ZO1Q2xO8Q1eQ1ipB2121pB2122pB2123i2G4__x1pB012GS2zQ10Q14Q12Q13f1O2S2{pB1000pB112GS2|f0fDf:O2pB2124i2H3H14pB012Hi2I3H13pB012If1f0O2n2001000000121000000i2J3H12pB012Ji2K3H11pB012Kf1f0O2n2001000000121000000i2L3H10pB012Li2M2H9pB012Mf1f0O2n2001000000121000000i2N2r0pB212Ni2O2q0pB212Oi2P2H8pB212PpB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB2125pB2126i2Q7__sat33pB212Qi2R7__sat34pB212Ri2S7__sat35pB212Si2T7__sat36pB212Ti2U7__sat37pB212Ui2V7__sat38pB212VQ1oQ1qQ1rQ1tQ2?Q2AQ1EQ1HQ1LQ1NQ2BQ2EQ2FQ2IQ2JQ2LQ2MQ2PQ2QQ2RQ2SQ2TQ2UQ10Q2VQ10Q2WQ2XQ2YQ2[Q2\Q2^Q2_Q2`Q2aQ2bQ2cQ10Q2dQ10Q11Q2eQ2fQ1GfDQ2CQ2hQ11Q2iQ2jQ1GfIQ2@Q2lQ11Q2mQ2nQ1GfNQ2pQ2qQ1jpB012HpB012If1f0O2n2001000000121000000pB012JpB012Kf1f0O2n2001000000121000000pB012LpB012Mf1f0O2n2001000000121000000pB212NpB212OpB212PpB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB2125pB2126pB212QpB212RpB212SpB212TpB212UpB212VS2}O4g00LQQ2;Q1CQ1CQ2}Q1oQ1qQ1rQ1tQ2?Q2AQ1EQ1HQ1LQ1NQ2BQ2EQ2FQ2IQ2JQ2LQ2MQ2PQ2QQ2RQ2SQ2TQ2UQ10Q2VQ10Q2WQ2XQ2YQ2[Q2\Q2^Q2_Q2`Q2aQ2bQ2cQ10Q2dQ10Q11Q2eQ2fQ15f8Q1{Q1CQ1CO2S2~O2fDQ2CQ2hQ11Q2iQ2jQ15f<Q2~O2fIQ2@Q2lQ11Q2mQ2nQ15f@Q2~O2fNQ2pQ2qQ10Q1RQ1SO1Q1TQ1SO1Q2sQ1VQ10O1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q2wQ1_Q29O4Q1dO7Q2yQ1ZO1Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q2wQ1_g00M=S30Q10Q1cQ1cO3O4Q1dO7O8Q1eQ1ipB2121pB2122pB2123pB012GQ10Q15f0Q1nO2Q15f1Q2~O2pB1000pB112Gf0fDf9O2pB2124pB012HpB012If1f0O2n2001000000121000000pB012JpB012Kf1f0O2n2001000000121000000pB012LpB012Mf1f0O2n2001000000121000000pB212NpB212OpB212PpB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB2125pB2126pB212QpB212RpB212SpB212TpB212UpB212VO5O4Q11Q2=Q2>O2Q1|Q1kf5Q1nO2Q1CO2Q10Q1kf6Q1CO2Q10Q1fQ10g00M`S31Q16Q17Q17Q17Q17g00N=S32Q32Q32Q32Q32Q32Q32Q32Q32Q32Q32Q18O1O1O1O1O1O1O1O1O1O1O1O1O1O1S33O1O1S34Q1zf0f6O2S35O2g00NbS36Q35Q16Q32Q33O1O1S37O2Q35n0100000020000Q10g00O?S38Q34Q1zf1f7O2S39O2g00OaS3:Q15Q34Q39O2Q12Q39Q34O2Q31Q34Q39O2O3Q31Q34Q1zf2f8O2O2Q1fQ3:Q15Q34Q1zf3f9O2S3;O2Q12Q3;Q34O2Q11Q12Q13Q1fQ10f1Q36Q1zf5f;O2S3<Q37O2Q3<n0100000020000S3=O2Q15Q3=Q1CO2O2f1Q15Q34Q1zf4f:O2S3>O2Q1oQ1qQ1rQ1tQ1EQ1HQ1LQ1NQ1uf@Q1nO2S3?Q2oQ1sQ12Q13Q1kfBQ1nO2S3@O2pB1000pB1000S3AQ1vfAQ1nO2S3BQ2HQ1hQ10fBQ1zQ1{Q1nQ1|fBQ1nO2O2Q3@O2O3pB1000S3CQ1?fBQ1nO2S3DQ1pQ11Q12Q13Q1kfCQ1nO2S3EO2S3FQ15Q3EQ1nO2O2pB1000S3GQ1~fCQ1nO2S3HQ2NQ11Q15Q1nQ1kfDQ1nO2S3IO2Q12Q3IQ13O2O2pB1000S3JQ22fDQ1nO2S3KQ2GQ1hQ10Q1|fEQ1nO2S3LQ13O3pB1000S3MQ23fEQ1nO2S3NQ2GQ1hQ10Q1kfFQ1nO2S3OfFO3pB1000S3PQ1|fFQ1nO2S3QQ10Q1kfGQ1nO2S3RQ10Q11Q27Q15fBQ1CO2S3SQ11Q12Q13Q36Q1zfBfHO2S3TQ37O2S3UO2Q15Q3UQ1CO2O2fCQ28Q15fEQ1CO2S3VQ11Q2iQ15f4Q1nO2S3WQ11Q12Q13Q36Q1zfFfLO2S3XQ37O2S3YO2Q15Q3YQ1CO2O2fHQ2@Q2fQ11Q12Q13fIO2S3ZQ15fIQ1CO2S3[Q11Q12Q13Q36Q1zfJfPO2S3\Q37O2S3]O2Q15Q3]Q1CO2O2fMQ12Q13fKO2S3^Q15fLQ1CO2S3_Q11Q12Q13fSO2S3`Q15fSQ1>O2S3aQ11Q12Q13Q36Q1zfNfTO2S3bQ37O2S3cO2Q15Q3cQ1CO2O2fRQ12Q13fUO2S3dQ15fVQ1>O2S3eQ10Q10g00PES3fQ1Sg00PeS3gg00QQS3hQ10g00R:S3iQ10g00RcS3jQ3jg00SBS3kO1O1S3lO2S3mQ3hQ10Q3iQ10Q3jQ3kO1O2Q3iQ10Q3kO2S3nO3S3oO3g00SaS3pO2Q1RQ1SO1O3S3qQ1TQ1SO1g00TMQ10Q2rQ10f2O2f1Q1UQ10O1O4S3rQ1VQ10O1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q1]Q10Q34O2S3sQ1_g00TkS3tQ10Q2wQ2vQ10Q17Q18O1O2S3uO3S3vO4Q1dO7S3wQ2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q2wQ1_Q1cO4Q1dO7S3xQ2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q3uQ1_Q1]Q10Q1>O2O4Q1dO7Q2yQ1ZO1g00UNS3yQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q1^Q2ug00V2Q10Q3vQ1]Q10Q37O2O3S3zO4Q1dO7S3{Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q3zQ1_Q1cO4Q1dO7O7O8O8O8Q1eQ1ipB2121pB2122pB2123pB012Gi2W4__x2pB012WQ10Q10Q15Q34Q1zf0f1O2S3|O2S3}Q15f1Q1CO2S3~Q1PQ11Q12Q13Q36Q1zf3f4O2S40Q37O2S41O2S42Q15Q41Q1CO2O2pB1000pB1000pB1000pB112GpB112Wf0fXfRfMf5f1O5pB2124pB012JpB012Kf1f0O2n2001000010121000000pB012LpB012Mf1f0O2n2001000010121000000pB012PpB0129f1f0O2n2001000010121000000pB012:pB012;f1f0O2n2001000010121000000pB212=pB212>pB212<pB212?pB212@pB212ApB2125pB212QpB212RpB212SpB212TpB212UpB0126f0O1Q12Q3>Q34O2Q1oQ1qQ1rQ1tQ1EQ1HQ1LQ1NQ3?Q3AQ3BQ3CQ3DQ3GQ3HQ3JQ3KQ3MQ3NQ3PQ3QQ10Q3RQ10Q11Q27Q3SQ11Q12Q13Q3TO2Q15Q3TQ1CO2O2fCQ28Q3VQ11Q2iQ3WQ11Q12Q13Q3XO2Q15Q3XQ1CO2O2fHQ2@Q2fQ11Q3ZQ3[Q11Q12Q13Q3\O2Q15Q3\Q1CO2O2fMQ3^Q3_Q11Q3`Q3aQ11Q12Q13Q3bO2Q15Q3bQ1CO2O2fRQ3dQ3eQ10Q10Q3qQ1TQ1SO1Q3rQ1VQ10O1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q3vQ2uQ3sO4Q1dO7S43Q2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q2xQ2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q1^Q2uQ3uO4Q1dO7S44Q2yQ1ZO1Q3yQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q1^Q2uQ3vO4Q1dO7S45Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q3vQ1_Q1cO4Q1dO7O7O8O8O8Q1eQ1ipB2121pB2122pB2123pB012GpB012WQ10Q10Q12Q3|Q34O2S46Q2{Q1OQ11Q12Q13Q40O2S47Q15Q40Q1CO2O2pB1000pB1000pB1000pB112GpB112Wf0fXfRfMf6f2O5pB2124pB012JpB012Kf1f0O2n2001000000121000000pB012LpB012Mf1f0O2n2001000000121000000pB012PpB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB212=pB212>pB212<pB212?pB212@pB212ApB2125pB212QpB212RpB212SpB212TpB212UpB0126f0O1i2X1bn200212X00001021100011000i2Y2b0pB212YpB212XQ11Q14Q24O2Q1fQ10Q31Q34Q1zf1f3O2S48O2Q36Q48Q37O2Q48n0100000020000Q10Q38Q34Q1zf2f4O2S49O2Q3:Q15Q34Q49O2Q12Q49Q34O2Q31Q34Q49O2O3Q31Q34Q1zf3f5O2O2Q1fQ3:Q15Q34Q1zf4f6O2S4:O2Q12Q4:Q34O2Q11Q12Q13Q1fQ10f1Q36Q1zf6f8O2S4;Q37O2Q4;n0100000020000S4<O2Q15Q4<Q1@Q1AQ16Q17Q32Q19O1O1S4=O1S4>O2S4?O2O2f1Q15Q34Q1zf5f7O2S4@O2Q1oQ1qQ1rQ1tQ1EQ1HQ1LQ1NQ1DQ1AQ4>O2S4AQ1FQ12Q13Q4>O2Q15Q13Q4?O2pB1000pB1000S4BQ1IQ1JQ1KQ1AQ4>f1O3pB0000pB0120S4CQ1IQ1JQ12Q13Q4?O2pB1000pB1120S4DQ1ufDQ1nO2S4EQ28Q1sQ12Q13Q3OO2S4FpB1000pB1000S4GQ1vfEQ1nO2S4HQ2HQ1hQ10fFQ1zQ1{Q1nQ3QO2Q3OO2O3pB1000S4IQ1?fFQ1nO2S4JQ1pQ11Q12Q13Q3RO2Q15Q3RQ1nO2O2pB1000S4KQ1~fGQ1nO2S4LQ2NQ11Q15Q1nQ1kfHQ1nO2S4MO2Q12Q4MQ13O2O2pB1000S4NQ22fHQ1nO2S4OQ2GQ1hQ10Q1|fIQ1nO2S4PQ13O3pB1000S4QQ23fIQ1nO2S4RQ2GQ1hQ10Q1kfJQ1nO2S4SfJO3pB1000S4TQ1|fJQ1nO2S4UQ10Q1kfKQ1nO2S4VQ10Q11Q28Q15fDQ1CO2S4WQ11Q12Q13Q36Q1zfEfGO2S4XQ37O2S4YO2Q15Q4YQ4?O2O2fCQ12Q13fFO2S4ZQ15fGQ1CO2S4[Q11Q12Q13fJO2S4\Q15fJQ1CO2S4]Q11Q12Q13Q36Q1zfIfKO2S4^Q37O2S4_O2Q15Q4_Q4?O2O2fKQ12Q13fLO2S4`Q15fMQ1CO2S4aQ11Q2gQ15f8Q1nO2S4bQ11Q12Q13Q36Q1zfMfOO2S4cQ37O2S4dO2Q15Q4dQ4?O2O2fPQ12Q13f:O2S4eQ15f;Q1nO2S4fQ11Q2pQ15fQQ1CO2S4gQ11Q12Q13Q36Q1zfQfSO2S4hQ37O2S4iO2Q15Q4iQ4?O2O2fUQ3`Q15fTQ1CO2S4jQ11Q12Q13f[O2S4kQ15f[Q1>O2S4lQ11Q12Q13Q36Q1zfUfWO2S4mQ37O2S4nO2Q15Q4nQ4?O2O2fZQ12Q13f]O2S4oQ15f^Q1>O2S4pQ10Q10Q3qQ1TQ1SO1Q3rQ1VQ10O1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q3wQ2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q3xQ2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q3uQ1_Q1cO4Q1dO7S4qQ2yQ1ZO1Q3yQ1XQ10O1Q1YQ1ZQ1ZQ1[Q3{Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q3zQ1_Q1`Q10Q1aQ1bQ4=O1O3S4rO4Q1dO7O7O8O8O8Q1eQ1ipB2121pB2122pB2123pB012GpB012WQ10Q10Q3}Q3~Q26Q11Q42Q15Q41Q4?O2O2pB1000pB1000pB1000pB112GpB112Wf0f[fYfSfAf=O5pB2124pB012HpB012If1f0O2n2001000010121000000pB012JpB012Kf1f0O2n2001000010121000000pB012LpB012Mf1f0O2n2001000010121000000pB012PpB0129f1f0O2n2001000010121000000pB012:pB012;f1f0O2n2001000010121000000pB212=pB212>pB212<pB212?pB212@pB212ApB2125pB212QpB212RpB212SpB212TpB212UpB212Vi2Z7__sat39pB212ZpB0126f0O1Q12Q4@Q34O2Q1oQ1qQ1rQ1tQ1EQ1HQ1LQ1NQ4AQ4BQ4CQ4DQ4EQ4GQ4HQ4IQ4JQ4KQ4LQ4NQ4OQ4QQ4RQ4TQ4UQ10Q4VQ10Q11Q28Q4WQ11Q12Q13Q4XO2Q15Q4XQ4?O2O2fCQ4ZQ4[Q11Q4\Q4]Q11Q12Q13Q4^O2Q15Q4^Q4?O2O2fKQ4`Q4aQ11Q2gQ4bQ11Q12Q13Q4cO2Q15Q4cQ4?O2O2fPQ4eQ4fQ11Q2pQ4gQ11Q12Q13Q4hO2Q15Q4hQ4?O2O2fUQ3`Q4jQ11Q4kQ4lQ11Q12Q13Q4mO2Q15Q4mQ4?O2O2fZQ4oQ4pQ10Q10Q3qQ1TQ1SO1Q3rQ1VQ10O1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q43Q2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q2xQ2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q44Q2yQ1ZO1Q3yQ1XQ10O1Q1YQ1ZQ1ZQ1[Q45Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q3vQ1_Q4rO4Q1dO7O7O8O8O8Q1eQ1ipB2121pB2122pB2123pB012GpB012WQ10Q10Q46Q2{Q1OQ11Q47Q15Q40Q4?O2O2pB1000pB1000pB1000pB112GpB112Wf0f[fYfSfBf>O5pB2124pB012HpB012If1f0O2n2001000000121000000pB012JpB012Kf1f0O2n2001000000121000000pB012LpB012Mf1f0O2n2001000000121000000pB012PpB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB212=pB212>pB212<pB212?pB212@pB212ApB2125pB212QpB212RpB212SpB212TpB212UpB212VpB212ZpB0126f0O1n200212X00001021100011000pB212YpB212XQ11Q14Q15f0Q4?O2S4sO2g00VUQ10Q1zQ1{f1Q1CO2S4tf3O2Q10Q11Q14Q15f0Q1@Q1AQ16Q17Q32Q1:O1O1S4uO1S4vO2S4wO2O2i2[1zpB012[Q1oQ1qQ1rQ1tQ1DQ1AQ4vO2Q1FQ12Q13Q4vO2Q15Q13Q4wO2pB1000pB1000Q1IQ1JQ1KQ1AQ4vf1O3pB0000pB0120Q1IQ1JQ12Q13Q4wO2pB1000pB1120Q1EQ1HQ1LQ1NQ4AQ4BQ4CQ4DQ1ufCQ1nO2Q12Q13fCO2S4xQ1sQ12Q13Q1kfEQ1nO2S4yO2pB1000pB1000Q1vfDQ1nO2Q2HQ1hQ10fEQ1zQ1{Q1nQ3LO2Q4yO2O3pB1000Q1?fEQ1nO2Q1pQ11Q4FQ15Q3OQ1nO2O2pB1000Q1~fFQ1nO2Q2NQ11Q15Q1nQ3RO2Q12Q3RQ13O2O2pB1000Q22fGQ1nO2Q2GQ1hQ10Q1|fHQ1nO2Q13O3pB1000Q23fHQ1nO2Q2GQ1hQ10Q1kfIQ1nO2fIO3pB1000Q4PQ10Q4SQ10Q11Q12Q13fAO2S4zQ15fAQ4?O2Q11Q12Q13Q1zQ1{fBQ1CO2fDO2S4{O2Q15Q4{Q4wO2O2f@Q4xQ15fDQ4?O2Q11Q12Q13fGO2S4|Q4[Q11Q12Q13Q1zQ1{fFQ1CO2fHO2S4}O2Q15Q4}Q4wO2O2fFQ3ZQ4]Q11Q12Q13fMO2S4~Q4aQ11Q12Q13Q1zQ1{fJQ1CO2fLO2S50O2Q15Q50Q4wO2O2fNQ2mQ15fPQ1CO2Q11Q2kQ15f<Q1nO2S51Q11Q12Q13Q1zQ1{fNQ1CO2fPO2S52O2Q15Q52Q4wO2O2fSQ12Q13f>O2S53Q15f?Q1nO2S54Q11Q12Q13fTO2S55Q4jQ11Q12Q13Q1zQ1{fRQ1CO2fTO2S56O2Q15Q56Q4wO2O2fXQ12Q13fVO2S57Q15fWQ1CO2Q11Q12Q13f^O2S58Q4pQ11Q12Q13Q1zQ1{fVQ1CO2fXO2S59O2Q15Q59Q4wO2O2f]Q12Q13f`O2Q15faQ1>O2Q10Q10Q3fQ1Sg00W3Q3oQ3gQ3hQ10Q3nQ3iQ10Q3jQ3jQ3lO1O1O2S5:O3Q3pO2O2Q3fQ1SQ3gQ3hQ10g00W_Q10g00XHQ10Q16Q17Q17Q17Q17Q17Q17Q17Q17Q1=O1O1O1O1O1O1O1O1O1O2Q5:O3Q3hQ10Q3mQ3nO3O3Q3pO2Q1RQ1SO1O3O3Q1TQ1SO1Q3rQ1VQ10O1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q2wQ1_Q4rO4Q1dO7Q2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q2xQ2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q4qQ2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q44Q2yQ1ZO1Q3yQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q1^Q2uQ3tQ10Q30Q10Q2wQ1cO3Q3uO3S5;O4Q1dO7Q1WQ1XQ10O1Q1YQ1ZQ1ZQ1[Q1\Q10Q5;Q1_Q1`Q10Q1aQ1bQ4uO1O3O4Q1dO7O7O8O8O8O8Q1eQ1ipB2121pB2122pB2123pB012GpB012WQ10Q10Q4sQ2{Q26Q2iQ11Q12Q13Q1zQ1{f4Q1CO2f5O2S5<O2Q15Q5<Q4wO2O2pB1000pB1000pB1000pB1000pB112GpB112Wf0f\fZfEfFfAfBO6pB2124i2\3H15pB012\pB012Hf1f0O2n2001000010121000000pB012IpB012Jf1f0O2n2001000010121000000pB012KpB012Lf1f0O2n2001000010121000000pB012MpB012Pf1f0O2n2001000010121000000pB0129pB012:f1f0O2n2001000010121000000pB012;pB012<f1f0O2n2001000010121000000pB212=pB212>pB212?pB212@pB212ApB2125pB2126pB212QpB212RpB212SpB212TpB212UpB212VpB212Zi2]7__sat40pB212]i2^7__sat41pB212^g00Y1Q4tf3O2g00YNf1f3Q1oQ1qQ1rQ1tQ1EQ1HQ1LQ1NQ4AQ4BQ4CQ4DQ1ufAQ1nO2S5=Q4zQ1sQ3FpB1000pB1000S5>Q1vfBQ1nO2S5?Q2HQ1hQ10fCQ1zQ1{Q1nQ1|fCQ1nO2O2Q3EO2O3pB1000S5@Q1?fCQ1nO2S5AQ1pQ11Q12Q13Q3IO2Q15Q3IQ1nO2O2pB1000S5BQ1~fDQ1nO2S5CQ2NQ11Q15Q1nQ4yO2Q12Q4yQ13O2O2pB1000S5DQ22fEQ1nO2S5EQ2GQ1hQ10Q3QQ13O3pB1000S5FQ23fFQ1nO2S5GQ2GQ1hQ10Q3RfGO3pB1000S5HQ1|fGQ1nO2S5IQ10Q4MQ10Q11Q12Q13f?O2S5JQ15f?Q4?O2S5KQ11Q27Q3SO2f>Q4zQ15fBQ4?O2S5LQ11Q12Q13fEO2S5MQ3VQ11Q4ZQ15fFQ1CO2O2fDQ4|Q15fHQ1CO2S5NQ11Q3^Q15fKQ1CO2S5OQ11Q4\Q4]O2fLQ4~Q15fNQ1CO2S5PQ11Q2kQ51Q11Q12Q13fNO2Q5PO2fQQ53Q54Q11Q12Q13fRO2S5QQ15fRQ1CO2S5RQ11Q5QQ5RO2fVQ55Q15fUQ1CO2S5SQ11Q12Q13f\O2S5TQ15f\Q1>O2S5UQ11Q57Q15fVQ1CO2O2f[Q58Q15f_Q1>O2S5VQ10Q1RQ1SO1Q1TQ1SO1Q2sQ1VQ10O1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q3xQ2yQ1ZO1Q2tQ1XQ10O1Q1YQ1ZQ1ZQ1[Q2xQ2yQ1ZO1Q3yQ1XQ10O1Q1YQ1ZQ1ZQ1[Q2xQ3xO7O8O8Q1eQ1ipB2121pB2122pB2123pB012GQ10Q24Q2{Q11Q25Q15f2Q1CO2O2pB1000pB1000pB112Gf0fZfAfBO3pB2124pB012\pB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB012KpB012Lf1f0O2n2001000000121000000pB012MpB012Pf1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB012;pB012<f1f0O2n2001000000121000000pB212=pB212>pB212?pB212@pB212ApB2125pB2126pB212QpB212RpB212SpB212TpB212UpB212VpB212ZQ1oQ1qQ1rQ1tQ1EQ1HQ1LQ1NQ4AQ4BQ4CQ4DQ5=Q5>Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ10Q4MQ10Q11Q5JQ5KQ2of>Q4zQ5LQ11Q5MQ3VQ28fDQ4|Q5NQ11Q3^Q5OQ12Q13fHO2fLQ4~Q5PQ11Q2kQ51Q4`fQQ53Q54Q11Q5QQ5RQ12Q13fPO2fVQ55Q5SQ11Q5TQ5UQ55f[Q58Q5VQ2zQ2|f0fXfFO2pB2124pB012\pB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB012KpB012Lf1f0O2n2001000000121000000pB012MpB012Pf1f0O2n2001000000121000000pB0129pB012:f1f0O2n2001000000121000000pB012;pB012<f1f0O2n2001000000121000000pB212=pB212>pB212?pB212@pB212ApB2125pB2126pB212QpB212RpB212SpB212TpB212UpB212VpB212ZO4O6i2_2HbpB212_pB212Xi2`2HxpB212`i2a1xpB212ai2b1lpB212bi2c1hpB212ci2d2HhpB212di2e3H32pB212ei2f3H16pB212fQ11Q12Q13g00[2f2f1O2S5WO2Q15Q5WQ4wO2O2ei2g2HcpB012gi2h1cpB012hi2i1apB012io").
Qed.

Lemma adler32_upd_range : forall a buf,
  (forall b, In b buf -> 0 <= b < 256) -> 0 <= adler32_upd a buf < 2 ^ 64.
Proof.
  intros a buf Hb. unfold adler32_upd.
  destruct buf as [|c [|c' l]].
  - pose proof (adler32_model_canon a []) as ((? & ?) & _). lia.
  - pose proof (adler32_len1_range a c (Hb c (or_introl eq_refl))). lia.
  - pose proof (adler32_model_canon a (c :: c' :: l)) as ((? & ?) & _). lia.
Qed.

Lemma adler32_z_spec_upd : forall adler P d,
  0 <= adler -> P <> 0 -> adler32_z_spec adler P d = adler32_upd adler (bZ d).
Proof.
  intros adler P d Ha HP.
  destruct d as [|b [|b' l]].
  - rewrite (adler32_z_spec_model adler P [] Ha ltac:(cbn; lia) HP). reflexivity.
  - unfold adler32_z_spec, adler32_upd, bZ, map, adler32_len1. cbn [length Z.of_nat Pos.of_succ_nat Z.eqb Pos.eqb].
    unfold lo16, hi16, csub, adler_csub, bnth. cbn [nth]. reflexivity.
  - rewrite (adler32_z_spec_model adler P (b :: b' :: l) Ha ltac:(cbn; lia) HP). reflexivity.
Qed.


Lemma arr_slice_nat_In : forall (a : arr) k ofs b,
  (forall i, ofs <= i < ofs + Z.of_nat k -> 0 <= arr_get a i < 256) -> In b (arr_slice_nat a ofs k) -> 0 <= b < 256.
Proof.
  intros a k. induction k as [|k IH]; intros ofs b Hr Hin; [destruct Hin|].
  cbn [arr_slice_nat] in Hin. destruct Hin as [<-|Hin].
  - apply Hr. lia.
  - apply (IH (ofs + 1)); [intros i Hi; apply Hr; lia | exact Hin].
Qed.

Lemma arr_slice_In : forall (a : arr) ofs n b,
  (forall i, ofs <= i < ofs + n -> 0 <= arr_get a i < 256) -> In b (arr_slice a ofs n) -> 0 <= b < 256.
Proof.
  intros a ofs n b Hr Hin. unfold arr_slice in Hin.
  apply (arr_slice_nat_In a (Z.to_nat n) ofs b); [|exact Hin]. intros i Hi. apply Hr. lia.
Qed.






Definition fw_slide (s : deflate_state) (ws more : Z) : deflate_state :=
  let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) ws (wrap32 (ws - more))) in
  let s := set_match_start s (wrap32 (ds_match_start s - ws)) in
  let s := set_strstart s (ds_strstart s - ws) in
  let s := set_block_start s (ds_block_start s - ws) in
  let s := if ds_strstart s <? ds_insert s then set_insert s (ds_strstart s) else s in
  slide_hash s.


Definition fw_insert (s : deflate_state) : deflate_state :=
  if MIN_MATCH <=? ds_lookahead s + ds_insert s then
    let str := ds_strstart s - ds_insert s in
    let s := set_ins_h s (arr_get (ds_window s) str) in
    let s := set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 1))) in
    fill_window_insert (Z.to_nat (ds_insert s)) s str
  else s.

Definition fw_more (s : deflate_state) : Z := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s).

Lemma fill_window_body_eq : forall s ws,
  fill_window_body s ws =
  (let '(s1, more1) :=
     (if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s
      then (fw_slide s ws (fw_more s), wrap32 (fw_more s + ws)) else (s, fw_more s)) in
   if cs_avail_in (ds_strm s1) =? 0 then (s1, true)
   else let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more1 in
        (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false)).
Proof. intros s ws. reflexivity. Qed.


Definition fw_const (s s' : deflate_state) : Prop :=
  cs_input (ds_strm s') = cs_input (ds_strm s) /\ ds_wrap s' = ds_wrap s
  /\ ds_w_size s' = ds_w_size s /\ ds_hash_size s' = ds_hash_size s.

Local Ltac wf_tac HW := destruct HW; constructor; dsred; try assumption; try lia.

Lemma slide_hash_loop_wf16 : forall n a k ws i,
  k = Z.of_nat n -> k <= arr_len a -> (forall j, 0 <= j < arr_len a -> 0 <= arr_get a j < 65536) ->
  0 <= i < arr_len a -> 0 <= arr_get (slide_hash_loop n a k ws) i < 65536.
Proof.
  intros n a k ws i Hk Hka Ha Hi. rewrite (slide_hash_loop_get n a ws i k Hk Hka).
  destruct ((0 <=? i) && (i <? k)); [apply shm_range | apply Ha; exact Hi].
Qed.

Lemma fw_slide_wf : forall ws hs s more,
  fw_wf ws hs s -> ws + (ws - 262) <= ds_strstart s -> more = 2 * ws - ds_lookahead s - ds_strstart s ->
  fw_wf ws hs (fw_slide s ws more)
  /\ fw_const s (fw_slide s ws more)
  /\ ds_lookahead (fw_slide s ws more) = ds_lookahead s
  /\ ds_strstart (fw_slide s ws more) = ds_strstart s - ws.
Proof.
  ltac2:(KReplay.run1 (kr_t_FillWinModel ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10Q10g00\PS11Q10g00^4S12f3f2f1O3g000iS13g00E]S14f4g00NbS15f4g002?S16g002]S17g00N=S18Q18Q17Q17Q17Q17Q17g003BS19O1O1S1:O1O1O1S1;O1O1O1O1S1<O2O2g00_PS1=f2O1O2g00AmS1>Q10f2Q15Q15g00F:S1?Q16Q17Q19O1O1S1@f5O2g00a0S1Af3O1O2Q1=f3O1O2O3g00bQf6f5f4f2O4g000NS1BQ13Q16Q17Q17Q17Q17Q1;O1S1CO1O1S1DO1S1EO1S1Ff6O2Q13f6Q16Q17Q17Q17Q17Q17Q17Q1EO1O1O1O1O1O1S1GO1S1HO2O2g00clf7f6f5f3O4Q13Q14Q1=f5O1Q1Af5O1O2Q1?Q1@f7O2O2g00eFf8f7f6f4O4Q13g001ES1IQ1Af6O1O2g00fbf9f8f7f5O4Q1BQ13Q1Ig00h=S1Jf7O1O2Q13Q1Jf7O1Q1=f7O1O2O2g00i[f:f9f8f6O4Q1>Q10g00k5S1KQ10g00lKS1Lf8O1O2Q1?Q1@f:O2O3g00mif;f:f9f7O4Q1>Q10Q1KQ10g00oCS1Mf9O1O2f;O3g010_f<f;f:f8O4Q1>Q10Q1KQ10g0129S1Nf:O1O2f;O3g013Uf=f<f;f9O4Q1>Q10g014oS1Of;O1f<O3g016Pf>f=f<f:O4Q1>Q10g017jS1Pf<O1f>O3g019Hf?f>f=f;O4Q1BQ13Q16Q19O1f>O2Q13f>Q16Q17Q1GO1O1S1QO2O2g00VUS1RQ10Q15Q15Q1?Q1@f@O2Q1Af>O1O2Q1=f>O1O2S1SQ10Q1>Q10g01:cS1TQ15fAf0O2O1Q15Q14Q1=f?O1Q1Af?O1O2fAO2S1UO3i204morepB0120Q1RQ10Q15f@Q1SO2S1VQ10Q1>Q10f0Q1UO3i211zpB0121Q10Q10Q10g006SS1Wg0073S1XO1g007_S1YQ1XO1g00TMS1ZQ10g00IcS1[Q10f2O2S1\f1Q1[Q10f3O2S1]O4S1^g008]S1_Q10O1g009;S1`g009_S1aQ10O1g00:JS1bg00:iS1cQ1cg00;IS1dg00;iS1eQ10g00V2S1fQ10g00KLS1gQ10Q19O2S1hQ1fQ10Q1fQ10g00M=S1iQ10g00<TS1jQ10Q1@O2S1kQ1hO3S1lQ1gQ10Q17Q19O1O2S1mO3Q1gQ10Q18Q19O1O2S1nO3O3S1og01<8S1pQ1fQ10g00TkS1qQ10Q1nQ1mO3S1rQ1hO3O4g00>_S1sO7g00??Q1aQ10O1Q1dO2S1tg00?af0f2g00@SS1ug00@mS1vg00AMS1wO2Q1>Q1vg00BGf0f2O2Q1wO3dg00C3Q10Q1If1O3O4S1xi224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__x2pB0126i274__x3pB0127Q10Q10Q10Q1>Q10Q15f0Q15Q15Q1?Q1@f0O2f1O2f2O2O2Q15Q14f2f1O2f0O2O3pB1125pB1126pB1127f0Q1=f?O1Q1Af?O1fAO3i287__arithpB2128Q1TQ1VO1g01<_Q1Vg004kS1yQ1@Q16Q1;O1S1zO2S1{g001cS1|Q1IQ1@O2S1}Q13Q1IQ1zO2Q1|Q1Ig004NS1~Q1@Q1zO2S20O2pB1000pB1000S21Q13Q1IQ1@O2S22g005SS23g005oS24Q1@Q1zf1O3pB0000i292HapB0129S25Q22Q23Q13Q1IQ20O2pB1000pB1129S26Q10Q10Q10g00PES27Q1Xg00PeS28g00QQS29Q10g00R:S2:Q10g00RcS2;Q2;Q2;Q2;Q2;g00SBS2<O1O1S2=O1S2>O1S2?O1S2@O2S2AQ29Q10Q2:Q10Q2>O2S2BQ29Q10Q2:Q10Q2;Q2<O1O2Q2:Q10Q2<O2S2CO3O3O3g00SaS2DO2Q27Q1XQ28Q29Q10Q2:Q10Q2?O2S2EQ29Q10Q2:Q10Q2=O2S2FQ2CO3S2GO3Q2DO2S2HQ1WQ1XO1O3S2IO3Q1YQ1XO1Q1^Q1_Q10O1g00JAS2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1jQ10Q1IO2S2Kg00JeS2LQ1mO4Q1sO7S2Mg00KoS2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1rQ2LQ1lO4Q1sO7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dg00UNS2OQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1jQ10Q1FO2S2PQ2LQ1hO4Q1sO7S2QQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ2LQ1jQ10Q1HO2O4Q1sO7O7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1qQ10Q1hQ1fQ10Q1hQ1jQ10Q1<O2S2RO3O3Q2LQ1nO4Q1sO7Q2NQ1cO1Q2OQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q2KQ2LQ1oO4Q1sO7Q1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1og00=7S2Sg00=^Q10Q1kg00>AQ1;O1O3S2TO4Q1sO7O7O8O8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127Q10Q10Q10Q13Q1If1O2S2UQ13Q14f3f2O2Q1?Q1@f1O2S2VO2Q1BQ13Q1Ff2O2S2WQ13f2Q1HO2O2Q13Q14f3Q15f3Q1<O2O2f5O2Q1BQ13Q1IQ15f4Q15Q15Q1?Q1@f4O2S2Xf5O2f6O2O2S2YO2Q1|Q2YQ20O2O2pB1000pB1000pB1000pB1000pB1125pB1126pB1127f0Q1=fAO1Q1AfAO1fCf:f;f<f>O7pB2128i2:6__sat0pB212:i2;6__sat1pB212;O2O6f=f:O6Q1>Q10Q1TQ15f@f=O2O1Q15Q14Q1=f>O1Q1Af>O1O2f@O2O3g00O?S2ZQ15Q1=f?O1fAO2S2[Q1Jf?O1O2g00OaS2\Q1|Q2[Q1Jf?O1O2Q13Q1Jf?O1Q2[O2g00M`S2]Q2[Q1Jf?O1O2O3Q2]Q15Q1=f@O1fBO2Q1Jf@O1O2Q1vQ2\Q1|Q15Q1=fAO1fCO2S2^Q1JfAO1O2Q13Q1JfAO1Q2^O2Q1BQ12fEfDg01>7S2_g01?TS2`Q1vQ11f1g01A1S2ag01BPS2bg01D4S2cg01EUS2dg01G9S2efCg01HXS2fQ10Q1LfCO1Q1IQ1LfCO1fEQ1TQ15fEfBO2O1S2gO6O2Q1TQ15g01IoS2hfCO1fEO2O1S2iO2Q15Q1=fCO1fEO2S2jO2Q15g01KRS2kfCO1fEO2S2lO2S2mQ2jO2S2nQ2mn0100000020000S2og01M5S2pg01NVS2qQ1OQ2oO1S2rO1Q1NQ2oO1Q2rQ1PQ2oO1S2sO4O2Q2pQ2qQ2sO1Q1MQ2oO1Q2sQ2sO4O2S2tO3Q1Bg01O6S2ufCQ2tO2Q1BQ1>Q10Q1AQ2oO1Q1AfCO1O3Q1>Q10Q1=Q2oO1Q2jO3O2O2O2f1Q1|Q15Q1=fBO1fDO2S2vQ1JfBO1O2Q1RQ10fEQ10Q1BQ12fFfEQ2_Q2`Q2aQ2bQ2cQ2dQ2efDQ2fQ10Q1LfDO1Q1IQ1LfDO1fFQ1TQ15fFfCO2O1O6O2Q1TQ15Q2hfDO1fFO2O1S2wO2Q15Q1=fDO1fFO2S2xO2Q15Q2kfDO1fFO2S2yO2S2zQ2xO2S2{Q2pQ2qQ1OfDO1O1Q1NfDO1Q1OfDO1f0O4S2|O2Q2pQ2qf0O1Q1MfDO1f0f0O4S2}O2S2~O3Q1BQ2ufDQ2~O2Q1BQ1>Q10Q1AfDO1Q1AfDO1O3Q1>Q10Q2xQ2xO3O2S30O2O2pB0121Q1RQ10fDQ10Q1BQ12fFfEQ2_Q2`Q2{Q2pQ2qf0O1Q1NfDO1f0fFO4S31O2Q2pQ2qfFO1Q1MfDO1fFfFO4S32O2S33O3Q1BQ2ufDQ33O2Q30O2O2pB0121Q1RQ10Q15Q14Q1=fCO1Q1AfCO1O2fEO2S34Q10Q1BQ12fFfEQ2_Q2`Q2aQ2bQ2cQ2dQ2efDQ2fQ10Q1LfDO1Q1IQ1LfDO1fFf0O6O2Q2wO2Q2xO2Q2yO2S35Q2xO2Q2pQ2qfEO1Q1NfDO1fEfFO4S36O2Q32O2S37O3Q1BQ2ufDQ37O2Q30O2O2pB0121g00HgS38Q12fEfDQ2_Q2`Q2aQ2bQ2cQ2dQ2efCQ2fQ10Q1LfCO1Q1IQ1LfCO1fEQ34O6O2Q2iO2Q2jO2Q2lO2S39Q2jO2Q2pQ2qfDO1Q1NfCO1fDfEO4S3:O2Q2pQ2qfEO1Q1MfCO1fEfEO4S3;O2S3<O3Q1BQ2ufCQ3<O2S3=Q1BQ1>Q10Q1AfCO1Q1AfCO1O3S3>Q1>Q10Q2jQ2jO3S3?O2S3@O2Q12fEfDfCQ12fFfEQ2_Q2`Q2aQ2bQ2cQ2dQ2efDQ2fQ10Q1LfDO1Q1IQ1LfDO1fFQ15Q14Q1=fDO1Q1AfDO1O2fFO2O6O2Q2wO2Q2xO2Q2yO2S3AQ2xO2Q36O2Q32O2O3fAQ1>Q10Q1Pf_O1faO3S3BQ1BQ13Q1FfbO2Q13fbQ1HO2O2S3CQ1>Q10Q1KQ10Q1LfaO1O2Q1?Q1@fcO2O3S3DQ1>Q10g01PSS3EfbO1Q1?Q1@fdO2O3S3FQ1>Q10Q1KQ10Q1MfcO1O2feO3S3GQ1>Q10g01R6S3HfdO1Q15ffQ16Q19O1O2O3S3IQ1>Q10Q1OfeO1ffO3S3JQ1BQ13Q16Q19O1fgO2Q13fgQ1QO2O2S3KQ1>Q10Q1KQ10Q1NfgO1O2fhO3S3LQ1>Q10g01STS3MfhO1Q15fiQ16Q19O1O2O3S3NQ1BQ13Q1Ig01U5S3OfiO1O2Q1|Q3OfiO1Q1zO2O2S3PQ1BQ13Q1IQ1JfjO1O2Q13Q1JfjO1Q1=fjO1O2O2S3QQ13Q1IQ1AfkO1O2S3RQ13Q14Q1=flO1Q1AflO1O2Q1?Q1@fnO2O2S3SQ1BQ13Q1IQ2hfmO1O2Q1|Q2hfmO1Q20O2O2S3TQ1BQ13Q1Ig01VWS3UfnO1O2Q1|Q3UfnO1Q20O2O2S3VQ1BQ13Q1Ig01X4S3WfoO1O2Q1|Q3WfoO1Q1~Q1@Q16Q1CO1S3XO2S3YO2O2S3ZQ13Q1Ig01YVS3[g01[5S3\fpO1O1O2S3]Q1BQ13Q1Ig01\QS3^Q3\fqO1O1S3_O2Q1|Q3_Q20O2O2S3`Q13Q14Q3[Q3\frO1O1Q3^Q3\frO1O1O2Q1KQ10g01^1S3aQ3\frO1O1O2O2S3bQ1BQ13Q1Ig01_NS3cQ3\fsO1O1S3dO2Q1|Q3dQ3YO2O2S3eQ1BQ13Q1Ig01`nS3fftO1O2Q13Q3fftO1Q1@O2O2S3gQ1>Q10Q3ffuO1Q16Q19O1O3Q1BQ13Q1Ig01bJS3hQ3\fvO1O1S3iO2Q1|Q3iQ3YO2O2pB1000S3jQ1>Q10Q3ffvO1Q1@O3Q1BQ13Q1IQ3hQ3\fwO1O1S3kO2Q1|Q3kQ3YO2O2pB1000S3lQ10Q1BQ13Q1If0O2S3mQ1|f0Q1?Q1@fzO2O2O2Q1BQ13Q1Ig01cgS3nQ10Q1LfyO1f1O3S3oO2Q1|Q3oQ16Q1DO1S3pO2O2pB1000i2<1ipB112<S3qQ10Q1BQ3mQ1|f0f{O2O2S3rQ1BQ13Q1IQ3nQ10Q1MfzO1f1O3S3sO2Q1|Q3sQ1QO2O2pB1000pB112<S3tQ10Q3rQ1BQ13Q1IQ3nQ10Q1Nf{O1f1O3S3uO2Q1|Q3uQ1QO2O2pB1000pB112<S3vQ10Q1BQ3mQ1|f0Q1KQ10Q3aQ3\f{O1O1O2O2O2Q1BQ13Q1IQ3nQ10Q3aQ3\f|O1O1f1O3S3wO2Q1|Q3wQ3pO2O2pB1000pB112<S3xg01e=S3yf}f|Q2_Q2`Q2aQ2bQ2cQ2dQ2ef{Q2fQ10Q1Lf{O1Q1IQ1Lf{O1f}Q15Q14Q1=f{O1Q1Af{O1O2f}O2S3zO6S3{O2Q1TQ15Q2hf{O1f}O2S3|O1S3}O2Q15Q1=f{O1f}O2S3~O2Q15Q2kf{O1f}O2O2S40Q3~O2Q2pQ2qf|O1Q1Nf{O1f|f}O4S41O2Q2pQ2qf}O1Q1Mf{O1f}f}O4S42O2S43fnQ1>Q10Q1PQ43O1f}O3efvQ1BQ13Q1Ff}O2Q13f}Q1HO2O2eS44Q1RQ10Q1KQ10Q1Lf{O1O2Q10Q1>Q10f0Q1?Q1@f~O2S45O3pB0121frQ1KQ10Q3{O2g01fYQ10Q1Lf{O1Q1IQ1Lf{O1f}Q3zO6O6S46Q1>Q10Q1KQ10Q1LQ43O1O2Q1?Q1@f}O2S47O3efHQ1>Q10Q3EQ43O1Q47O3eQ1RQ10Q1KQ10Q1Mf{O1O2Q10Q1>Q10f0f~O3pB0121fqQ1KQ10Q42O2g01h4S48Q2qf}O1Q1Mf{O1f}f}O4O6S49Q1>Q10Q1KQ10Q1MQ43O1O2f}O3efFQ1>Q10Q3HQ43O1Q15f}Q16Q19O1O2S4:O3efoQ1>Q10Q1OQ43O1f|O3efmQ1BQ13Q16Q19O1f|O2Q13f|Q1QO2O2eS4;Q1RQ10Q1KQ10Q1Nf{O1O2Q10Q1>Q10f0f}O3pB0121fpQ1KQ10Q41O2Q48Q2qf|O1Q1Nf{O1f|f}O4O6S4<Q1>Q10Q1KQ10Q1NQ43O1O2f|O3efBQ1>Q10Q3MQ43O1Q15f|Q16Q19O1O2S4=O3efAQ1BQ13Q1IQ3OQ43O1S4>O2Q1|Q4>Q1zO2O2eQ1{Q21Q25Q26Q1yQ1@Q3XO2S4?Q1}Q13Q1IQ3XO2Q1|Q1IQ3YO2pB1000pB1000S4@Q22Q23Q24Q1@Q3Xf1O3pB0000pB0129S4AQ22Q23Q13Q1IQ3YO2pB1000pB1129S4BQ1BQ13Q1IQ3cQ3\p+01@O1O1S4CO2S4DQ1|Q4CQ3YO2S4EQ1BQ13Q1IQ15Q1=p+01AO1p+01CO2S4FO2Q13Q4FQ4FO2O2f;Q13Q1IQ3cQ3\p+01BO1O1O2S4GQ1|Q3cQ3\p+01CO1O1Q3YO2S4HQ1BQ13Q1IQ3^Q3\p+01DO1O1S4IO2S4JQ1|Q4IQ20O2S4KQ1BQ13Q1IQ15Q1=p+01EO1p+01GO2S4LO2Q13Q4LQ4LO2O2fAQ13Q1IQ3^Q3\p+01FO1O1O2S4MQ1|Q3^Q3\p+01GO1O1Q20O2S4NQ1BQ13Q1IQ3Wp+01HO1O2S4OQ1|Q3Wp+01HO1Q3YO2S4PQ1BQ13Q1IQ15Q1=p+01IO1p+01KO2S4QO2Q13Q4QQ4QO2O2fGQ13Q1IQ3Wp+01JO1O2S4RQ1|Q3Wp+01KO1Q3YO2S4SQ1BQ13Q1IQ3Up+01LO1O2S4TQ1|Q3Up+01LO1Q20O2S4UQ1BQ13Q1IQ15Q1=p+01MO1p+01OO2S4VO2Q13Q4VQ4VO2O2fLQ13Q1IQ3Up+01NO1O2S4WQ1|Q3Up+01OO1Q20O2S4XQ1BQ13Q1IQ2hp+01PO1O2S4YQ1|Q2hp+01PO1Q20O2S4ZQ1BQ13Q1IQ15Q1=p+01QO1p+01SO2S4[O2Q13Q4[Q4[O2O2fQQ13Q1IQ2hp+01RO1O2S4\Q1|Q2hp+01SO1Q20O2S4]Q1BQ13Q1IQ3Op+01TO1O2S4^Q1|Q3Op+01TO1Q1zO2S4_Q1BQ13Q1IQ15Q1=p+01UO1p+01WO2S4`O2Q13Q4`Q4`O2O2fYQ13Q1IQ3Op+01VO1O2S4aQ1|Q3Op+01WO1Q1zO2S4bp-0p-0Q10Q10Q10Q27Q1XQ28Q29Q10Q2BQ2GO3Q2DO2Q1WQ1XO1O3S4cQ1YQ1XO1Q1ZQ10Q1ZQ10g008?S4dQ10O1f2Q1ZQ10Q4dQ10O1f3Q1ZQ10Q1]f3Q4dQ10O1O4O4S4eO4f1Q4dQ10O1O4S4fQ1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q2PQ2LQ1mO4Q1sO7S4gg01i\S4hQ1aQ10O1Q1bQ1cQ1cQ1df5O6S4iO7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1qQ10Q1mQ1fQ10Q1mQ2RO3O3Q2LQ1hO4Q1sO7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4hQ1aQ10O1Q1bQ1cQ1cQ1df6O6S4jQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1gQ10Q17Q18Q18Q17Q19O1O1S4kO1S4lO1O2Q2LQ1kO4Q1sO7S4mO7S4nQ2NQ1cO1Q2OQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q2KQ2LQ1fQ10Q1hQ1mO3S4oO4Q1sO7Q1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q4oQ2LQ4oO4Q1sO7O7O8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127i2=4__p1pB012=i2>4__p2pB012>p-0p-0Q10Q10Q10Q1BQ13Q1Ff1O2f3O2Q13Q14f2Q15f2Q1<O2O2f1O2Q1Bf6Q13f4Q1@O2S4pO2Q1BQ13Q1IQ15f3f4O2S4qO2Q13Q4qQ4qO2O2pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112>f0Q13Q1IQ3fp+01YO1O2S4rQ13p+01[Q1HO2S4sQ3fp+01YO1p+01[Q1=p+01YO1p+01Tp+01VfSO8pB2128i2?3H10pB012?i2@2H9pB012@f1f0O2n2001000000121000000i2A2H8pB012Ai2B2H7pB012Bf1f0O2n2001000000121000000i2C2H6pB012Ci2D2H5pB012Df1f0O2n2001000000121000000i2E2H4pB012Ei2F2H3pB012Ff1f0O2n2001000000121000000i2G2H2pB012Gi2H2H1pB012Hf1f0O2n2001000000121000000i2I2H0pB012Ii2J1HpB012Jf1f0O2n2001000000121000000i2K6__sat5pB212Ki2L6__sat6pB212Li2M6__sat7pB212Mi2N6__sat8pB212NQ1BQ13Q1IQ1JQ43O1S4tO2Q13Q4tQ1=Q43O1S4uO2O2eftQ13Q1IQ1AQ43O1S4vO2eQ1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ4DQ4EQ13Q14Q4FQ1Ap+01AO1O2Q1?Q1@p+01CO2O2f;Q4GQ4HQ1BQ4JQ4KQ13Q14Q4LQ1Ap+01EO1O2Q1?Q1@p+01GO2O2fAQ4MQ4NQ1BQ4OQ4PQ13Q14Q4QQ1Ap+01IO1O2Q1?Q1@p+01KO2O2fGQ4RQ4SQ1BQ4TQ4UQ13Q14Q4VQ1Ap+01MO1O2Q1?Q1@p+01OO2S4wO2fLQ4WQ4XQ1BQ4YQ4ZQ13Q14Q4[Q1Ap+01QO1O2Q1?Q1@p+01SO2O2fQQ4\Q4]Q1BQ4^Q4_Q13Q14Q4`Q1Ap+01UO1O2Q1?Q1@p+01WO2O2fYQ4aQ4bp-0p-0Q10Q10Q10Q10Q4cQ1YQ1XO1Q1ZQ10Q1ZQ10Q4dQ10O1f2Q1ZQ10Q4dQ10O1f4Q1ZQ10Q1[Q10f4O2f4Q4dQ10O1O4O4S4xO4f1Q1]O4S4yQ1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1qQ10Q1hQ1nO3Q2LQ1iQ10Q1kQ1mO3S4zO4Q1sO7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4gQ4jO7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4hQ1aQ10O1Q1bQ1cQ1cQ1df7O6S4{Q4mO7Q2NQ1cO1Q1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1qQ10Q4oQ1nO3Q2LQ4zO4Q1sO7O8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127i2O4__x4pB012OpB012=pB012>p-0p-0Q10Q10Q10Q10Q13Q14f0f2O2Q2VO2Q1BQ2Wf5O2Q1Bf7Q13f5Q1@O2O2Q13Q14Q4qf5O2Q2XO2pB1000pB1000pB1000pB1125pB1126pB1127pB112OpB112=pB112>f0Q4rQ4sQ3fp+01YO1Q1Ap+01YO1p+01[Q1=p+01YO1p+01Sp+01TfSO9pB2128pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB012CpB012Df1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212KpB212LpB212MpB212NS4|Q13Q14Q4uQ4vO2Q47O2eg01j@Q3|O1Q1BQ13Q1IQ3}O2Q1|Q3}Q20O2O2Q1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ13Q1IQ1TQ15Q2hp+01AO1p+01CO2O1S4}O2Q1|Q4}Q20O2Q1BQ13Q1IQ1TQ15Q2hp+01BO1p+01DO2O1S4~O2Q1|Q4~Q20O2O2f4Q13Q1IQ1TQ15Q2hp+01CO1p+01EO2O1O2Q1|Q1TQ15Q2hp+01DO1p+01FO2O1Q20O2Q1BQ13Q1IQ3cQ3\p+01EO1O1S50O2Q1|Q50Q3YO2Q1BQ13Q1IQ1TQ15Q2hp+01FO1p+01HO2O1S51O2Q1|Q51Q20O2O2f@Q13Q1IQ3cQ3\p+01GO1O1O2Q1|Q3cQ3\p+01HO1O1S52Q3YO2S53Q1BQ13Q1IQ3^Q3\p+01IO1O1S54O2Q1|Q54Q20O2Q1BQ13Q1IQ1TQ15Q2hp+01JO1p+01LO2O1S55O2Q1|Q55Q20O2O2fFQ13Q1IQ3^Q3\p+01KO1O1O2Q1|Q3^Q3\p+01LO1O1S56Q20O2S57Q1BQ13Q1IQ3Wp+01MO1O2Q1|Q3Wp+01MO1Q3YO2Q1BQ13Q1IQ1TQ15Q2hp+01NO1p+01PO2O1S58O2Q1|Q58Q20O2O2fLQ13Q1IQ3Wp+01OO1O2Q1|Q3Wp+01PO1Q3YO2S59Q1BQ13Q1IQ3Up+01QO1O2Q1|Q3Up+01QO1Q20O2Q1BQ13Q1IQ1TQ15Q2hp+01RO1p+01TO2O1S5:O2Q1|Q5:Q20O2O2fQQ13Q1IQ3Up+01SO1O2Q1|Q3Up+01TO1Q20O2S5;Q1BQ13Q1IQ2hp+01UO1O2Q1|Q2hp+01UO1Q20O2Q1BQ13Q1IQ1TQ15Q2hp+01VO1p+01XO2O1S5<O2Q1|Q5<Q20O2O2fVQ13Q1IQ2hp+01WO1O2Q1|Q2hp+01XO1Q20O2S5=Q1BQ13Q1IQ3Op+01YO1O2Q1|Q3Op+01YO1Q1zO2Q1BQ13Q1IQ1TQ15Q2hp+01ZO1p+01\O2O1S5>O2Q1|Q5>Q20O2O2f^Q13Q1IQ3Op+01[O1O2Q1|Q3Op+01\O1Q1zO2S5?p-0Q10Q10Q1WQ1XO1Q1YQ1XO1Q1ZQ10Q4dQ10O1f1Q1ZQ10Q4dQ10O1f2Q1ZQ10Q4dQ10O1f2Q1ZQ10Q1\f2Q4dQ10O1O4O4O4O4Q1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ2SQ2TO4Q1sO7S5@Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q2KQ2LQ1hO4Q1sO7S5AQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4hQ1aQ10O1Q1bQ1cQ1cQ1df4O6Q1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1gQ10Q18Q4lO1O2Q2LQ1kO4Q1sO7S5BO7Q2NQ1cO1Q2OQ1aQ10O1Q1bQ1cQ1cQ1dQ5AQ5@O7O8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB012=p-0Q10Q10Q1|f0Q20O2Q2UQ1Bf4Q13f3Q1@O2S5CO2S5DQ1BQ13Q1If3O2S5EQ1|f3Q20O2O2pB1000pB1000pB1000pB1125pB1126pB112=f0Q13Q1IQ3fp+01^O1O2Q3fp+01^O1Q1TQ15Q2hp+01^O1p+01`O2O1fIfJfXO6pB2128i2P3H12pB012Pi2Q3H11pB012Qf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB012CpB012Df1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212KpB212LpB212MpB212NpB212JS5FQ1BQ13Q1IQ2hQ43O1S5GO2Q1|Q5GQ20O2O2ef<Q1BQ13Q1IQ3UQ43O1S5HO2Q1|Q5HQ20O2O2ef;Q1BQ13Q1IQ3WQ43O1S5IO2Q1|Q5IQ3YO2O2ef:Q13Q1IQ3[Q3\Q43O1S5JO1S5KO2ef9Q1BQ13Q1IQ3^Q5JO1S5LO2Q1|Q5LQ20O2O2ef8Q13Q14Q5KQ5LO2Q1KQ10Q3aQ5JO1O2O2ef7Q1BQ13Q1IQ3cQ5JO1S5MO2Q1|Q5MQ3YO2O2ef6Q1BQ13Q1IQ3fQ43O1S5NO2Q13Q5NQ1@O2O2ef5Q1>Q10Q5NQ16Q19O1O3Q1BQ13Q1IQ3hQ3\Q2_Q2`Q2aQ2bQ2cQ2dQ2ef|Q2fQ10Q1Lf|O1Q1IQ1Lf|O1f~Q15Q14Q1=f|O1Q1Af|O1O2f~O2O6O2Q1TQ15Q2hf|O1f~O2O1O2Q15Q1=f|O1f~O2S5OO2Q15Q2kf|O1f~O2O2S5PQ5OO2Q2pQ2qf}O1Q1Nf|O1f}f~O4S5QO2Q2pQ2qf~O1Q1Mf|O1f~f~O4S5RO2O1S5SO1S5TO2Q1|Q5TQ3YO2O2S5UpB1000ef4Q1>Q10Q5NQ1@O3Q5UpB1000eQ10Q1BQ3mQ1|f0Q45O2O2S5VQ1RQ10Q1vQ10g01k[S5WQ5Wg01l9S5XQ1If1O2S5YQ2]f1Q14Q1Ig01lVS5ZQ1IQ15Q14Q1=f}O1Q1Af}O1O2p+01@O2S5[O2O2O2O2g01m3S5\Q10Q1Lf}O1f1O3O2Q3nQ10Q1Lf}O1Q14p+01@Q15f1Q1IO2O2O3Q3nQ10Q1Lf}O1f1O3n0100000020000Q10Q1BQ3mQ1|f0Q3pO2O2pB0121g01nIQ1If1O2Q2\Q2UQ1|f1Q1IO2Q5YO3Q5XQ1If2O2Q1vQ2\Q5EQ1|f3Q1IO2Q1BQ13Q1IQ1vQ10Q5WQ5Wf1Q2]f5Q14Q1IQ5ZQ1IQ15Q14Q1=p+01BO1Q1Ap+01BO1O2p+01DO2O2O2S5]O2S5^O2Q5\Q10Q1Lp+01BO1f5O3O2Q3nQ10Q1Lp+01BO1Q14p+01DQ15f5Q1IO2O2O3Q3nQ10Q1Lp+01BO1f5O3n0100000020000S5_O2Q1|Q5_Q3pO2O2f1Q13Q1If4O2S5`Q2Zf5Q5]O2S5aQ2\Q1|f5Q5]O2Q13Q5]f5O2Q5^O3S5bQ2]f6Q14Q1IQ5ZQ1IQ15Q14Q1=p+01CO1Q1Ap+01CO1O2p+01EO2O2O2O2S5cQ1vQ2\Q1|f7Q14Q1IQ5ZQ1IQ15Q14Q1=p+01DO1Q1Ap+01DO1O2p+01FO2O2O2S5dO2S5eQ13Q5df7O2S5fQ1BQ13Q1IQ1vQ10Q5WQ5WQ1wf1O2Q5\Q10Q1Lp+01FO1f9O3S5gO2Q3nQ10Q1Lp+01FO1Q14p+01HQ15f9Q1IO2O2O3S5hQ3nQ10Q1Lp+01FO1f9O3S5in0100000020000S5jO2Q1|Q5jQ3pO2O2f1Q1|f8Q14Q1IQ5ZQ1IQ15Q14Q1=p+01EO1Q1Ap+01EO1O2p+01GO2O2O2S5kO2S5lQ5gQ1vQ1vQ1BQ13Q1IQ1vQ10Q5WQ5WQ1wQ1wO2S5mf0O2Q3nQ10Q1Lp+01HO1Q14p+01JQ15f;Q1IO2O2O3S5nQ3nQ10Q1Lp+01HO1f;O3S5on0100000020000S5pO2Q1|Q5pQ3pO2O2f0f>Q14p+01IQ15f:Q1IO2O2S5qg01nkS5rQ1IQ15Q14Q1=p+01GO1Q1Ap+01GO1O2p+01IO2S5sO2S5tg01oMS5uQ1BQ1|Q1IQ5sO2Q1>Q10Q5ZQ1IQ5sO2S5vQ5sO3O2Q1BQ13Q5sQ1IO2Q1>Q10Q5vQ1IO3O2O2S5wQ5ZQ1IQ15Q14Q1=p+01HO1Q1Ap+01HO1O2p+01JO2O2S5xQ10Q1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ13Q1If@O2S5yQ1|f@Q4wO2S5zQ1BQ13Q1IQ14p+01PQ15fAQ1IO2O2S5{O2Q1|Q5{Q1?Q1@p+01PO2S5|O2O2f?Q13Q1IfBO2S5}Q1|fCQ1?Q1@p+01RO2O2S5~Q1BQ13Q1IQ3cQ3\p+01QO1O1S60O2S61Q1|Q60Q3YO2S62Q1BQ13Q1IQ14p+01TQ15fEQ1IO2O2S63O2Q1|Q63Q1?Q1@p+01TO2S64O2O2fLQ13Q1IQ3cQ3\p+01SO1O1O2S65Q1|Q3cQ3\p+01TO1O1Q3YO2S66Q1BQ13Q1IQ3^Q3\p+01UO1O1S67O2S68Q1|Q67Q20O2S69Q1BQ13Q1IQ14p+01XQ15fIQ1IO2O2S6:O2Q1|Q6:Q1?Q1@p+01XO2S6;O2O2fRQ13Q1IQ3^Q3\p+01WO1O1O2S6<Q1|Q3^Q3\p+01XO1O1Q20O2S6=Q1BQ13Q1IQ3Wp+01YO1O2S6>Q1|Q3Wp+01YO1Q3YO2S6?Q1BQ13Q1IQ14p+01\Q15fMQ1IO2O2S6@O2Q1|Q6@Q1?Q1@p+01\O2S6AO2O2fXQ13Q1IQ3Wp+01[O1O2S6BQ1|Q3Wp+01\O1Q3YO2S6CQ1BQ13Q1IQ3Up+01]O1O2S6DQ1|Q3Up+01]O1Q20O2S6EQ1BQ13Q1IQ14p+01`Q15fQQ1IO2O2S6FO2Q1|Q6FQ1?Q1@p+01`O2S6GO2O2f]Q13Q1IQ3Up+01_O1O2S6HQ1|Q3Up+01`O1Q20O2S6IQ1BQ13Q1IQ2hp+01aO1O2S6JQ1|Q2hp+01aO1Q20O2S6KQ1BQ13Q1IQ14p+01dQ15fUQ1IO2O2S6LO2Q1|Q6LQ1?Q1@p+01dO2S6MO2O2fbQ13Q1IQ2hp+01cO1O2S6NQ1|Q2hp+01dO1Q20O2S6OQ1BQ13Q1IQ3Op+01eO1O2S6PQ1|Q3Op+01eO1Q1zO2S6QQ1BQ13Q1IQ14p+01hQ15fYQ1IO2O2S6RO2Q1|Q6RQ1?Q1@p+01hO2S6SO2O2fjQ13Q1IQ3Op+01gO1O2S6TQ1|Q3Op+01hO1Q1zO2S6Up-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q27Q1XQ28Q29Q10Q2:Q10Q2;Q2@O1O2S6VQ29Q10Q2AQ2GO3O3Q2DO2Q27Q1XQ2HQ27Q1XQ2HQ27Q1XQ28Q29Q10Q6VQ29Q10Q2AQ29Q10Q2BQ2CO3O3O3Q2DO2Q1WQ1XO1O3O3O3O3Q1YQ1XO1Q1ZQ10Q1ZQ10Q4dQ10O1f2Q1ZQ10Q4dQ10O1f6Q1]O4O4f1Q1ZQ10Q4dQ10O1f6Q1ZQ10Q1ZQ10Q4dQ10O1f6Q1[Q10f6O2O4f6Q1ZQ10Q1[Q10f5O2f4Q4dQ10O1O4O4O4O4Q1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dg01ogS6WQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4hQ1aQ10O1Q1bQ1cQ1cQ1df8O6S6XQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1gQ10Q18Q18Q17Q18Q19O1O1S6YO1O1O2S6ZQ1pQ1fQ10Q1qQ10Q1gQ10Q17Q18Q18Q19O1O1S6[O1O2Q1gQ10Q18Q6[O1O2O3S6\Q1hO3O4Q1sO7O7Q2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4hQ1aQ10O1Q1bQ1cQ1cQ1df9O6Q1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q6ZQ1pQ2KO4Q1sO7O7O7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1mQ2SQ1qQ10Q2KQ6ZO3O4Q1sO7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2MQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q6\Q2LQ1lO4Q1sO7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ2QQ4hQ1aQ10O1Q1bQ1cQ1cQ1df:O6O7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4hQ1aQ10O1Q1bQ1cQ1cQ1df;O6Q5BO7Q2NQ1cO1Q2OQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q2KQ2LQ1qQ10Q1hQ1fQ10Q1mQ2KO3O3S6]O4Q1sO7Q1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q6]Q2SQ1lO4Q1sO7O7O8O8O8O8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127pB012Oi2R4__x5pB012Ri2S4__x6pB012SpB012=pB012>i2T4__p3pB012Ti2U4__p4pB012Up-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q5uQ1Bf6Q1>Q10f5Q15Q14f2f3O2f0O2O3O2Q1Bf7Q1>Q10f5Q1IO3O2O2Q1|f2Q14Q1If6O2O2Q5EQ13Q14f5f6O2Q1?Q1@f3O2O2Q1BQ13Q1Ff4O2f<O2Q1Bf>Q13f9Q1@O2O2Q1BQ13Q1IQ14f6Q15f7Q1IO2O2S6^O2Q1|Q6^Q1?Q1@f6O2O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB112OpB112RpB112SpB112=pB112>pB112TpB112Uf0Q13Q1IQ3fp+01jO1O2S6_Q13p+01lQ1HO2Q13Q15Q14Q1=p+01jO1Q1Ap+01jO1O2p+01lO2S6`Q1IO2Q1|Q1IQ6`O2fQQ3fp+01jO1Q1Ap+01jO1Q1=p+01jO1f]p+01lfRfTfXp+01dp+01efdO@pB2128i2V3H15pB012Vi2W3H14pB012Wf1f0O2n2001000000121000000i2X3H13pB012XpB012Pf1f0O2n2001000000121000000pB012QpB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB012Cf1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB212LpB212MpB212Ni2Y6__sat9pB212Yi2Z2z5pB212ZpB212DO2Q1BQ13Q1IQ1vQ10Q5WQ5mQ1wO2Q3nQ10Q1Lp+01GO1Q5qO3S6aQ3nQ10Q1Lp+01GO1f:O3S6bn0100000020000S6cO2Q1|Q6cQ3pO2O2ef>f:Q5tQ5wQ5xQ10Q1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ5yQ5zQ1BQ13Q1IfAO2Q1|fAQ5|O2O2f?Q5}Q5~Q1BQ61Q62Q1BQ13Q1IfEO2Q1|fEQ64O2O2fLQ65Q66Q1BQ68Q69Q1BQ13Q1IfIO2Q1|fIQ6;O2O2fRQ6<Q6=Q1BQ6>Q6?Q1BQ13Q1IfMO2Q1|fMQ6AO2O2fXQ6BQ6CQ1BQ6DQ6EQ1BQ13Q1IfQO2Q1|fQQ6GO2O2f]Q6HQ6IQ1BQ6JQ6KQ1BQ13Q1IfUO2Q1|fUQ6MO2O2fbQ6NQ6OQ1BQ6PQ6QQ1BQ13Q1IfYO2Q1|fYQ6SO2O2fjQ6TQ6Up-0Q10Q10Q10Q1WQ1XO1Q1YQ1XO1Q1ZQ10Q1\f1Q1ZQ10Q4dQ10O1f3Q4eO4O4S6dQ1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ2SQ4zO4Q1sO7S6eQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ5AQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4iQ5BO7Q2NQ1cO1Q2OQ1aQ10O1Q1bQ1cQ1cQ1dQ5AQ6eO7O8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127pB012=p-0Q10Q10Q10Q1|f0Q2VO2Q2UQ1Bf5Q4pO2S6fQ1BQ5EQ1|f3Q2XO2O2pB1000pB1000pB1000pB1125pB1126pB1127pB112=f0Q6_Q3fp+01jO1p+01lf]fIfJfdO7pB2128pB012VpB012Wf1f0O2n2001000000121000000pB012XpB012Pf1f0O2n2001000000121000000pB012QpB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB012Cf1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB212LpB212MpB212NpB212YpB212ZpB212DO2S6gQ1BQ13Q1IQ1vQ10Q5WQ5mg020KS6hO2Q6aQ6bn0100000020000S6iO2Q1|Q6iQ3pO2O2ei2[1bn0112[01020101pB212[pB012If0O1Q13Q5kf8O2S6jQ5gQ1vQ1vQ1BQ13Q1IQ1vQ10Q5WQ5WQ1wQ6hO2S6kf0O2Q5nQ5on0100000020000S6lO2Q1|Q6lQ3pO2O2f0Q6gQ1BQ13Q1IQ1vQ10Q5WQ6kQ1wO2Q6aQ6bn0100000020000S6mO2Q1|Q6mQ3pO2O2eQ6gQ1BQ13Q1IQ1vQ10Q5WQ6kQ6hO2Q6aQ6bn0100000020000S6nO2Q1|Q6nQ3pO2O2en0112[01020101pB212[pB012If0O1n200212[00001021100011000i2\2b0pB212\pB212[pB012Jf0O1Q1|f4Q1IO2Q5aQ5bQ5cQ1vQ2\Q5eQ5fQ1BQ13Q1IQ1vQ10Q5WQ5WQ6hf1O2Q5gO2Q5hQ5in0100000020000S6oO2Q1|Q6oQ3pO2O2f1Q5lQ5gQ1vQ1vQ1BQ13Q1IQ1vQ10Q5WQ5WQ6hQ1wO2S6pf0O2Q5nQ5on0100000020000S6qO2Q1|Q6qQ3pO2O2f0Q6gQ1BQ13Q1IQ1vQ10Q5WQ6pQ1wO2Q6aQ6bn0100000020000S6rO2Q1|Q6rQ3pO2O2eQ6gQ1BQ13Q1IQ1vQ10Q5WQ6pQ6hO2Q6aQ6bn0100000020000S6sO2Q1|Q6sQ3pO2O2en0112[01020101pB212[pB012If0O1Q6jQ5gQ1vQ1vQ1BQ13Q1IQ1vQ10Q5WQ5WQ6hQ6hO2S6tf0O2Q5nQ5on0100000020000S6uO2Q1|Q6uQ3pO2O2f0Q6gQ1BQ13Q1IQ1vQ10Q5WQ6tQ1wO2Q6aQ6bn0100000020000S6vO2Q1|Q6vQ3pO2O2eQ6gQ1BQ13Q1IQ1vQ10Q5WQ6tQ6hO2Q6aQ6bn0100000020000S6wO2Q1|Q6wQ3pO2O2en0112[01020101pB212[pB012If0O1n200212[00001021100011000pB212\pB212[pB012Jf0O1n200212[00001021100011000pB212\pB212[Q3nQ10Q2fQ10Q1Lf}O1Q1IQ1Lf}O1p+01@Q5[O6S6xf1O3g020kQ10Q1Lf}O1Q1IQ1Lf}O1p+01@Q5[f1O7O6i2]2HipB012]pB012<S6yQ10Q5VQ1BQ13Q1IQ3nQ10Q1LQ2_Q2`Q2aQ2bQ2cQ2dQ2ef}Q6xO2Q1TQ15Q2hf}O1p+01@O2O1O2Q15Q1=f}O1p+01@O2S6zO2Q15Q2kf}O1p+01@O2O2S6{Q6zO2Q2pQ2qf~O1Q1Nf}O1f~p+01@O4S6|O2Q2pQ2qp+01@O1Q1Mf}O1p+01@p+01@O4S6}O2S6~O1f1O3S70O2Q1|Q70Q3pO2O2pB1000pB112<eQ10Q1BQ3mQ1|f0f~O2O2S71g022FS72Q2qp+01@O1Q1Mf}O1p+01@p+01@f1g023oS73Q1>Q10p+01@g024ZS74Q2qp+01@O1O1S75O3Q1>Q10p+01@Q5ZQ1Ip+01@O2S76O3g025:S77Q10Q10Q1>Q10O1Q10f0i2^1xpB012^Q1>Q10O1Q10Q10g025_Q1>Q10f1f0O3S78O1i2_1ypB012_pB012^S79p+01@p+01@Q1uQ10p+01@O2S7:Q75Q76g026=S7;g026bS7<Q10Q10Q10Q74Q74Q10f0pB012^Q10f0pB012^Q7<Q1uQ10Q74f0O1O2pB012^S7=Q2qp+01@O1Q76Q7;Q10Q7<Q10Q10Q2qQ10f0pB012^Q74Q10Q5ZQ1If0O2pB012^S7>g027AS7?p+01@p+01@Q7:O<O<O<Q5rQ1Ip+01@O2Q5uQ1BQ1|Q1Ip+01@O2Q1>Q10Q76p+01@O3O2Q1BQ13p+01@Q1IO2Q1>Q10Q76Q1IO3O2O2Q5ZQ1Ip+01AO2Q10Q1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ13Q1If7O2S7@Q1|f7p+01FO2Q1>Q10p+01Gf5O3f6Q13Q1If9O2S7AQ1|f:p+01IO2Q1BQ13Q1IQ52O2S7BQ53Q1>Q10p+01Kf9O3fCQ13Q1IQ3cQ3\p+01JO1O1O2S7CQ1|Q3cQ3\p+01KO1O1Q3YO2S7DQ1BQ13Q1IQ56O2S7EQ57Q1>Q10p+01Of=O3fIQ13Q1IQ3^Q3\p+01NO1O1O2S7FQ1|Q3^Q3\p+01OO1O1Q20O2S7GQ1BQ13Q1IQ3Wp+01PO1O2S7HQ59Q1>Q10p+01SfAO3fOQ13Q1IQ3Wp+01RO1O2S7IQ1|Q3Wp+01SO1Q3YO2S7JQ1BQ13Q1IQ3Up+01TO1O2S7KQ5;Q1>Q10p+01WfEO3fTQ13Q1IQ3Up+01VO1O2S7LQ1|Q3Up+01WO1Q20O2S7MQ1BQ13Q1IQ2hp+01XO1O2S7NQ5=Q1>Q10p+01[fIO3fYQ13Q1IQ2hp+01ZO1O2S7OQ1|Q2hp+01[O1Q20O2S7PQ1BQ13Q1IQ3Op+01\O1O2S7QQ5?Q1>Q10p+01_fMO3faQ13Q1IQ3Op+01^O1O2S7RQ1|Q3Op+01_O1Q1zO2S7Sp-0p-0p-0p-0Q10Q10Q10Q27Q1XQ28Q29Q10g027nS7TQ10g028WQ10g0298Q19O1O2S7UQ2BO3Q2CO3Q2DO2Q1WQ1XO1O3S7VQ1YQ1XO1Q6dQ1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ6WQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4iQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1mQ1pQ1hO4Q1sO7S7WO7Q2OQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ2LQ2KO4Q1sO7Q4jO7O7S7XQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4{Q5BO7S7YQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ2QQ6XO7Q2NQ1cO1Q1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ1pQ1mO4Q1sO7S7ZO8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012>pB012TpB012Up-0p-0p-0p-0Q10Q10Q10Q5uQ1Bf3Q78O2Q1BQ13f0Q1IO2f4O2O2S7[Q1Bf6Q5CO2S7\Q1BQ2Wf8O2Q1>Q10f3f4O3S7]pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112>pB112TpB112Uf0Q13p+01cQ1HO2Q13Q1IQ3fp+01aO1O2S7^Q1>Q10fQQ1IO3S7_Q1|Q1Ip+01cO2Q3fp+01aO1fQp+01cfRf[foO:pB2128pB012XpB012Pf1f0O2n2001000000121000000pB012QpB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB012Cf1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212LpB212MpB212NpB212YpB212ZpB212DO4Q1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ13Q1If5O2S7`Q1|f5p+01DO2S7aQ13p+01EQ1KQ10Q1Mp+01CO1O2S7bO2f4Q7@Q1|f8p+01GO2S7cQ1BQ13Q1IQ3cQ3\p+01FO1O1S7dO2S7eQ1|Q7dQ3YO2S7fQ13p+01IQ1KQ10Q1Mp+01GO1O2S7gO2fAQ7BQ1|Q3cQ3\p+01IO1O1Q3YO2S7hQ1BQ13Q1IQ3^Q3\p+01JO1O1S7iO2S7jQ1|Q7iQ20O2S7kQ13p+01MQ1KQ10Q1Mp+01KO1O2S7lO2fGQ7EQ1|Q3^Q3\p+01MO1O1Q20O2S7mQ1BQ13Q1IQ3Wp+01NO1O2S7nQ1|Q3Wp+01NO1Q3YO2S7oQ13p+01QQ1KQ10Q1Mp+01OO1O2S7pO2fMQ7HQ1|Q3Wp+01QO1Q3YO2S7qQ1BQ13Q1IQ3Up+01RO1O2S7rQ1|Q3Up+01RO1Q20O2S7sQ13p+01UQ1KQ10Q1Mp+01SO1O2S7tO2fRQ7KQ1|Q3Up+01UO1Q20O2S7uQ1BQ13Q1IQ2hp+01VO1O2S7vQ1|Q2hp+01VO1Q20O2S7wQ13p+01YQ1KQ10Q1Mp+01WO1O2S7xO2fWQ7NQ1|Q2hp+01YO1Q20O2S7yQ1BQ13Q1IQ3Op+01ZO1O2S7zQ1|Q3Op+01ZO1Q1zO2S7{Q13p+01]Q1KQ10Q1Mp+01[O1O2S7|O2f_Q7QQ1|Q3Op+01]O1Q1zO2S7}p-0Q10Q10Q10Q27Q1XQ28Q29Q10Q7TQ10Q7UQ2FO3Q2CO3S7~Q2DO2Q1WQ1XO1O3Q1YQ1XO1Q4fQ1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ7WQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4iQ4mO7Q2NQ1cO1Q1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ2LQ1mO4Q1sO7O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127pB012=S80p-0Q10Q10Q10Q78Q5DQ13f2f3O2pB1000pB1000pB1125pB1126pB1127pB112=S81f0Q13Q1IQ3fp+01_O1O2S82Q3fp+01_O1Q1KQ10Q1Mp+01_O1O2S83p+01ap+01UfYO6pB2128pB012PpB012Qf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB012CpB012Df1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212KpB212LpB212MpB212NQ10Q1BQ3mQ1|f0Q1KQ10Q1Mf~O1O2O2O2f6f1Q1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ7`Q1|f5Q1KQ10Q1Mp+01DO1O2O2Q1BQ13Q1If6O2S84Q1|f6p+01GO2O2f4Q7@Q1|f8Q7gO2Q1BQ13Q1If;O2S85Q1|f;p+01JO2Q1BQ13Q1If:O2S86Q1|f:p+01KO2O2f:Q13Q1If=O2S87Q1|f>p+01MO2Q1BQ13Q1IQ3cQ3\p+01LO1O1S88O2S89Q1|Q88Q3YO2S8:Q1BQ13Q1If>O2S8;Q1|f>p+01OO2O2fGQ13Q1IQ3cQ3\p+01NO1O1O2S8<Q1|Q3cQ3\p+01OO1O1Q3YO2S8=Q1BQ13Q1IQ3^Q3\p+01PO1O1S8>O2S8?Q1|Q8>Q20O2S8@Q1BQ5}Q1|fBp+01SO2O2fMQ13Q1IQ3^Q3\p+01RO1O1O2S8AQ1|Q3^Q3\p+01SO1O1Q20O2S8BQ1BQ13Q1IQ3Wp+01TO1O2S8CQ1|Q3Wp+01TO1Q3YO2S8DQ1BQ13Q1IfFO2S8EQ1|fFp+01WO2O2fSQ13Q1IQ3Wp+01VO1O2S8FQ1|Q3Wp+01WO1Q3YO2S8GQ1BQ13Q1IQ3Up+01XO1O2S8HQ1|Q3Up+01XO1Q20O2S8IQ1BQ13Q1IfJO2S8JQ1|fJp+01[O2O2fXQ13Q1IQ3Up+01ZO1O2S8KQ1|Q3Up+01[O1Q20O2S8LQ1BQ13Q1IQ2hp+01\O1O2S8MQ1|Q2hp+01\O1Q20O2S8NQ1BQ13Q1IfNO2S8OQ1|fNp+01_O2O2f]Q13Q1IQ2hp+01^O1O2S8PQ1|Q2hp+01_O1Q20O2S8QQ1BQ13Q1IQ3Op+01`O1O2S8RQ1|Q3Op+01`O1Q1zO2S8SQ1BQ13Q1IfRO2S8TQ1|fRp+01cO2O2feQ13Q1IQ3Op+01bO1O2S8UQ1|Q3Op+01cO1Q1zO2S8Vp-0Q10Q10Q10Q10Q2IQ1YQ1XO1Q1ZQ10Q1ZQ10Q4dQ10O1f2Q1]O4f1Q1ZQ10Q4dQ10O1f4Q4xO4S8WO4Q1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ2SQ1gQ10Q6YO2S8XO4Q1sO7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ5AQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q8XQ1pQ1mO4Q1sO7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ4jQ5BO7Q2NQ1cO1Q2OQ1aQ10O1Q1bQ1cQ1cQ1dQ5AQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ2SQ1mO4Q1sO7O7O8S8YO8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127pB012OpB012=p-0Q10Q10Q10Q10Q1|f0f2O2S8ZQ2UQ1>Q10f4f3O3Q1Bf7Q13f6Q1@O2O2Q1BQ5`Q1|f4f5O2O2pB1000S8[pB1000pB1000pB1000pB1125pB1126pB1127pB112OpB112=S8\f0Q13Q1IQ3fp+01eO1O2S8]Q3fp+01eO1Q1KQ10Q1Mp+01eO1O2p+01gfVfMfNp+01[f_O9pB2128pB012WpB012Xf1f0O2n2001000000121000000pB012PpB012Qf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB012CpB012Df1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212KpB212LpB212MpB212NO2i2`2HjpB012`i2a1jpB012aQ1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ7`Q7aQ1BQ84Q1|f6Q7bO2O2f4Q7@Q7cQ1BQ7eQ7fQ1BQ86Q1|f:Q7gO2O2fAQ7BQ7hQ1BQ7jQ7kQ1BQ8;Q1|f>Q7lO2O2fGQ7EQ7mQ1BQ7nQ7oQ1BQ5}Q1|fBQ7pO2O2fMQ7HQ7qQ1BQ7rQ7sQ1BQ8EQ1|fFQ7tO2O2fRQ7KQ7uQ1BQ7vQ7wQ1BQ8JQ1|fJQ7xO2O2fWQ7NQ7yQ1BQ7zQ7{Q1BQ8OQ1|fNQ7|O2O2f_Q7QQ7}p-0Q10Q10Q10Q10Q27Q1XQ28Q29Q10Q2EQ7~O3Q2DO2Q1WQ1XO1O3S8^Q1YQ1XO1Q1ZQ10Q1ZQ10Q1]f2Q4dQ10O1O4f1Q8WO4Q1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ2SQ1gQ10Q1:O2S8_O4Q1sO7Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ5AQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1mQ1pQ8_O4Q1sO7Q2NQ1cO1Q8YO8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127pB012OpB012=p-0Q10Q10Q10Q10Q8ZQ2UQ7]Q8[pB1000pB1000pB1000pB1125pB1126pB1127pB112OpB112=S8`f0Q82Q3fp+01_O1p+01aQ83fRfIfJp+01UfYO9pB2128pB012PpB012Qf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB012CpB012Df1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212KpB212LpB212MpB212NO9pB012]pB012<S8aQ10Q71Q1BQ13Q1IQ3nQ10Q1MQ6~O1f1O3S8bO2Q1|Q8bQ1QO2O2pB1000pB112<eQ10Q1BQ3mQ1|f0f}O2O2S8cQ72Q2qf~O1Q1Nf}O1f~p+01@f1Q73Q1>Q10f~Q74Q2qf~O1O1S8dO3Q1>Q10f~Q5ZQ1If~O2S8eO3Q77Q10Q10Q1>Q10O1Q10f0pB012^Q1>Q10O1Q79f~f~Q1uQ10f~O2S8fQ8dQ8eQ7;Q7<Q10Q10Q10Q74Q74Q10f0pB012^Q10f0pB012^Q7=Q2qf~O1Q8eQ7;Q10Q7<Q10Q10Q2qQ10f0pB012^Q74Q7>Q7?f~f~Q8fO<O<O<Q5rQ1If~O2Q5uQ1BQ1|Q1If~O2Q1>Q10Q8ef~O3O2Q1BQ13f~Q1IO2Q1>Q10Q8eQ1IO3O2O2Q76Q10Q1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ7@Q1|f7p+01EO2Q1>Q10p+01Ff5O3f6Q7AQ1|f:p+01HO2Q1BQ7BQ53Q1>Q10p+01Jf9O3fCQ7CQ7DQ1BQ7EQ57Q1>Q10p+01Nf=O3fIQ7FQ7GQ1BQ7HQ59Q1>Q10p+01RfAO3fOQ7IQ7JQ1BQ7KQ5;Q1>Q10p+01VfEO3fTQ7LQ7MQ1BQ7NQ5=Q1>Q10p+01ZfIO3fYQ7OQ7PQ1BQ7QQ5?Q1>Q10p+01^fMO3faQ7RQ7Sp-0p-0p-0p-0Q10Q10Q10Q7VQ1YQ1XO1Q6dQ1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ7XQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ7YQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1jQ10Q16Q19O1O2Q2LQ1hO4Q1sO7Q6XO7Q2NQ1cO1Q7ZO8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127pB012=pB012>pB012TpB012Up-0p-0p-0p-0Q10Q10Q10Q7[Q7\Q1BQ13Q16Q19O1f2O2f8O2Q7]pB1000pB1000pB1000pB1125pB1126pB1127pB112=pB112>pB112TpB112Uf0Q13p+01bQ1QO2Q7^Q7_Q1|Q1Ip+01bO2Q3fp+01aO1fQp+01bfRf[fiO:pB2128pB012XpB012Pf1f0O2n2001000000121000000pB012QpB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB012Cf1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212LpB212MpB212NpB212YpB212ZpB212DO4Q1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ7`Q1|f5p+01CO2S8gQ13p+01DQ1KQ10Q1Np+01CO1O2S8hO2f4Q7@Q1|f8p+01FO2S8iQ1BQ7eQ7fQ13p+01HQ1KQ10Q1Np+01GO1O2S8jO2fAQ7BQ7hQ1BQ7jQ7kQ13p+01LQ1KQ10Q1Np+01KO1O2S8kO2fGQ7EQ7mQ1BQ7nQ7oQ13p+01PQ1KQ10Q1Np+01OO1O2S8lO2fMQ7HQ7qQ1BQ7rQ7sQ13p+01TQ1KQ10Q1Np+01SO1O2S8mO2fRQ7KQ7uQ1BQ7vQ7wQ13p+01XQ1KQ10Q1Np+01WO1O2S8nO2fWQ7NQ7yQ1BQ7zQ7{Q13p+01\Q1KQ10Q1Np+01[O1O2S8oO2f_Q7QQ7}Q80Q81f0Q82Q3fp+01_O1Q1KQ10Q1Np+01_O1O2S8pp+01`p+01TfYO6pB2128pB012PpB012Qf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB012CpB012Df1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212KpB212LpB212MpB212NQ10Q1BQ3mQ1|f0Q1KQ10Q1Nf~O1O2O2O2f5f1Q1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ7`Q1|f5Q1KQ10Q1Np+01DO1O2O2Q1BQ84Q1|f6p+01FO2O2f4Q7@Q1|f8Q8jO2Q1BQ85Q1|f;p+01IO2Q1BQ86Q1|f:p+01JO2O2f:Q87Q1|f>p+01LO2Q1BQ89Q8:Q1BQ8;Q1|f>p+01NO2O2fGQ8<Q8=Q1BQ8?Q8@Q1BQ5}Q1|fBp+01RO2O2fMQ8AQ8BQ1BQ8CQ8DQ1BQ8EQ1|fFp+01VO2O2fSQ8FQ8GQ1BQ8HQ8IQ1BQ8JQ1|fJp+01ZO2O2fXQ8KQ8LQ1BQ8MQ8NQ1BQ8OQ1|fNp+01^O2O2f]Q8PQ8QQ1BQ8RQ8SQ1BQ8TQ1|fRp+01bO2O2feQ8UQ8Vp-0Q10Q10Q10Q10Q2IQ1YQ1XO1Q1ZQ10Q1ZQ10Q4dQ10O1f2Q1ZQ10Q1]f4Q4dQ10O1O4O4f1Q8WO4S8qQ1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ2SQ1gQ10Q17Q4kO1O2S8rO4Q1sO7S8sQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ5AQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q8rQ1pQ1mO4Q1sO7Q2NQ1cO1Q8YO8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127pB012OpB012=Q8\f0Q8]Q3fp+01eO1Q1KQ10Q1Np+01eO1O2p+01ffVfMfNp+01Zf_O9pB2128pB012WpB012Xf1f0O2n2001000000121000000pB012PpB012Qf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB012CpB012Df1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212KpB212LpB212MpB212NO2pB012`pB012aQ1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ7`Q8gQ1BQ84Q1|f6Q8hO2O2f4Q7@Q8iQ1BQ7eQ7fQ1BQ86Q1|f:Q8jO2O2fAQ7BQ7hQ1BQ7jQ7kQ1BQ8;Q1|f>Q8kO2O2fGQ7EQ7mQ1BQ7nQ7oQ1BQ5}Q1|fBQ8lO2O2fMQ7HQ7qQ1BQ7rQ7sQ1BQ8EQ1|fFQ8mO2O2fRQ7KQ7uQ1BQ7vQ7wQ1BQ8JQ1|fJQ8nO2O2fWQ7NQ7yQ1BQ7zQ7{Q1BQ8OQ1|fNQ8oO2O2f_Q7QQ7}p-0Q10Q10Q10Q10Q8^Q1YQ1XO1Q8qQ1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ8sQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ5AQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1mQ1pQ8rO4Q1sO7Q2NQ1cO1Q8YO8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127pB012OpB012=Q8`f0Q82Q3fp+01_O1p+01`Q8pfRfIfJp+01TfYO9pB2128pB012PpB012Qf1f0O2n2001000000121000000pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB012CpB012Df1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212KpB212LpB212MpB212NO9pB012]pB012<S8tQ10Q8cQ1BQ13Q1IQ3nQ10Q1NQ6~O1f1O3S8uO2Q1|Q8uQ1QO2O2pB1000pB112<ef0Q10Q1BQ3mQ1|f0Q1KQ10Q3aQ5SO1O2O2O2Q1BQ13Q1IQ3nQ10Q3aQ3\Q6~O1O1f1O3S8vO2Q1|Q8vQ3pO2O2pB1000pB112<eOOi2b6wf_ib0pB012bi2c6wf_hb0pB012ci2d6wf_pb0pB012di2e6wf_wb0pB012ei2f6wf_ad4pB012fi2g6wf_ad3pB012gi2h8wf_wrap0pB012hi2i6wf_ti0pB012ii2j9wf_inlen0pB012ji2k6wf_ai0pB012ki2l6wf_ni0pB012li2m6wf_hw0pB012mi2n6wf_ih0pB012ni2o6wf_ms0pB012oi2p6wf_sl0pB012pi2q8wf_look0pB012qi2r7wf_ins0pB012ri2s:wf_hshift0pB012si2t9wf_hmask0pB012ti2u6wf_hl0pB012ui2v7wf_hsr0pB012vi2w6wf_hs0pB012wi2x9wf_wmask0pB012xi2y6wf_pl0pB012yi2z7wf_wsz0pB012zi2{6wf_wl0pB012{i2|7wf_wsr0pB012|i2}6wf_ws0pB012}fKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OLi2~5wf_wsi306wf_wsri315wf_wli326wf_wszi335wf_pli348wf_wmaski355wf_hsi366wf_hsri375wf_hli388wf_hmaski399wf_hshifti3:6wf_insi3;7wf_looki3<5wf_sli3=5wf_msi3>5wf_ihi3?5wf_hwi3@5wf_nii3A5wf_aii3B8wf_inleni3C5wf_tii3D7wf_wrapi3E6wf_ad1i3F6wf_ad2i3G5wf_wbi3H5wf_pbi3I5wf_hbi3J5wf_ibn300010000101L112~13013113213313413513613713813913:13;13<13=13>13?13@13A13B13C13D13E13F13G13H13I13JQ38Q3=Q3@Q38Q1>g029VS8wQ3aQ3\fCO1O1S8xQ8xO3Q1BQ1>Q10Q3ffCO1Q3ffCO1O3S8yQ1BQ1>Q10Q1PfCO1Q1PfCO1O3S8zQ1>Q10Q1OfCO1Q1OfCO1O3S8{O2S8|O2Q1uQ8wQ8xO2Q38Q8yQ8|Q1uQ10Q3ffCO1O2Q38Q8zQ8{Q1uQ10Q1PfCO1O2Q1uQ10Q1OfCO1O2O4O4O4S8}Q1BQ1>Q8wQ3aQ3\Q3<O1O1Q8xO3Q1BQ1>Q10Q3fQ3<O1Q3ffCO1O3Q1BQ1>Q10Q1PQ3<O1Q1PfCO1O3Q1>Q10Q1OQ3<O1Q1OfCO1O3O2O2O2eQ3=eQ38Q3>Q3?Q1uQ10Q1AfCO1O2Q1uQ10Q2jO2O4S8~O4O4Q2gf4O6Q1OfCO1f7O6Q1PfCO1f6O6Q1BQ12fEfDQ2_Q2`Q2nQ2pQ2qQ1OQ2nO1S90O1Q1NQ2nO1Q90Q1PQ2nO1S91O4O2Q2pQ2qQ91O1Q1MQ2nO1Q91Q91O4O2S92O3Q1BQ2ufCQ92O2Q1BQ1>Q10Q1AQ2nO1Q1AfCO1O3Q1>Q10Q1=Q2nO1Q2jO3O2O2O2ei3K2LtpB013Kf0O1Q13Q1JfBO1Q2vO2Q1RQ10fEQ10Q1BQ12fFfEQ2_Q2`Q2zQ2|O2Q2}O2S93O3Q1BQ2ufDQ93O2Q30O2O2pB0121Q1RQ10fDQ10Q1BQ12fFfEQ2_Q2`Q2zQ31O2Q32O2S94O3Q1BQ2ufDQ94O2Q30O2O2pB0121Q1RQ10Q34Q10Q1BQ12fFfEQ2_Q2`Q35Q36O2Q32O2S95O3Q1BQ2ufDQ95O2Q30O2O2pB0121Q38Q12fEfDQ2_Q2`Q39Q3:O2Q3;O2S96O3Q1BQ2ufCQ96O2S97Q3@O2Q12fEfDfCQ12fFfEQ2_Q2`Q3AQ36O2Q32O2O3fAQ3BQ3CQ3DQ3FQ3GQ3IQ3JQ3KQ3LQ3NQ3PQ3QQ3RQ3SQ3TQ3VQ3ZQ3]Q3`Q3bQ3eQ3gQ3jQ3lQ3qQ3tQ3vQ3xQ3yf}f|Q2_Q2`Q40Q41O2Q42O2S98fnQ1>Q10Q1PQ98O1f}O3eQ44Q46Q1>Q10Q1KQ10Q1LQ98O1O2Q47O3efHQ1>Q10Q3EQ98O1Q47O3eQ49Q1>Q10Q1KQ10Q1MQ98O1O2f}O3efFQ1>Q10Q3HQ98O1Q4:O3efoQ1>Q10Q1OQ98O1f|O3eQ4;Q4<Q1>Q10Q1KQ10Q1NQ98O1O2f|O3efBQ1>Q10Q3MQ98O1Q4=O3efAQ1BQ13Q1IQ3OQ98O1S99O2Q1|Q99Q1zO2O2eQ1{Q21Q25Q26Q4?Q4@Q4AQ4BQ1BQ4DQ4EQ1BQ13Q1IQ1Jp+01AO1O2Q13Q1Jp+01AO1Q4FO2O2f;Q4GQ4HQ1BQ4JQ4KQ1BQ13Q1IQ1Jp+01EO1O2Q13Q1Jp+01EO1Q4LO2O2fAQ4MQ4NQ1BQ4OQ4PQ1BQ13Q1IQ1Jp+01IO1O2Q13Q1Jp+01IO1Q4QO2O2fGQ4RQ4SQ1BQ4TQ4UQ1BQ13Q1IQ1Jp+01MO1O2Q13Q1Jp+01MO1Q4VO2O2fLQ4WQ4XQ1BQ4YQ4ZQ1BQ13Q1IQ1Jp+01QO1O2Q13Q1Jp+01QO1Q4[O2O2fQQ4\Q4]Q1BQ4^Q4_Q1BQ13Q1IQ1Jp+01UO1O2Q13Q1Jp+01UO1Q4`O2O2fYQ4aQ4bp-0p-0Q10Q10Q10Q10Q1WQ1XO1Q1YQ1XO1Q4yQ1_Q10O1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ1`Q1aQ10O1Q1bQ1cQ1cQ1dQ1eQ10Q1hQ2LQ1fQ10Q1mQ1nO3O4Q1sO7S9:Q2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ4nQ2NQ1cO1Q2JQ1aQ10O1Q1bQ1cQ1cQ1dQ2OQ1aQ10O1Q1bQ1cQ1cQ1dQ5AQ4{O7Q2NQ1cO1Q2OQ1aQ10O1Q1bQ1cQ1cQ1dQ5AQ9:O7O8O8O8Q1tQ1xpB2122pB2123pB2124pB0125pB0126pB0127pB012OpB012=pB012>p-0p-0Q10Q10Q10Q10Q13f0Q15f1f2O2O2Q6fQ1BQ13Q1If2O2f7O2Q1BQ5EQ13f3Q15f4f5O2O2O2pB1000pB1000pB1000pB1125pB1126pB1127pB112OpB112=pB112>f0Q13Q1Jp+01YO1Q1=p+01YO1O2Q4rQ3fp+01YO1p+01[Q1=p+01YO1Q1Jp+01YO1p+01FfSf]O9pB2128pB012?pB012@f1f0O2n2001000000121000000pB012ApB012Bf1f0O2n2001000000121000000pB012CpB012Df1f0O2n2001000000121000000pB012EpB012Ff1f0O2n2001000000121000000pB012GpB012Hf1f0O2n2001000000121000000pB012IpB012Jf1f0O2n2001000000121000000pB212KpB212LpB212MpB212NQ1BQ13Q1IQ1JQ98O1S9;O2Q13Q9;Q1=Q98O1S9<O2O2eftQ13Q1IQ1AQ98O1S9=O2eQ4|Q13Q14Q9<Q9=O2Q47O2eQ5FQ1BQ13Q1IQ2hQ98O1S9>O2Q1|Q9>Q20O2O2ef<Q1BQ13Q1IQ3UQ98O1S9?O2Q1|Q9?Q20O2O2ef;Q1BQ13Q1IQ3WQ98O1S9@O2Q1|Q9@Q3YO2O2ef:Q13Q1IQ3[Q3\Q98O1S9AO1S9BO2ef9Q1BQ13Q1IQ3^Q9AO1S9CO2Q1|Q9CQ20O2O2ef8Q13Q14Q9BQ9CO2Q1KQ10Q3aQ9AO1O2O2ef7Q1BQ13Q1IQ3cQ9AO1S9DO2Q1|Q9DQ3YO2O2ef6Q1BQ13Q1IQ3fQ98O1S9EO2Q13Q9EQ1@O2O2ef5Q1>Q10Q9EQ16Q19O1O3Q1BQ13Q1IQ3hQ3\Q2_Q2`Q5PQ5QO2Q5RO2O1S9FO1S9GO2Q1|Q9GQ3YO2O2S9HpB1000ef4Q1>Q10Q9EQ1@O3Q9HpB1000eQ6yQ10Q5VQ1BQ13Q1IQ3nQ10Q1LQ2_Q2`Q6{Q6|O2Q6}O2S9IO1f1O3S9JO2Q1|Q9JQ3pO2O2pB1000pB112<eQ8aQ10Q71Q1BQ13Q1IQ3nQ10Q1MQ9IO1f1O3S9KO2Q1|Q9KQ1QO2O2pB1000pB112<eQ8tQ10Q8cQ1BQ13Q1IQ3nQ10Q1NQ9IO1f1O3S9LO2Q1|Q9LQ1QO2O2pB1000pB112<ef0Q10Q1BQ3mQ1|f0Q1KQ10Q3aQ9FO1O2O2O2Q1BQ13Q1IQ3nQ10Q3aQ3\Q9IO1O1f1O3S9MO2Q1|Q9MQ3pO2O2pB1000pB112<eOOpB012bpB012cpB012dpB012epB012fpB012gpB012hpB012ipB012jpB012kpB012lpB012mpB012npB012opB012ppB012qpB012rpB012spB012tpB012upB012vpB012wpB012xpB012ypB012zpB012{pB012|pB012}fKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OLn300010000101L112~13013113213313413513613713813913:13;13<13=13>13?13@13A13B13C13D13E13F13G13H13I13JQ38Q97Q3@Q8}Q1BQ1>Q8wQ3aQ3\Q96O1O1Q8xO3Q1BQ1>Q10Q3fQ96O1Q3ffCO1O3Q1BQ1>Q10Q1PQ96O1Q1PfCO1O3Q1>Q10Q1OQ96O1Q1OfCO1O3O2O2O2eQ97eQ8~O4O4Q2gf4O6Q1OfCO1f7O6Q1PfCO1f6O6Q1BQ12fEfDQ2_Q2`Q2mQ2pQ2qQ1OQ2mO1S9NO1Q1NQ2mO1Q9NQ1PQ2mO1S9OO4O2Q2pQ2qQ9OO1Q1MQ2mO1Q9OQ9OO4O2S9PO3Q1BQ2ufCQ9PO2Q1BQ1>Q10Q1AQ2mO1Q1AfCO1O3Q1>Q10Q1=Q2mO1Q2jO3O2O2O2ei3L2GepB013Lf0O1n200212[00001021100011000pB212\pB212[Q1BQ12fAf@Q2_Q2`Q1vQ11Q2]Q1=Q2bQ2cQ2dQ2ef?Q2fQ10Q1Lf?O1Q1IQ1Lf?O1fAQ1TQ15fAf>O2O1O6O2S9QQ1TQ15Q2hQ9QO1fAO2O1O2S9RQ15Q1=Q9RO1fAO2O2S9SQ15Q2kQ9SO1fAO2O2S9TO1S9UQ1JQ9TO1O2Q2aQ9TQ9UO2Q9Tn0100000020101S9VQ2pQ2qQ1OQ9VO1S9WO1Q1NQ9VO1Q9WQ1PQ9VO1S9XO4O2S9YQ2pQ2qQ9XO1Q1MQ9YO1Q9XQ9XO4O2S9ZO3Q1BQ2uf?Q9ZO2Q1BQ1>Q10Q1AQ9ZO1Q1Af?O1O3Q1>Q10Q1=Q9ZO1Q2[O3O2O2O2eQ1BQ12fAf@g02:hf?fAf>O3S9[O3Q1BQ2uf?Q9[O2Q1BQ1>Q10Q1AQ9[O1Q1Af?O1O3Q1>Q10Q1=Q9[O1Q2[O3O2O2O2ei3M2HnpB213Mi3N3LhspB213Ni3O3VwspB213Oi3P3VhspB213Pi3Q3VhlpB213Qi3R3VplpB213Ri3S3VwlpB213Si3T4VinspB213Ti3U5VlookpB213Ui3V3VslpB213Vi3W3LwspB213Wi3X5HmorepB013Xi3Y3HslpB013Yi3Z2HWpB013ZpB0120i3[1spB013[i3\2hspB013\i3]2wspB013]o").
Qed.

Lemma read_buf_wf : forall ws hs s off more,
  fw_wf ws hs s -> off = ds_strstart s + ds_lookahead s -> 0 <= more -> off + more <= 2 * ws ->
  let r := read_buf s (RB_window off) more in
  fw_wf ws hs (fst r) /\ fw_const s (fst r)
  /\ ds_lookahead (fst r) = ds_lookahead s /\ ds_strstart (fst r) = ds_strstart s /\ ds_insert (fst r) = ds_insert s
  /\ ds_hash_shift (fst r) = ds_hash_shift s /\ ds_hash_mask (fst r) = ds_hash_mask s /\ ds_w_mask (fst r) = ds_w_mask s
  /\ ds_ins_h (fst r) = ds_ins_h s
  /\ 0 <= snd r <= more /\ (cs_avail_in (ds_strm s) <> 0 -> 0 < more -> 0 < snd r)
  /\ cs_avail_in (ds_strm (fst r)) = cs_avail_in (ds_strm s) - snd r.
Proof.
  intros ws hs s off more HW Hoff Hmore Hom r. subst r.
  pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_ai _ _ _ HW) as Vai. pose proof (wf_ni _ _ _ HW) as Vni.
  pose proof (wf_inlen _ _ _ HW) as Vil. pose proof (wf_wl _ _ _ HW) as Vwl.
  unfold read_buf. cbv beta iota zeta.
  set (ai := cs_avail_in (ds_strm s)). set (len := if more <? ai then more else ai).
  assert (Hlen : 0 <= len <= ai /\ len <= more /\ (ai <> 0 -> 0 < more -> 0 < len))
    by (subst len ai; destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
  destruct (Z.eqb_spec len 0) as [L0|L0].
  { cbn [fst snd]. split; [exact HW|]. unfold fw_const. repeat split; try reflexivity; lia. }
  cbn [fst snd].
  assert (Hbytes : forall b, In b (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len) -> 0 <= b < 256).
  { intros b Hb. eapply arr_slice_In; [|exact Hb]. intros i Hi. apply (wf_ib _ _ _ HW). subst ai. lia. }
  pose proof (wf_wrap _ _ _ HW) as Vwrap. dsred.
  destruct (Z.eqb_spec (ds_wrap s) 1) as [W1|W1]; [|destruct (Z.eqb_spec (ds_wrap s) 2) as [W2|W2]]; dsred.
  all: split; [| unfold fw_const; dsred; repeat split; try reflexivity; subst ai; lia].
  all: destruct HW; constructor; dsred; try assumption; try (subst ai; lia).
  all: try (rewrite arr_len_upd; assumption).
  all: try (pose proof (wrap64_range (cs_total_in (ds_strm s) + len)); lia).
  all: try (intros i Hi; rewrite (arr_get_upd _ _ _ _ 0);
            destruct (_ && _) eqn:E; [|apply wf_wb0; exact Hi];
            apply Hbytes; apply nth_In; apply Bool.andb_true_iff in E as [E _]; apply Bool.andb_true_iff in E as [E1 E2];
            apply Z.leb_le in E1; apply Z.ltb_lt in E2; unfold zlength in E2; lia).
  - intros _. apply adler32_upd_range. exact Hbytes.
  - intros _. pose proof (crc32_upd_range (cs_adler (ds_strm s)) _ Hbytes). lia.
Qed.

Lemma fill_window_insert_wf : forall n ws hs s str,
  ds_insert s = Z.of_nat n ->
  fw_wf ws hs s -> 0 <= str -> ds_insert s = ds_strstart s - str ->
  (ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s) ->
  let s' := fill_window_insert (Z.to_nat (ds_insert s)) s str in
  fw_wf ws hs s' /\ fw_const s s' /\ ds_lookahead s' = ds_lookahead s /\ ds_strstart s' = ds_strstart s
  /\ cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s).
Proof.
  induction n as [|n IH]; intros ws hs s str Hn HW Hstr Hins Hbig s'; subst s'.
  - rewrite Hn. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert].
    split; [exact HW|]. unfold fw_const. repeat split; reflexivity.
  - rewrite (fill_window_insert_step (ds_insert s) s str) by lia.
    replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb]. cbv zeta. dsred.
    pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_sl _ _ _ HW) as Vsl.
    pose proof (wf_look _ _ _ HW) as Vlook. pose proof (wf_hmask _ _ _ HW) as Vhm. pose proof (wf_wmask _ _ _ HW) as Vwm.
    pose proof (wf_wl _ _ _ HW) as Vwl. pose proof (wf_pl _ _ _ HW) as Vpl. pose proof (wf_hl _ _ _ HW) as Vhl.
    set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))).
    pose proof (update_hash_range s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) ltac:(lia)) as Hh.
    fold h in Hh.
    assert (Hy : 0 <= Z.land str (ds_w_mask s) <= ds_w_mask s) by (apply land_mask_range; lia).
    set (s4 := set_insert (set_head (set_prev (set_ins_h s h) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)))
                          (arr_set (ds_head s) h (wrap16 str))) (ds_insert s - 1)).
    assert (HW4 : fw_wf ws hs s4).
    { subst s4. destruct HW; constructor; dsred; try assumption; try lia.
      - rewrite arr_len_set. assumption.
      - rewrite arr_len_set. assumption.
      - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wf_hb0; lia | apply wf_pb0; exact Hi].
      - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | apply wf_hb0; exact Hi]. }
    change (set_insert (set_head (set_prev (set_ins_h s h) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)))
                          (arr_set (ds_head s) h (wrap16 str))) (ds_insert s - 1)) with s4.
    unfold MIN_MATCH. destruct (Z.ltb_spec (ds_lookahead s + (ds_insert s - 1)) 3) as [Brk|Cont].
    + split; [exact HW4|]. subst s4. unfold fw_const. dsred. repeat split; reflexivity.
    + assert (Hn4 : ds_insert s4 = Z.of_nat n) by (subst s4; dsred; lia).
      replace (Z.to_nat (ds_insert s - 1)) with (Z.to_nat (ds_insert s4)) by (rewrite Hn4; lia).
      destruct (IH ws hs s4 (str + 1) Hn4 HW4 ltac:(lia) ltac:(subst s4; dsred; lia) ltac:(subst s4; dsred; lia))
        as (HW' & HC' & HL' & HS' & HA').
      split; [exact HW'|]. revert HC' HL' HS' HA'. subst s4. unfold fw_const. dsred. tauto.
Qed.

Lemma fw_insert_wf : forall ws hs s,
  fw_wf ws hs s ->
  fw_wf ws hs (fw_insert s) /\ fw_const s (fw_insert s)
  /\ ds_lookahead (fw_insert s) = ds_lookahead s /\ ds_strstart (fw_insert s) = ds_strstart s
  /\ cs_avail_in (ds_strm (fw_insert s)) = cs_avail_in (ds_strm s).
Proof.
  intros ws hs s HW. unfold fw_insert, MIN_MATCH.
  destruct (Z.leb_spec 3 (ds_lookahead s + ds_insert s)) as [Big|Small].
  2: { split; [exact HW|]. unfold fw_const. repeat split; reflexivity. }
  cbv zeta.
  pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_sl _ _ _ HW) as Vsl.
  pose proof (wf_look _ _ _ HW) as Vlook. pose proof (wf_hmask _ _ _ HW) as Vhm. pose proof (wf_ins _ _ _ HW) as Vins.
  set (str := ds_strstart s - ds_insert s).
  set (s1 := set_ins_h s (arr_get (ds_window s) str)).
  set (s2 := set_ins_h s1 (update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (str + 1)))).
  pose proof (wf_wb _ _ _ HW str ltac:(lia)) as Hb0.
  pose proof (update_hash_range s1 (ds_ins_h s1) (arr_get (ds_window s1) (str + 1)) ltac:(subst s1; dsred; lia)) as Hh1.
  assert (HW2 : fw_wf ws hs s2).
  { subst s2 s1. destruct HW; constructor; dsred; try assumption. revert Hh1. dsred. lia. }
  destruct (fill_window_insert_wf (Z.to_nat (ds_insert s)) ws hs s2 str ltac:(subst s2 s1; dsred; lia) HW2 ltac:(lia)
              ltac:(subst s2 s1; dsred; lia) ltac:(subst s2 s1; dsred; lia)) as (HW' & HC' & HL' & HS' & HA').
  replace (Z.to_nat (ds_insert s2)) with (Z.to_nat (ds_insert s)) in * by (subst s2 s1; dsred; reflexivity).
  split; [exact HW'|]. revert HC' HL' HS' HA'. subst s2 s1. unfold fw_const. dsred. tauto.
Qed.


Lemma fill_window_body_wf : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
  let '(s', brk) := fill_window_body s ws in
  fw_wf ws hs s' /\ fw_const s s'
  /\ (brk = false -> ds_lookahead s < ds_lookahead s' /\ ds_lookahead s' <= 2 * ws).
Proof.
  intros ws hs s HW Hlook. rewrite fill_window_body_eq.
  pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = 2 * ws - ds_lookahead s - ds_strstart s).
  { unfold fw_more. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - 
    destruct (fw_slide_wf ws hs s (fw_more s) HW ltac:(lia) Hmore) as (HW1 & HC1 & HL1 & HS1).
    set (s1 := fw_slide s ws (fw_more s)) in *.
    assert (Hm1 : wrap32 (fw_more s + ws) = 3 * ws - ds_lookahead s - ds_strstart s).
    { rewrite Hmore. rewrite wrap32_id by lia. lia. }
    rewrite Hm1.
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A0|A0].
    + split; [exact HW1|]. split; [exact HC1|]. intros; discriminate.
    + destruct (read_buf_wf ws hs s1 (ds_strstart s1 + ds_lookahead s1) (3 * ws - ds_lookahead s - ds_strstart s) HW1 eq_refl
                  ltac:(lia) ltac:(lia)) as (HW2 & HC2 & HL2 & HS2 & _ & _ & _ & _ & _ & Hn & Hpos & _).
      destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) (3 * ws - ds_lookahead s - ds_strstart s)) as [s2 n].
      cbn [fst snd] in *.
      pose proof (wf_sl _ _ _ HW2) as Vsl2.
      destruct (fw_insert_wf ws hs (set_lookahead s2 (ds_lookahead s2 + n)) ltac:(destruct HW2; constructor; dsred; try assumption; lia))
        as (HW3 & HC3 & HL3 & HS3 & _).
      split; [exact HW3|].
      split; [revert HC1 HC2 HC3; unfold fw_const; dsred; intuition congruence|].
      intros _. rewrite HL3. dsred. specialize (Hpos A0 ltac:(lia)). lia.
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + split; [exact HW|]. split; [unfold fw_const; repeat split; reflexivity|]. intros; discriminate.
    + destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) (fw_more s) HW eq_refl ltac:(lia) ltac:(lia))
        as (HW2 & HC2 & HL2 & HS2 & _ & _ & _ & _ & _ & Hn & Hpos & _).
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
      cbn [fst snd] in *.
      pose proof (wf_sl _ _ _ HW2) as Vsl2.
      destruct (fw_insert_wf ws hs (set_lookahead s2 (ds_lookahead s2 + n)) ltac:(destruct HW2; constructor; dsred; try assumption; lia))
        as (HW3 & HC3 & HL3 & HS3 & _).
      split; [exact HW3|].
      split; [revert HC2 HC3; unfold fw_const; dsred; intuition congruence|].
      intros _. rewrite HL3. dsred. specialize (Hpos A0 ltac:(lia)). lia.
Qed.
