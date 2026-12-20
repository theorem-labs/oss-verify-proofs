(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflProgress.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 6 of its 777 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSlow6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored7.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeF.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeL2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL2.RefDeflSafeL0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeL5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL5.RefDeflSafeL3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeI6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflSafeL4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeE1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflProgress () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_pendingC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBitsCflush_pending_shapeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees8bi_flushC56Stdlib6ZArith6BinInt1Z3minI47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic2ex00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm00I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz=flush_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_pending_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;set_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_strmC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7zlengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_out_revI47Corelib4Init5Logic2or00C47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_outI47Corelib4Init9Datatypes4list00C46Stdlib5Lists4List:rev_appendC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface9arr_sliceC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBitsCbi_flush_pending_leC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z8min_specC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega=RingMicromega3Op201K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega3Op205K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_statusC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCds_pending_buf_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_gzheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_gzindexC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_methodC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_last_flushC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_ins_hC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_hash_shiftC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_match_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_prev_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateBds_match_availableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_prev_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCds_max_chain_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateAds_max_lazy_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_good_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_nice_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_bl_tree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_l_max_codeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_d_max_codeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_bl_max_codeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bl_countC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_heap_maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_depthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_self_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_window_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_prev_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_head_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateBds_pending_buf_blk".

Module RefCompress2Spec.


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition DEFLATE_PROGRESS : Prop :=
  forall (s : deflate_state) (zc : ZCall) (flush : Z),
    INV s -> dreach s -> dcall_wf zc ->
    (flush = Z_FINISH \/ (flush = Z_NO_FLUSH /\ 0 < zlength (zc_input zc))) ->
    zr_rc (snd (deflate_m s zc flush)) = Z_OK ->
    0 < zr_consumed (snd (deflate_m s zc flush)) + zlength (zr_output (snd (deflate_m s zc flush))).
End RefCompress2Spec.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflProgress.RefCompress2Spec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Definition HF (flush : Z) (s : deflate_state) : Prop :=
  flush = Z_FINISH \/ (flush = Z_NO_FLUSH /\ 0 < cs_avail_in (ds_strm s)).


Definition BPOST (flush : Z) (s : deflate_state) (r : deflate_state * block_state) : Prop :=
  snd r <> block_done
  /\ (snd r = finish_done -> flush = Z_FINISH)
  /\ (snd r = need_more \/ snd r = finish_started ->
      cs_avail_out (ds_strm (fst r)) = 0
      \/ cs_avail_in (ds_strm (fst r)) < cs_avail_in (ds_strm s)
      \/ cs_avail_out (ds_strm (fst r)) < cs_avail_out (ds_strm s)).


Definition LPROG (flush : Z) (s' : deflate_state) : Prop :=
  cs_avail_out (ds_strm s') = 0 \/ (flush = Z_NO_FLUSH /\ cs_avail_in (ds_strm s') = 0).





Lemma st_fill_prog : forall c0 s flush, C0OK c0 -> DC c0 s -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
  match snd (st_fill s flush) with
  | Some (LRet _) => LPROG flush (fst (st_fill s flush))
  | Some LBreak => flush <> Z_NO_FLUSH
  | _ => True
  end.
Proof.
  intros c0 s flush HC0 HDC Hm Hst. unfold st_fill.
  destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hlt|Hge]; [| cbn [snd]; exact I].
  pose proof (DC_fill_window c0 s HC0 HDC Hm Hst Hlt) as FW. cbv zeta in FW.
  destruct FW as (_ & _ & _ & _ & _ & _ & HX & _).
  destruct (Z.ltb_spec (ds_lookahead (fill_window s)) MIN_LOOKAHEAD) as [L1|L1].
  - destruct (Z.eqb_spec flush Z_NO_FLUSH) as [F|F]; cbn [andb fst snd].
    + right. split; [exact F | exact (proj1 (HX L1))].
    + destruct (ds_lookahead (fill_window s) =? 0); cbn [fst snd]; [exact F | exact I].
  - cbn [andb]. destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; cbn [fst snd]; [| exact I].
    exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in L1. lia.
Qed.


Lemma st_bflush_prog : forall flush s b,
  match snd (st_bflush s b) with
  | LRet _ => LPROG flush (fst (st_bflush s b))
  | LBreak => False
  | LCont => True
  end.
Proof.
  intros flush s b. unfold st_bflush. destruct b; [| cbn [snd]; exact I].
  unfold flush_block.
  destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_block_only s 0))) 0) as [A|A]; cbn [fst snd]; [left; exact A | exact I].
Qed.





Section FastP.
  Variable c0 : cstrm.
Variable s0 : deflate_state.
Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation FTI := (RefDeflSafeL2.FTI c0 s0).

  Lemma st_body_prog : forall s, FTI s ->
    match snd (st_body s flush) with
    | LRet _ => LPROG flush (fst (st_body s flush))
    | LBreak => flush <> Z_NO_FLUSH
    | LCont => True
    end.
  Proof.
    intros s HF. pose proof HF as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (st_fill_prog c0 s flush HC0w HDC ltac:(rewrite Hm; lia) Hst) as P.
    unfold st_body. destruct (st_fill s flush) as [s1 [o|]]; cbn [fst snd] in P |- *.
    - destruct o; cbn [fst snd]; exact P.
    - destruct (st_hash s1) as [s2 hh]. destruct (st_tally (st_match s2 hh)) as [s7 bf].
      pose proof (st_bflush_prog flush s7 bf) as Q. destruct (snd (st_bflush s7 bf)); [exact Q | destruct Q | exact Q].
  Qed.

  Lemma fast_loop_prog : forall fuel s, FTI s -> lz_meas s < Z.of_nat fuel ->
    match snd (deflate_fast_loop fuel s flush) with
    | Some _ => LPROG flush (fst (deflate_fast_loop fuel s flush))
    | None => flush <> Z_NO_FLUSH
    end.
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz.
    { exfalso. pose proof (FTI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite loop_step. pose proof (fast_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. pose proof (st_body_prog s HI) as P.
    destruct (snd (st_body s flush)).
    - destruct HC as [HI' Hm']. exact (IH _ HI' ltac:(lia)).
    - cbn [fst snd]. exact P.
    - cbn [fst snd]. exact P.
  Qed.
End FastP.

Lemma deflate_tail_finish : forall s r, deflate_tail s Z_FINISH = r ->
  (snd r = finish_started /\ cs_avail_out (ds_strm (fst r)) = 0) \/ snd r = finish_done.
Proof.
  intros s r <-. unfold deflate_tail. change (Z_FINISH =? Z_FINISH) with true. cbv beta iota.
  unfold flush_block. change (negb (1 =? 0)) with true. cbv beta iota.
  destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_block_only s 1))) 0) as [A|A]; cbn [fst snd].
  - left. split; [reflexivity | exact A].
  - right. reflexivity.
Qed.

Lemma BPOST_of_tail : forall flush s s1, flush = Z_FINISH -> BPOST flush s (deflate_tail s1 flush).
Proof.
  intros flush s s1 ->.
  destruct (deflate_tail_finish s1 _ eq_refl) as [[E A]|E]; unfold BPOST; rewrite E.
  - split; [intros X; discriminate X|]. split; [intros X; discriminate X|]. intros _. left. exact A.
  - split; [intros X; discriminate X|]. split; [intros _; reflexivity|]. intros [X|X]; discriminate X.
Qed.

Lemma BPOST_of_LPROG : forall flush s s' bs, HF flush s -> LPROG flush s' -> bs = need_more ->
  BPOST flush s (s', bs).
Proof.
  intros flush s s' bs HH LP ->. unfold BPOST; cbn [fst snd].
  split; [intros X; discriminate X|]. split; [intros X; discriminate X|]. intros _.
  destruct LP as [A|[F A]]; [left; exact A|]. right; left.
  destruct HH as [F'|[_ Hai]]; [exfalso; rewrite F in F'; discriminate F'|]. rewrite A. exact Hai.
Qed.

Lemma deflate_fast_prog : forall c0 s flush, C0OK' c0 -> RefDeflSafeL2.FTI c0 s s -> HF flush s ->
  BPOST flush s (deflate_fast s flush).
Proof.
  intros c0 s flush HC0 HF HH. pose proof HF as (HDC & _). pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  pose proof (fast_loop_prog c0 s flush HC0 (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as LP.
  pose proof (fast_loop c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ LR].
  unfold deflate_fast. destruct (deflate_fast_loop (lz_fuel s) s flush) as [s' [bs|]]; cbn [fst snd] in LP, LR.
  - destruct LR as (_ & _ & _ & E). exact (BPOST_of_LPROG flush s s' bs HH LP E).
  - apply BPOST_of_tail. destruct HH as [F|[F _]]; [exact F | exfalso; exact (LP F)].
Qed.





Section SlowP.
  Variable c0 : cstrm.
Variable s0 : deflate_state.
Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation STI := (RefDeflSafeL5.STI c0 s0).

  Lemma st_sbody_prog : forall s, STI s ->
    match snd (st_sbody s flush) with
    | LRet _ => LPROG flush (fst (st_sbody s flush))
    | LBreak => flush <> Z_NO_FLUSH
    | LCont => True
    end.
  Proof.
    intros s HS. pose proof HS as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (st_fill_prog c0 s flush HC0w HDC ltac:(rewrite Hm; lia) Hst) as P.
    unfold st_sbody. destruct (snd (st_fill s flush)) as [o|].
    - destruct o; cbn [fst snd]; exact P.
    - unfold st_srest.
      match goal with |- context [st_decide ?x] => set (s4 := x) end. clearbody s4. unfold st_decide.
      destruct (dist_cond s4).
      + pose proof (st_bflush_prog flush (fst (st_sdist s4)) (snd (st_sdist s4))) as Q.
        destruct (snd (st_bflush (fst (st_sdist s4)) (snd (st_sdist s4)))); [exact Q | destruct Q | exact Q].
      + destruct (negb (ds_match_available s4 =? 0)).
        * unfold st_slit. destruct (tr_tally_lit s4 (arr_get (ds_window s4) (ds_strstart s4 - 1))) as [s1 b]. cbv zeta.
          match goal with |- context [(_, if ?c then LRet need_more else LCont)] => destruct c eqn:A end; cbn [fst snd]; [| exact I].
          left. apply Z.eqb_eq in A. exact A.
        * unfold st_avail. cbn [snd]. exact I.
  Qed.

  Lemma slow_loop_prog : forall fuel s, STI s -> lz_meas s < Z.of_nat fuel ->
    match snd (deflate_slow_loop fuel s flush) with
    | Some _ => LPROG flush (fst (deflate_slow_loop fuel s flush))
    | None => flush <> Z_NO_FLUSH
    end.
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz.
    { exfalso. pose proof (STI_facts c0 s0 s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite sloop_step'. pose proof (sstep c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. pose proof (st_sbody_prog s HI) as P.
    destruct (snd (st_sbody s flush)).
    - destruct HC as [HI' Hm']. exact (IH _ HI' ltac:(lia)).
    - cbn [fst snd]. exact P.
    - cbn [fst snd]. exact P.
  Qed.
End SlowP.

Lemma deflate_slow_prog : forall c0 s flush, C0OK' c0 -> RefDeflSafeL5.STI c0 s s -> HF flush s ->
  BPOST flush s (deflate_slow s flush).
Proof.
  intros c0 s flush HC0 HS HH. pose proof HS as (HDC & _). pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  pose proof (slow_loop_prog c0 s flush HC0 (lz_fuel s) s HS (lz_fuel_meas s Hmz)) as LP.
  pose proof (sloop c0 s flush HC0 FB_CALL_ok (lz_fuel s) s HS (lz_fuel_meas s Hmz)) as [_ LR].
  rewrite deflate_slow_eq. destruct (snd (deflate_slow_loop (lz_fuel s) s flush)) as [bs|]; cbn [fst snd] in LP, LR.
  - destruct LR as (_ & _ & _ & E). exact (BPOST_of_LPROG flush s _ bs HH LP E).
  - cbv zeta. apply BPOST_of_tail. destruct HH as [F|[F _]]; [exact F | exfalso; exact (LP F)].
Qed.





Lemma MIN_le_l : forall a b, MIN a b <= a.
Proof. intros a b. unfold MIN. destruct (Z.ltb_spec b a); lia. Qed.
Lemma MIN_le_r : forall a b, MIN a b <= b.
Proof. intros a b. unfold MIN. destruct (Z.ltb_spec b a); lia. Qed.
Lemma MIN_nonneg : forall a b, 0 <= a -> 0 <= b -> 0 <= MIN a b.
Proof. intros a b Ha Hb. unfold MIN. destruct (Z.ltb_spec b a); lia. Qed.


Lemma flush_pending_avail : forall s, 0 <= cs_avail_out (ds_strm s) -> 0 <= ds_pending s -> ds_pending s + 2 < 2 ^ 32 ->
  cs_avail_in (ds_strm (flush_pending s)) = cs_avail_in (ds_strm s)
  /\ cs_avail_out (ds_strm (flush_pending s)) <= cs_avail_out (ds_strm s)
  /\ (0 < ds_pending s -> 0 < cs_avail_out (ds_strm s) -> cs_avail_out (ds_strm (flush_pending s)) < cs_avail_out (ds_strm s)).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflProgress ()) [] "p%1p%2p%3p%4p%5p'2g0000S10g001TS11g0020S12g002NS13g003oS14f0O1O1S15O2Q11Q12g005KS16f1O1O2g006jS17g007FS18Q16f2O1g007cS19g008AS1:g008fS1;O1O1S1<O2g009KQ1<Q19Q1:Q1:Q1:Q1:Q1:Q1;O1O1O1O1O1O1S1=O2S1>O2g009hf3f2f1f0O4g00;TS1?f3O1Q10g00<jS1@Q13Q14f4O1O1Q16f0O1O2g00=GS1Ag00=eS1BQ1AQ1AQ1Bg00>?S1CQ1Cg00?[S1Dg00@6S1EQ10g00@PS1Ff7O1g00AoS1Gg00CSS1Hg00E3S1If3f0O2g00FPS1JQ16f3O1f2O2S1KO2f1O2O3Q1DQ1Eg00FmS1Lg00H?S1Mf0O1Q1MQ14f7O1O1O3Q1DQ1EQ1Ag00I\S1Nf0O1Q1NQ14f7O1O1O3Q1DQ1EQ1Ag00K;S1Of0O1Q1OQ14f7O1O1O3Q1DQ1EQ1AQ13f0O1Q1JQ13Q14f7O1O1S1Pf2O2O3Q1DQ1EQ1Ag00L[S1QQ1Ag00N1S1Rf0O1O2S1SQ18Q1QQ1AQ1RQ14f7O1O1S1TO2f2O2O3Q1DQ1DQ11Q12f2O2Q11f2Q16f3O1O2O2Q1Dg00OPS1UQ1DQ1EQ1AQ1KQ12O3S1VQ1EQ1Af1Q12O3S1WO2Q1UQ1Dg00OjS1XQ1VO1Q1DQ1EQ1Af2Q1PO3Q1EQ1Af1Q18g00PCS1Yf7O1f2O2O3O2O2Q1DQ1EQ1Af2Q12O3S1ZQ1EQ1Af1Q1Yf7O1O3O2O2O2Q1XQ1ZO1Q1Eg00QfS1[Q1AO1Q1Rf1O1g00RFS1\Q1Ag00ReS1]Q1Ag00T=S1^f4O1Q1Yf8O1f3O4Q1RQ14f8O1O1S1_O3O3pB1000O2O2O2O2O2O2O2O2i202stpB0120O2i212popB0121O2i223lenpB2122i232s'pB2123Q1BQ1AQ1AQ1BQ1CQ1CQ1DQ1EQ10Q1Ff6O1Q1GQ1HQ1IQ1?f6O1f0O2Q1JQ16Q1?f6O1O1S1`Q1@Q13Q14f6O1O1S1aQ1`O2S1bO2S1cO2f1O2O3Q1DQ1EQ1LQ1Mf0O1Q1MQ14f6O1O1O3Q1DQ1EQ1AQ1Nf0O1Q1NQ14f6O1O1O3Q1DQ1EQ1AQ1Of0O1Q1OQ14f6O1O1O3Q1DQ1EQ1AQ13f0O1Q1JQ1aQ1bO2O3Q1DQ1EQ1AQ1SQ18Q1QQ1AQ1RQ14f6O1O1O2Q1bO2O3Q1DQ1DQ11Q12Q1bO2Q11Q1bQ1`O2O2Q1DQ1UQ1DQ1EQ1AQ1cQ12O3S1dQ1WO2Q1UQ1DQ1XQ1dO1Q1DQ1EQ1AQ1bQ1aO3Q1EQ1Af1Q18Q1Yf6O1Q1bO2O3O2O2Q1DQ1EQ1AQ1bQ12O3S1eQ1EQ1Af1Q1Yf6O1O3O2O2O2Q1XQ1eO1Q1EQ1[Q1AO1Q1Rf1O1Q1\Q1AQ1]Q1AQ1^Q1?f7O1O1Q1Yf7O1Q1@Q1PQ16Q1?f7O1O1O2O4Q1TO3O3pB1000O2O2O2O2O2O2O2O2pB0120O2pB0121Q1DQ1EQ1AQ1OQ14Q1Ff5O1O1S1fO1Q1OQ14f5O1O1O3Q1DQ11Q13Q1fO1Q13Q14f5O1O1O2Q17Q12Q16f5O1O2Q17Q12Q1aO2Q17Q13Q14Q1Ff7O1O1O1Q1PO2pB1000pB1000O2O2f0Q1AQ1BQ1CQ1CQ1DQ1EQ10Q1Ff8O1Q1GQ1HQ1IQ1?f8O1f0O2Q1JQ16Q1?f8O1O1S1gQ1@Q13Q14f8O1O1S1hQ1gO2S1iO2S1jO2f1O2O3Q1DQ1EQ1LQ1Mf0O1Q1MQ14f8O1O1O3Q1DQ1EQ1AQ1Nf0O1Q1NQ14f8O1O1O3Q1DQ1EQ1AQ1Of0O1Q1OQ14f8O1O1O3Q1DQ1EQ1AQ13f0O1Q1JQ1hQ1iO2O3Q1DQ1EQ1AQ1SQ18Q1QQ1AQ1_O2Q1iO2O3Q1DQ1DQ11Q12Q1iO2Q11Q1iQ1gO2O2Q1DQ1UQ1DQ1EQ1AQ1jQ12O3S1kQ1WO2Q1UQ1DQ1XQ1kO1Q1DQ1EQ1AQ1iQ1hO3Q1EQ1Af1Q18Q1Yf8O1Q1iO2O3O2O2Q1DQ1EQ1AQ1iQ12O3S1lQ1EQ1Af1Q1Yf8O1O3O2O2O2Q1XQ1lO1Q1EQ1[Q1AO1Q1Rf1O1Q1\Q1AQ1]Q1AQ1^Q1?f9O1O1Q1Yf9O1Q1@Q13Q14f9O1O1S1mQ16Q1?f9O1O1S1nO2S1oO4Q1RQ14f9O1O1S1pO3O3pB1000O2O2O2O2O2O2O2O2pB0120O2Q1BQ1CQ1CQ1DQ1EQ10Q1Ff9O1Q1GQ1HQ1IQ1?f9O1f0O2Q1JQ1nQ1oO2S1qO2f2O2O3Q1DQ1EQ1LQ1Mf0O1Q1MQ14f9O1O1O3Q1DQ1EQ1AQ1Nf0O1Q1NQ14f9O1O1O3Q1DQ1EQ1AQ1Of0O1Q1OQ14f9O1O1S1rO3Q1DQ1EQ1AQ13f0O1Q1JQ1mQ1oO2O3Q1DQ1EQ1AQ1SQ18Q1QQ1AQ1pO2Q1oO2O3Q1DQ1DQ11Q12Q1oO2Q11Q1oQ1nO2O2Q1DQ1UQ1DQ1EQ1AQ1qQ12O3S1sQ1ZO2Q1UQ1DQ1XQ1sO1Q1DQ1EQ1AQ1oQ1mO3Q1EQ1Af2Q18Q1Yf9O1Q1oO2O3O2O2Q1DQ1EQ1AQ1oQ12O3S1tQ1EQ1Af2Q1Yf9O1O3O2O2O2Q1XQ1tO1Q1EQ1[Q1AO1Q1Rf1O1Q1\Q1AQ1]Q1AQ1^Q1?f:O1O1Q1Yf:O1Q1@Q13Q14f:O1O1S1uQ16Q1?f:O1O1O2O4Q1RQ14f:O1O1O3O3pB1000O2O2O2O2O2O2O2O2pB0120Q1DQ1EQ1AQ1OQ14Q1Ff9O1O1S1vO1Q1rO3Q1DQ11Q13Q1vO1Q1mO2Q17Q12Q16f9O1O2Q17Q12Q1uO2Q17Q13Q14Q1Ff;O1O1O1Q13Q14f;O1O1S1wO2pB1000pB1000O2O2f0Q1CQ1DQ1EQ10Q1Ff;O1Q1GQ1HQ1IQ1?f;O1f0O2Q1JQ16Q1?f;O1O1S1xQ1@Q1wQ1xO2S1yO2S1zO2f4O2O3Q1DQ1EQ1LQ1Mf0O1Q1MQ14f;O1O1O3Q1DQ1EQ1AQ1Nf0O1Q1NQ14f;O1O1O3Q1DQ1EQ1AQ1Of0O1Q1OQ14f;O1O1O3Q1DQ1EQ1AQ13f0O1Q1JQ1wQ1yO2O3Q1DQ1EQ1AQ1SQ18Q1QQ1AQ1RQ14f;O1O1O2Q1yO2O3Q1DQ1DQ11Q12Q1yO2Q11Q1yQ1xO2O2Q1DQ1UQ1DQ1EQ1AQ1zQ12O3S1{Q1EQ1Af4Q12O3O2Q1UQ1DQ1XQ1{O1Q1DQ1EQ1AQ1yQ1wO3Q1EQ1Af4Q18Q1Yf;O1Q1yO2O3O2O2Q1DQ1EQ1AQ1yQ12O3S1|Q1EQ1Af4Q1Yf;O1O3O2O2O2Q1XQ1|O1Q1EQ1[Q1AO1Q1Rf1O1Q1\Q1AQ1]Q1AQ1^Q1?f<O1O1Q1Yf<O1Q1@Q13Q14f<O1O1S1}Q16Q1?f<O1O1S1~O2S20O4Q1RQ14f<O1O1S21O3O3pB1000O2O2O2O2O2O2O2O2Q1DQ1EQ10Q1Ff<O1Q1GQ1HQ1IQ1?f<O1f1O2Q1JQ1~Q20O2S22O2f5O2O3Q1DQ1EQ1LQ1Mf1O1Q1MQ14f<O1O1O3Q1DQ1EQ1AQ1Nf1O1Q1NQ14f<O1O1O3Q1DQ1EQ1AQ1Of1O1Q1OQ14f<O1O1O3Q1DQ1EQ1AQ13f1O1Q1JQ1}Q20O2O3Q1DQ1EQ1AQ1QQ1AQ1Rf1O1O2Q18Q1QQ1AQ21O2Q20O2O3Q1DQ1DQ11Q12Q20O2Q11Q20Q1~O2O2Q1DQ1UQ1DQ1EQ1AQ22Q12O3S23Q1EQ1Af5Q12O3O2Q1UQ1DQ1XQ23O1Q1DQ1EQ1AQ20Q1}O3Q1EQ1Af5Q18Q1Yf<O1Q20O2O3O2O2Q1DQ1EQ1AQ20Q12O3S24Q1EQ1Af5Q1Yf<O1O3O2O2O2Q1XQ24O1Q1EQ1[Q1AO1Q1Rf2O1Q1\Q1AQ1]Q1AQ1^Q1?f=O1O1Q1Yf=O1Q1@Q13Q14f=O1O1S25Q16Q1?f=O1O1O2O4Q1RQ14f=O1O1O3O3pB1000O2O2O2O2O2O2O2Q1DQ1EQ1AQ1OQ14Q1Ff=O1O1S26O1Q1OQ14f=O1O1O3Q1DQ11Q13Q26O1Q25O2Q17Q12Q16f=O1O2Q17Q12Q13Q14f>O1O1S27O2Q17Q13Q14Q1Ff?O1O1O1Q13Q14f?O1O1S28O2pB1000pB1000O2O2f0Q1EQ10Q1Ff>O1Q1GQ1HQ1IQ1?f>O1f3O2Q1JQ16Q1?f>O1O1S29Q1@Q27Q29O2O2O2f7O2O3Q1DQ1EQ1LQ1Mf4O1Q1MQ14f?O1O1O3Q1DQ1EQ1AQ1Nf4O1Q1NQ14f?O1O1O3Q1DQ1EQ1AQ1Of4O1Q1OQ14f?O1O1O3Q1DQ1EQ1AQ13f4O1Q1JQ28Q1@Q28Q16Q1?f?O1O1S2:O2S2;O2O3Q1DQ1EQ1AQ1QQ1AQ1Rf4O1O2Q18Q1QQ1AQ1RQ14f?O1O1O2Q2;O2O3Q1DQ1DQ11Q12Q2;O2Q11Q2;Q2:O2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2:Q2;O2Q12O3S2<Q1EQ1Af8Q12O3O2Q1UQ1DQ1XQ2<O1Q1DQ1EQ1AQ2;Q28O3Q1EQ1Af8Q18Q1Yf?O1Q2;O2O3O2O2Q1DQ1EQ1AQ2;Q12O3S2=Q1EQ1Af8Q1Yf?O1O3O2O2O2Q1XQ2=O1Q1EQ1[Q1AO1Q1Rf5O1Q1\Q1AQ1]Q1AQ1^Q1?f@O1O1Q1Yf@O1Q1@Q13Q14f@O1O1S2>Q16Q1?f@O1O1S2?O2S2@O4Q1RQ14f@O1O1S2AO3O3pB1000O2O2O2O2O2O2O2Q1DQ1EQ1LQ1Mf5O1Q1MQ14f@O1O1O3Q1DQ1EQ1AQ1Nf5O1Q1NQ14f@O1O1O3Q1DQ1EQ1AQ1Of5O1Q1OQ14f@O1O1O3Q1DQ1EQ1AQ13f5O1Q1JQ2>Q2@O2O3Q1DQ1EQ1AQ1QQ1AQ1Rf5O1O2Q18Q1QQ1AQ2AO2Q2@O2O3Q1DQ1DQ11Q12Q2@O2Q11Q2@Q2?O2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2?Q2@O2Q12O3S2BQ1EQ1Af9Q12O3O2Q1UQ1DQ1XQ2BO1Q1DQ1EQ1AQ2@Q2>O3Q1EQ1Af9Q18Q1Yf@O1Q2@O2O3O2O2Q1DQ1EQ1AQ2@Q12O3S2CQ1EQ1Af9Q1Yf@O1O3O2O2O2Q1XQ2CO1Q1EQ1[Q1AO1Q1Rf6O1Q1\Q1AQ1]Q1AQ1^Q1?fAO1O1Q1YfAO1Q1@Q13Q14fAO1O1S2DQ16Q1?fAO1O1O2O4Q1RQ14fAO1O1O3O3pB1000O2O2O2O2O2O2Q1DQ1EQ1AQ1OQ14Q1FfAO1O1S2EO1Q1OQ14fAO1O1O3Q1DQ11Q13Q2EO1Q2DO2Q17Q12Q16fAO1O2Q17Q12Q13Q14fBO1O1O2Q17Q13Q14Q1FfCO1O1O1Q13Q14fCO1O1S2FO2pB1000pB1000O2O2f0Q1EQ1LQ1Mf7O1Q1MQ14fBO1O1O3Q1DQ1EQ1AQ1Nf8O1Q1NQ14fCO1O1O3Q1DQ1EQ1AQ1Of8O1Q1OQ14fCO1O1O3Q1DQ1EQ1AQ13f8O1Q1JQ2FQ1@Q2FQ16Q1?fCO1O1S2GO2S2HO2O3Q1DQ1EQ1AQ1QQ1AQ1Rf8O1O2Q18Q1QQ1AQ1RQ14fCO1O1O2Q2HO2O3Q1DQ1DQ11Q12Q2HO2Q11Q2HQ2GO2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2GQ2HO2Q12O3S2IQ1EQ1Af<Q12O3O2Q1UQ1DQ1XQ2IO1Q1DQ1EQ1AQ2HQ2FO3Q1EQ1Af<Q18Q1YfCO1Q2HO2O3O2O2Q1DQ1EQ1AQ2HQ12O3S2JQ1EQ1Af<Q1YfCO1O3O2O2O2Q1XQ2JO1Q1EQ1[Q1AO1Q1Rf9O1Q1\Q1AQ1]Q1AQ1^Q1?fDO1O1Q1YfDO1Q1@Q13Q14fDO1O1S2KQ16Q1?fDO1O1S2LO2S2MO4Q1RQ14fDO1O1S2NO3O3pB1000O2O2O2O2O2O2Q1DQ1EQ1AQ1Nf9O1Q1NQ14fDO1O1O3Q1DQ1EQ1AQ1Of9O1Q1OQ14fDO1O1O3Q1DQ1EQ1AQ13f9O1Q1JQ2KQ2MO2O3Q1DQ1EQ1AQ1QQ1AQ1Rf9O1O2Q18Q1QQ1AQ2NO2Q2MO2O3Q1DQ1DQ11Q12Q2MO2Q11Q2MQ2LO2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2LQ2MO2Q12O3S2OQ1EQ1Af=Q12O3O2Q1UQ1DQ1XQ2OO1Q1DQ1EQ1AQ2MQ2KO3Q1EQ1Af=Q18Q1YfDO1Q2MO2O3O2O2Q1DQ1EQ1AQ2MQ12O3S2PQ1EQ1Af=Q1YfDO1O3O2O2O2Q1XQ2PO1Q1EQ1[Q1AO1Q1Rf:O1Q1\Q1AQ1]Q1AQ1^Q1?fEO1O1Q1YfEO1Q1@Q13Q14fEO1O1S2QQ16Q1?fEO1O1O2O4Q1RQ14fEO1O1O3O3pB1000O2O2O2O2O2Q1DQ1EQ1AQ1OQ14Q1FfEO1O1S2RO1Q1OQ14fEO1O1O3Q1DQ11Q13Q2RO1Q2QO2Q17Q12Q16fEO1O2Q17Q12Q13Q14fFO1O1O2Q17Q13Q14Q1FfGO1O1O1Q13Q14fGO1O1S2SO2pB1000pB1000O2O2f0Q1EQ1AQ1Nf;O1Q1NQ14fFO1O1O3Q1DQ1EQ1AQ1Of<O1Q1OQ14fGO1O1O3Q1DQ1EQ1AQ13f<O1Q1JQ2SQ1@Q2SQ16Q1?fGO1O1S2TO2S2UO2O3Q1DQ1EQ1AQ1QQ1AQ1Rf<O1O2Q18Q1QQ1AQ1RQ14fGO1O1O2Q2UO2O3Q1DQ1DQ11Q12Q2UO2Q11Q2UQ2TO2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2TQ2UO2Q12O3S2VQ1EQ1Af@Q12O3O2Q1UQ1DQ1XQ2VO1Q1DQ1EQ1AQ2UQ2SO3Q1EQ1Af@Q18Q1YfGO1Q2UO2O3O2O2Q1DQ1EQ1AQ2UQ12O3S2WQ1EQ1Af@Q1YfGO1O3O2O2O2Q1XQ2WO1Q1EQ1[Q1AO1Q1Rf=O1Q1\Q1AQ1]Q1AQ1^Q1?fHO1O1Q1YfHO1Q1@Q13Q14fHO1O1S2XQ16Q1?fHO1O1S2YO2S2ZO4Q1RQ14fHO1O1S2[O3O3pB1000O2O2O2O2O2Q1DQ1EQ1AQ1Of=O1Q1OQ14fHO1O1O3Q1DQ1EQ1AQ13f=O1Q1JQ2XQ2ZO2O3Q1DQ1EQ1AQ1QQ1AQ1Rf=O1O2Q18Q1QQ1AQ2[O2Q2ZO2O3Q1DQ1DQ11Q12Q2ZO2Q11Q2ZQ2YO2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2YQ2ZO2Q12O3S2\Q1EQ1AfAQ12O3O2Q1UQ1DQ1XQ2\O1Q1DQ1EQ1AQ2ZQ2XO3Q1EQ1AfAQ18Q1YfHO1Q2ZO2O3O2O2Q1DQ1EQ1AQ2ZQ12O3S2]Q1EQ1AfAQ1YfHO1O3O2O2O2Q1XQ2]O1Q1EQ1[Q1AO1Q1Rf>O1Q1\Q1AQ1]Q1AQ1^Q1?fIO1O1Q1YfIO1Q1@Q13Q14fIO1O1S2^Q16Q1?fIO1O1O2O4Q1RQ14fIO1O1O3O3pB1000O2O2O2O2Q1DQ1EQ1AQ1OQ14Q1FfIO1O1S2_O1Q1OQ14fIO1O1O3Q1DQ11Q13Q2_O1Q2^O2Q17Q12Q16fIO1O2Q17Q12Q13Q14fJO1O1O2Q17Q13Q14Q1FfKO1O1O1Q13Q14fKO1O1S2`O2pB1000pB1000O2O2f0Q1EQ1AQ1Of?O1Q1OQ14fJO1O1O3Q1DQ1EQ1AQ13f@O1Q1JQ2`Q1@Q2`Q16Q1?fKO1O1S2aO2S2bO2O3Q1DQ1EQ1AQ1QQ1AQ1Rf@O1O2Q18Q1QQ1AQ1RQ14fKO1O1O2Q2bO2O3Q1DQ1DQ11Q12Q2bO2Q11Q2bQ2aO2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2aQ2bO2Q12O3S2cQ1EQ1AfDQ12O3O2Q1UQ1DQ1XQ2cO1Q1DQ1EQ1AQ2bQ2`O3Q1EQ1AfDQ18Q1YfKO1Q2bO2O3O2O2Q1DQ1EQ1AQ2bQ12O3S2dQ1EQ1AfDQ1YfKO1O3O2O2O2Q1XQ2dO1Q1EQ1[Q1AO1Q1RfAO1Q1\Q1AQ1]Q1AQ1^Q1?fLO1O1Q1YfLO1Q1@Q13Q14fLO1O1S2eQ16Q1?fLO1O1S2fO2S2gO4Q1RQ14fLO1O1S2hO3O3pB1000O2O2O2O2Q1DQ1EQ1AQ13fAO1Q1JQ2eQ2gO2O3Q1DQ1EQ1AQ1QQ1AQ1RfAO1O2Q18Q1QQ1AQ2hO2Q2gO2O3Q1DQ1DQ11Q12Q2gO2Q11Q2gQ2fO2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2fQ2gO2Q12O3S2iQ1EQ1AfEQ12O3O2Q1UQ1DQ1XQ2iO1Q1DQ1EQ1AQ2gQ2eO3Q1EQ1AfEQ18Q1YfLO1Q2gO2O3O2O2Q1DQ1EQ1AQ2gQ12O3S2jQ1EQ1AfEQ1YfLO1O3O2O2O2Q1XQ2jO1Q1EQ1[Q1AO1Q1RfBO1Q1\Q1AQ1]Q1AQ1^Q1?fMO1O1Q1YfMO1Q1@Q13Q14fMO1O1S2kQ16Q1?fMO1O1O2O4Q1RQ14fMO1O1O3O3pB1000O2O2O2Q1DQ1EQ1AQ1OQ14Q1FfMO1O1S2lO1Q1OQ14fMO1O1O3Q1DQ11Q13Q2lO1Q2kO2Q17Q12Q16fMO1O2Q17Q12Q13Q14fNO1O1S2mO2Q17Q13Q14Q1FfOO1O1O1Q13Q14fOO1O1S2nO2pB1000pB1000O2O2f0Q1EQ1AQ13fCO1Q1JQ2mQ1@Q2mQ16Q1?fNO1O1O2O2O3Q1DQ1EQ1AQ1QQ1AQ1RfDO1O2Q18Q1QQ1AQ1RQ14fOO1O1O2Q1@Q2nQ16Q1?fOO1O1S2oO2S2pO2O3Q1DQ1DQ11Q12Q2pO2Q11Q2pQ2oO2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2oQ2pO2Q12O3S2qQ1EQ1AfHQ12O3O2Q1UQ1DQ1XQ2qO1Q1DQ1EQ1AQ2pQ2nO3Q1EQ1AfHQ18Q1YfOO1Q2pO2O3O2O2Q1DQ1EQ1AQ2pQ12O3S2rQ1EQ1AfHQ1YfOO1O3O2O2O2Q1XQ2rO1Q1EQ1[Q1AO1Q1RfEO1Q1\Q1AQ1]Q1AQ1^Q1?fPO1O1Q1YfPO1Q1@Q13Q14fPO1O1S2sQ16Q1?fPO1O1S2tO2S2uO4Q1RQ14fPO1O1S2vO3O3pB1000O2O2O2Q1DQ1EQ1AQ1QQ1AQ1RfEO1O2Q18Q1QQ1AQ2vO2Q2uO2O3Q1DQ1DQ11Q12Q2uO2Q11Q2uQ2tO2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2tQ2uO2Q12O3S2wQ1EQ1AfIQ12O3O2Q1UQ1DQ1XQ2wO1Q1DQ1EQ1AQ2uQ2sO3Q1EQ1AfIQ18Q1YfPO1Q2uO2O3O2O2Q1DQ1EQ1AQ2uQ12O3S2xQ1EQ1AfIQ1YfPO1O3O2O2O2Q1XQ2xO1Q1EQ1[Q1AO1Q1RfFO1Q1\Q1AQ1]Q1AQ1^Q1?fQO1O1Q1YfQO1Q1@Q13Q14fQO1O1S2yQ16Q1?fQO1O1O2O4Q1RQ14fQO1O1O3O3pB1000O2O2Q1DQ1EQ1AQ1OQ14Q1FfQO1O1S2zO1Q1OQ14fQO1O1O3Q1DQ11Q13Q2zO1Q2yO2Q17Q12Q16fQO1O2Q17Q12Q13Q14fRO1O1S2{O2Q17Q13Q14Q1FfSO1O1O1Q13Q14fSO1O1S2|O2pB1000pB1000O2O2f0Q1EQ1AQ1QQ1AQ1RfGO1O2Q18Q1QQ1AQ1RQ14fRO1O1O2Q1@Q2{Q16Q1?fRO1O1O2O2O3Q1DQ1DQ11Q12Q1@Q2|Q16Q1?fSO1O1S2}O2S2~O2Q11Q2~Q2}O2O2Q1DQ1UQ1DQ1EQ1AQ1JQ2}Q2~O2Q12O3S30Q1EQ1AfLQ12O3O2Q1UQ1DQ1XQ30O1Q1DQ1EQ1AQ2~Q2|O3Q1EQ1AfLQ18Q1YfSO1Q2~O2O3O2O2Q1DQ1EQ1AQ2~Q12O3S31Q1EQ1AfLQ1YfSO1O3O2O2O2Q1XQ31O1Q1EQ1[Q1AO1Q1RfIO1Q1\Q1AQ1]Q1AQ1^Q1?fTO1O1Q1YfTO1Q1@Q13Q14fTO1O1S32Q16Q1?fTO1O1S33O2S34O4Q1RQ14fTO1O1O3O3pB1000O2O2Q1DQ1DQ11Q12Q34O2Q11Q34Q33O2O2Q1DQ1UQ1DQ1EQ1AQ1JQ33Q34O2Q12O3S35Q1EQ1AfMQ12O3O2Q1UQ1DQ1XQ35O1Q1DQ1EQ1AQ34Q32O3Q1EQ1AfMQ18Q1YfTO1Q34O2O3O2O2Q1DQ1EQ1AQ34Q12O3S36Q1EQ1AfMQ1YfTO1O3O2O2O2Q1XQ36O1Q1EQ1[Q1AO1Q1RfJO1Q1\Q1AQ1]Q1AQ1^Q1?fUO1O1Q1YfUO1Q1@Q13Q14fUO1O1S37Q16Q1?fUO1O1O2O4Q1RQ14fUO1O1O3O3pB1000O2Q1DQ1EQ1AQ1OQ14Q1FfUO1O1S38O1Q1OQ14fUO1O1O3Q1DQ11Q13Q38O1Q37O2Q17Q12Q16fUO1O2Q17Q12Q13Q14fVO1O1S39O2Q17Q13Q14Q1FfWO1O1O1Q13Q14fWO1O1S3:O2pB1000pB1000O2O2f0Q1DQ11Q12Q1@Q39Q16Q1?fVO1O1S3;O2S3<O2Q11Q3<Q3;O2O2Q1DQ1UQ1DQ1EQ1AQ1JQ16Q1?fWO1O1S3=Q1@Q3:Q3=O2S3>O2Q12O3S3?Q1EQ1AfPQ12O3O2Q1UQ1DQ1XQ3?O1Q1DQ1EQ1AQ3>Q3:O3Q1EQ1AfPQ18Q1YfWO1Q3>O2O3O2O2Q1DQ1EQ1AQ3>Q12O3S3@Q1EQ1AfPQ1YfWO1O3O2O2O2Q1XQ3@O1Q1EQ1[Q1AO1Q1RfMO1Q1\Q1AQ1]Q1AQ1^Q1?fXO1O1Q1YfXO1Q1@Q13Q14fXO1O1Q16Q1?fXO1O1S3AO2O4Q1RQ14fXO1O1O3O3pB1000O2g00U`fXO1Q1DQ11Q16fXO1Q3AO2Q11Q3AQ18Q16fXO1Q1<O2O2O2g00WLS3BQ10Q1GQ1HQ1IQ1?fYO1fNO2Q1JQ16Q1?fYO1O1S3CQ1@Q13Q14fYO1O1S3DQ3CO2S3EO2S3FO2fRO2S3GQ10Q1DQ1EQ1AQ1OQ14f0O1O1Q1OQ14fZO1O1S3HO3Q1DQ11Q15Q13Q14fZO1O1S3IO2Q17Q12Q16fZO1O2S3JQ17Q12Q13Q14f[O1O1S3KO2S3LQ17Q13Q14f2O1O1Q13Q14f\O1O1S3MO2pB1000pB1000O2O2i241dpB0124Q3BQ1AQ1OQ14fYO1O1S3NQ1AQ1DQ1EQ1Af0Q3HO3Q1DQ11Q13fOO1Q3IO2Q3JQ3LQ17Q13fQO1Q3MO2pB1000pB1000O2O2i251zpB0125Q3BQ1AQ1JQ3DQ3EO2S3OQ1AQ1DQ1EQ1AQ3HQ3HO3Q1DQ11f0Q3IO2Q3JQ3LQ17f2Q3MO2pB1000pB1000O2O2pB0125g00WjS3PQ1EQ1AQ3NQ3NO3Q1DQ11Q3OQ3DO2S3QQ17Q12Q16fYO1O2S3RQ17Q12Q3IO2S3SQ17Q1JQ3KQ1@Q3KQ16Q1?f[O1O1S3TO2S3UO2Q3KO2pB1000pB1000S3VO2g00XES3WQ1AQ3NO2Q3PQ3QQ3Vg00X_S3XQ3DQ3CO2Q1UQ1DQ17Q3DQ3CO2Q1EQ1AQ3EQ3DO3O2Q1DQ11Q3CQ3DO2Q1EQ1AQ3EQ3CO3O2O2Q1@Q3IQ16Q1?fZO1O1O2Q1Ag00YAQ1<Q1=O2S3YQ17Q12Q1<O2Q11Q12Q1=O2Q17Q12Q1>O2pB1000pB1000S3ZQ11Q12Q1<O2S3[g00YiS3\g00ZEQ1<Q1=f1O3pB0000i262HapB0126S3]Q3[Q3\Q11Q12Q1>O2pB1000pB1126S3^p-0Q1AQ1Ag00ZiS3_g00[IS3`O1Q1[Q3`O1g00\5S3aQ1Ag00\SS3bQ1Af2O2S3cf1g00]1S3dQ1AO1O4g00]OS3eQ1AO1g00]mS3fg00^QS3gQ1AO1g00_<S3hg00_[S3iQ3ig00`;S3jg00`[S3kQ3gQ1AO1Q3hQ3iQ3iQ3jg00a?S3lQ3gQ1AO1Q3hQ3iQ3iQ3jg00acS3mQ1Ag00bNQ1AQ12O2S3ng00c1S3og00cXS3pQ1AQ1:Q1;O1O2S3qO4g00d;S3rO7g00d[S3sQ3gQ1AO1Q3hQ3iQ3iQ3jf4O6O7g00e?S3tQ3iO1Q3lQ3gQ1AO1Q3hQ3iQ3iQ3jQ3mQ1Ag00eaQ1AQ3pQ1AQ1;O2S3uQ3qO3S3vQ3oQ3uO4Q3rO7O8g00fDQ3gQ1AO1Q3jO2S3wg00fff0f2Q3Wg00gXS3xg00h8S3yO2Q1EQ3xg00hXf0f2O2Q3yO3dg00iDQ1AQ12f1O3O4S3zi274__ffpB2127i288__varmappB2128i295__witpB2129i2:4__x1pB012:i2;4__x2pB012;i2<4__p1pB012<p-0Q1AQ1AQ1DQ11Q12f1O2f2O2Q11Q1Jf1f2O2f1O2pB1000pB112:pB112;pB112<f0Q11f3Q16Q1?f^O1O1O2f3Q13Q14f^O1O1f7O4i2=7__arithpB212=i2>7__sat34pB212>i2?7__sat35pB212?i2@3z33pB212@i2A3H33pB212AQ3RQ3SQ3XQ3KQ3TO2Q1UQ1DQ17Q3KQ3TO2Q1EQ1AQ3UQ3KO3O2Q1DQ11Q3TQ3KO2Q1EQ1AQ3UQ3TO3O2O2Q1@Q3MQ16Q1?f\O1O1O2Q1AQ3YQ3ZQ3]Q3^p-0p-0p-0Q1AQ1AQ1AQ1Ag00icS3{Q3`g00jCS3|g00joS3}Q1Ag00kXQ1Ag00lAQ1Ag00lbQ1;O1O2g00m@S3~Q1Ag00miS40Q40Q40Q40g00nHS41O1O1S42O1S43O1O2O3S44Q3}Q1AQ3~Q1AQ42O2Q3}Q1AQ3~Q1AQ40Q41O1O2Q3~Q1AQ41O2S45O3O3O3g00ngS46O2Q3{Q3`Q3|Q3}Q1AQ44Q3}Q1AQ3~Q1AQ43O2Q45O3O3Q46O2Q3_Q3`O1O3O3Q1[Q3`O1Q3aQ1AQ3cf1Q3aQ1AQ3dQ1AO1f3Q3bQ1Af4O2O4O4Q3eQ1AO1Q3fQ3gQ1AO1Q3hQ3iQ3iQ3jg00oSQ3gQ1AO1Q3hQ3iQ3iQ3jQ3kQ3gQ1AO1Q3hQ3iQ3iQ3jQ3sQ3gQ1AO1Q3hQ3iQ3iQ3jf6O6Q3lQ3gQ1AO1Q3hQ3iQ3iQ3jQ3mQ1AQ3qg0107S47Q3uO4Q3rO7O7Q3kQ3gQ1AO1Q3hQ3iQ3iQ3jQ3sQ3gQ1AO1Q3hQ3iQ3iQ3jf7O6Q3lQ3gQ1AO1Q3hQ3iQ3iQ3jQ3mQ1AQ3qQ47Q3pQ1Ag010^S48Q48Q1;O1O1O2S49O4Q3rO7O7O7Q3tQ3iO1Q3fQ3gQ1AO1Q3hQ3iQ3iQ3jQ3lQ3gQ1AO1Q3hQ3iQ3iQ3jQ3mQ1AQ3ng011CS4:Q3uO4Q3rO7Q3tQ3iO1Q3fQ3gQ1AO1Q3hQ3iQ3iQ3jQ3lQ3gQ1AO1Q3hQ3iQ3iQ3jQ3mQ1AQ3nQ4:Q3pQ1AQ48Q1;O1O2S4;O4Q3rO7Q3tQ3iO1Q3fQ3gQ1AO1Q3hQ3iQ3iQ3jQ3kQ3gQ1AO1Q3hQ3iQ3iQ3jQ3lQ3gQ1AO1Q3hQ3iQ3iQ3jQ3mQ1AQ4;Q3oQ49O4Q3rO7Q3sQ3gQ1AO1Q3hQ3iQ3iQ3jf8O6O7Q3tQ3iO1Q3lQ3gQ1AO1Q3hQ3iQ3iQ3jQ3mQ1AQ3vQ4:Q3uO4Q3rO7O8O8O8O8Q3wQ3zpB2127pB2128pB2129pB012:pB012;i2B4__x3pB012Bi2C4__x4pB012CpB012<i2D4__p2pB012Di2E4__p3pB012Ep-0p-0p-0Q1AQ1AQ1AQ1AQ1UQ1Df4Q1EQ1Af1f0O3O2Q1Df5Q1EQ1Af1f3O3O2O2Q17Q12f1O2Q17Q12f4O2Q1DQ11f5f6O2f9O2Q17Q1Jf4f5O2f4O2pB1000pB1000pB1000pB1000pB112:pB112;pB112BpB112CpB112<pB112DpB112Ef0Q11Q16Q1?f`O1O1S4<Q18Q16f`O1Q1<O2O2Q11Q4<Q13Q14f`O1O1S4=O2Q17Q4=Q4<O2Q4<Q16f`O1f3Q4=f4f5f6f7O;pB212=pB212>pB212?pB212@pB212ApB0126i2F2HppB012FO4O4Q13fNO1f:O6Q1OfNO1f>O6Q1DQ1EQ1AQ1OQ14g011jS4>g013NS4?Q4>Q4?Q4>Q4?Q1?fYO1O1Q1^Q1?fYO1O1g014lS4@Q1?fYO1O1Q1YQ1?fYO1O1Q3Cg016TS4AQ1?fYO1O1g0180S4BQ1?fYO1O1g019NS4CQ1?fYO1O1g01:mS4DQ1?fYO1O1g01<KS4EQ1?fYO1O1g01=mS4FQ1?fYO1O1g01?KS4GQ1?fYO1O1g01@iS4HQ1?fYO1O1g01BGS4IQ1?fYO1O1g01CeS4JQ1?fYO1O1g01EHS4KQ1?fYO1O1g01FdS4LQ1?fYO1O1g01H@S4MQ1?fYO1O1g01I]S4NQ1?fYO1O1g01K>S4OQ1?fYO1O1g01L_S4PQ1?fYO1O1g01N@S4QQ1?fYO1O1g01ObS4RQ1?fYO1O1g01QES4SQ1?fYO1O1g01RiS4TQ1?fYO1O1g01TKS4UQ1?fYO1O1g01V2S4VQ1?fYO1O1g01WRS4WQ1?fYO1O1g01Y5S4XQ1?fYO1O1g01ZVS4YQ1?fYO1O1g01\9S4ZQ1?fYO1O1g01]aS4[Q1?fYO1O1g01_GS4\Q1?fYO1O1g01`dS4]Q1?fYO1O1g01bDS4^Q1?fYO1O1g01cfS4_Q1?fYO1O1g01eHS4`Q1?fYO1O1g01flS4aQ1?fYO1O1g01hPS4bQ1?fYO1O1g01j4S4cQ1?fYO1O1g01kXS4dQ1?fYO1O1g01m:S4eQ1?fYO1O1g01n\S4fQ1?fYO1O1g020>S4gQ1?fYO1O1g021`S4hQ1?fYO1O1g023CS4iQ1?fYO1O1g024cS4jQ1?fYO1O1g026?S4kQ1?fYO1O1g027_S4lQ1?fYO1O1g029?S4mQ1?fYO1O1g02:\S4nQ1?fYO1O1g02<?S4oQ1?fYO1O1g02=_S4pQ1?fYO1O1g02?>S4qQ1?fYO1O1g02@]S4rQ1?fYO1O1g02B?S4sQ1?fYO1O1g02C^S4tQ1?fYO1O1g02E<S4uQ1?fYO1O1g02FZS4vQ1?fYO1O1g02H:S4wQ1?fYO1O1g02I\S4xQ1?fYO1O1g02K<S4yQ1?fYO1O1g02L^S4zQ1?fYO1O1g02N>S4{Q1?fYO1O1g02O^S4|Q1?fYO1O1fNOrS4}O1Q1^Q4}O1Q4@Q4}O1Q1YQ4}O1Q3FQ4AQ4}O1Q4BQ4}O1Q4CQ4}O1Q4DQ4}O1Q4EQ4}O1Q4FQ4}O1Q4GQ4}O1Q4HQ4}O1Q4IQ4}O1Q4JQ4}O1Q4KQ4}O1Q4LQ4}O1Q4MQ4}O1Q4NQ4}O1Q4OQ4}O1Q4PQ4}O1Q4QQ4}O1Q4RQ4}O1Q4SQ4}O1Q4TQ4}O1Q4UQ4}O1Q4VQ4}O1Q4WQ4}O1Q4XQ4}O1Q4YQ4}O1Q4ZQ4}O1Q4[Q4}O1Q4\Q4}O1Q4]Q4}O1Q4^Q4}O1Q4_Q4}O1Q4`Q4}O1Q4aQ4}O1Q4bQ4}O1Q4cQ4}O1Q4dQ4}O1Q4eQ4}O1Q4fQ4}O1Q4gQ4}O1Q4hQ4}O1Q4iQ4}O1Q4jQ4}O1Q4kQ4}O1Q4lQ4}O1Q4mQ4}O1Q4nQ4}O1Q4oQ4}O1Q4pQ4}O1Q4qQ4}O1Q4rQ4}O1Q4sQ4}O1Q4tQ4}O1Q4uQ4}O1Q4vQ4}O1Q4wQ4}O1Q4xQ4}O1Q4yQ4}O1Q4zQ4}O1Q4{Q4}O1Q4|Q4}O1Q14Q4}O1OrS4~O1Q1^Q4~O1Q4@Q4~O1fRQ16Q4~O1Q4AQ4~O1Q4BQ4~O1Q4CQ4~O1Q4DQ4~O1Q4EQ4~O1Q4FQ4~O1Q4GQ4~O1Q4HQ4~O1Q4IQ4~O1Q4JQ4~O1Q4KQ4~O1Q4LQ4~O1Q4MQ4~O1Q4NQ4~O1Q4OQ4~O1Q4PQ4~O1Q4QQ4~O1Q4RQ4~O1Q4SQ4~O1Q4TQ4~O1Q4UQ4~O1Q4VQ4~O1Q4WQ4~O1Q4XQ4~O1Q4YQ4~O1Q4ZQ4~O1Q4[Q4~O1Q4\Q4~O1Q4]Q4~O1Q4^Q4~O1Q4_Q4~O1Q4`Q4~O1Q4aQ4~O1Q4bQ4~O1Q4cQ4~O1Q4dQ4~O1Q4eQ4~O1Q4fQ4~O1Q4gQ4~O1Q4hQ4~O1Q4iQ4~O1Q4jQ4~O1Q4kQ4~O1Q4lQ4~O1Q4mQ4~O1Q4nQ4~O1Q4oQ4~O1Q4pQ4~O1Q4qQ4~O1Q4rQ4~O1Q4sQ4~O1Q4tQ4~O1Q4uQ4~O1Q4vQ4~O1Q4wQ4~O1Q4xQ4~O1Q4yQ4~O1Q4zQ4~O1Q4{Q4~O1Q4|Q4~O1Q14Q4~O1OrO1S50O1Q3NO3Q1DQ11Q13Q50O1Q3DO2Q3RQ3SQ17Q13Q14Q4>Q4?Q4>Q4?Q4>Q4?Q1?f[O1O1Q1^Q1?f[O1O1Q4@Q1?f[O1O1Q1YQ1?f[O1O1Q3TQ4AQ1?f[O1O1Q4BQ1?f[O1O1Q4CQ1?f[O1O1Q4DQ1?f[O1O1Q4EQ1?f[O1O1Q4FQ1?f[O1O1Q4GQ1?f[O1O1Q4HQ1?f[O1O1Q4IQ1?f[O1O1Q4JQ1?f[O1O1Q4KQ1?f[O1O1Q4LQ1?f[O1O1Q4MQ1?f[O1O1Q4NQ1?f[O1O1Q4OQ1?f[O1O1Q4PQ1?f[O1O1Q4QQ1?f[O1O1Q4RQ1?f[O1O1Q4SQ1?f[O1O1Q4TQ1?f[O1O1Q4UQ1?f[O1O1Q4VQ1?f[O1O1Q4WQ1?f[O1O1Q4XQ1?f[O1O1Q4YQ1?f[O1O1Q4ZQ1?f[O1O1Q4[Q1?f[O1O1Q4\Q1?f[O1O1Q4]Q1?f[O1O1Q4^Q1?f[O1O1Q4_Q1?f[O1O1Q4`Q1?f[O1O1Q4aQ1?f[O1O1Q4bQ1?f[O1O1Q4cQ1?f[O1O1Q4dQ1?f[O1O1Q4eQ1?f[O1O1Q4fQ1?f[O1O1Q4gQ1?f[O1O1Q4hQ1?f[O1O1Q4iQ1?f[O1O1Q4jQ1?f[O1O1Q4kQ1?f[O1O1Q4lQ1?f[O1O1Q4mQ1?f[O1O1Q4nQ1?f[O1O1Q4oQ1?f[O1O1Q4pQ1?f[O1O1Q4qQ1?f[O1O1Q4rQ1?f[O1O1Q4sQ1?f[O1O1Q4tQ1?f[O1O1Q4uQ1?f[O1O1Q4vQ1?f[O1O1Q4wQ1?f[O1O1Q4xQ1?f[O1O1Q4yQ1?f[O1O1Q4zQ1?f[O1O1Q4{Q1?f[O1O1Q4|Q1?f[O1O1fPOrS51O1Q1^Q51O1Q4@Q51O1Q1YQ51O1Q1JQ3TQ3UO2S52Q4AQ51O1Q4BQ51O1Q4CQ51O1Q4DQ51O1Q4EQ51O1Q4FQ51O1Q4GQ51O1Q4HQ51O1Q4IQ51O1Q4JQ51O1Q4KQ51O1Q4LQ51O1Q4MQ51O1Q4NQ51O1Q4OQ51O1Q4PQ51O1Q4QQ51O1Q4RQ51O1Q4SQ51O1Q4TQ51O1Q4UQ51O1Q4VQ51O1Q4WQ51O1Q4XQ51O1Q4YQ51O1Q4ZQ51O1Q4[Q51O1Q4\Q51O1Q4]Q51O1Q4^Q51O1Q4_Q51O1Q4`Q51O1Q4aQ51O1Q4bQ51O1Q4cQ51O1Q4dQ51O1Q4eQ51O1Q4fQ51O1Q4gQ51O1Q4hQ51O1Q4iQ51O1Q4jQ51O1Q4kQ51O1Q4lQ51O1Q4mQ51O1Q4nQ51O1Q4oQ51O1Q4pQ51O1Q4qQ51O1Q4rQ51O1Q4sQ51O1Q4tQ51O1Q4uQ51O1Q4vQ51O1Q4wQ51O1Q4xQ51O1Q4yQ51O1Q4zQ51O1Q4{Q51O1Q4|Q51O1Q14Q51O1OrS53O1Q1^Q53O1Q4@Q53O1fTQ16Q53O1Q4AQ53O1Q4BQ53O1Q4CQ53O1Q4DQ53O1Q4EQ53O1Q4FQ53O1Q4GQ53O1Q4HQ53O1Q4IQ53O1Q4JQ53O1Q4KQ53O1Q4LQ53O1Q4MQ53O1Q4NQ53O1Q4OQ53O1Q4PQ53O1Q4QQ53O1Q4RQ53O1Q4SQ53O1Q4TQ53O1Q4UQ53O1Q4VQ53O1Q4WQ53O1Q4XQ53O1Q4YQ53O1Q4ZQ53O1Q4[Q53O1Q4\Q53O1Q4]Q53O1Q4^Q53O1Q4_Q53O1Q4`Q53O1Q4aQ53O1Q4bQ53O1Q4cQ53O1Q4dQ53O1Q4eQ53O1Q4fQ53O1Q4gQ53O1Q4hQ53O1Q4iQ53O1Q4jQ53O1Q4kQ53O1Q4lQ53O1Q4mQ53O1Q4nQ53O1Q4oQ53O1Q4pQ53O1Q4qQ53O1Q4rQ53O1Q4sQ53O1Q4tQ53O1Q4uQ53O1Q4vQ53O1Q4wQ53O1Q4xQ53O1Q4yQ53O1Q4zQ53O1Q4{Q53O1Q4|Q53O1Q14Q53O1OrO1O1Q3KO2pB1000pB1000O2O2eQ1DQ1EQ1AQ1OQ14Q3GO1S54O1Q3NO3Q1DQ11Q13Q54O1Q3DO2Q3RQ3SQ17Q13Q14Q1GQ1HQ1IQ1?f[O1fPO2Q52O2fTO2O1O1Q3KO2pB1000pB1000O2O2eQ1FfYO1fJO6i2G2BLpB212Gi2H3_H2pB012Hi2I4HlenpB012If1f0O2n2011000000121000000i2J1HpB012Ji2K3_H1pB012Kf1f0O2n2011000000121000000pB012Ji2L3EaopB012Lf1f0O2n2011000000121000000pB012Ji2M3EaipB012Mf1f0O2n2011000000121000000pB012Ji2N3_H0pB012Nf1f0O2n2011000000121000000pB012Ji2O2_HpB012Of1f0O2n2011000000121000000pB012Ji2P1EpB012Pf1f0O2n2011000000121000000pB012JpB0120f1f0O2i2Q1xn201100000012112Q000pB012JpB0121f1f0O2n201100000012112Q000i2R2SHpB212Ri2S3P32pB012Si2T2P0pB012Ti2U2A0pB012Ui2V1spB012Vo").
Qed.

Section StoredP.
  Variable c0 : cstrm.
Variable s0 : deflate_state.
Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation SI := (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL2.RefDeflSafeL0.SI c0 s0).

  
  Lemma trip_prog : forall t mb, SI t -> sb_broke t flush mb = false ->
    let t' := st_trip t flush in
    SI t' /\ cs_avail_in (ds_strm t') <= cs_avail_in (ds_strm t) /\ cs_avail_out (ds_strm t') < cs_avail_out (ds_strm t).
  Proof.
    intros t mb HS Hb t'. subst t'. pose proof HS as (HDC & HK & Hm & Hst & Ho & Hp).
    pose proof (SI_facts c0 s0 HC0 t HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & Hins & Hinsw & Hhw).
    unfold sb_broke in Hb. apply Bool.orb_false_iff in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb.
    pose proof (sb_len_range t ltac:(clear - Hai; lia) Hb) as (Rl1 & Rl2 & Rl3).
    pose proof (sb_len1_eq t ltac:(clear - Hai; lia)) as (_ & _ & Rl4).
    pose proof (sb_hdr_eq t ltac:(clear - Hbv; lia)) as [Ehdr Hh5].
    assert (Eleft : sb_left t = ds_strstart t - ds_block_start t) by (unfold sb_left; apply wrap32_id; clear - Hbs Hstr Sw; lia).
    unfold st_trip.
    pose proof (emit_stage c0 s0 flush HC0 t HS Hb) as E. cbv zeta in E. destruct E as (HS3 & ESF3 & ELZ3 & Ebs3 & Eao3 & Eai3 & Eni3 & Ein3).
    pose proof (LZS_fields _ _ ELZ3) as (Ew3 & Estr3 & _).
    set (t3 := st_emit1 t flush) in *. clearbody t3.
    unfold st_copy. rewrite Eleft in Rl4 |- *.
    destruct (Z.eqb_spec (ds_strstart t - ds_block_start t) 0) as [L0|L0]; cbn [negb fst snd].
    - destruct (Z.eq_dec (sb_len t) 0) as [N0|N0].
      + rewrite N0. unfold st_rdo. cbn [negb Z.eqb]. split; [exact HS3|]. rewrite Eai3, Eao3, Ehdr. clear - Hh5. lia.
      + pose proof (rdo_stage c0 s0 HC0 t3 (sb_len t) HS3 ltac:(rewrite Eai3; clear - Rl1 Rl3 Rl4 L0 N0; lia) ltac:(rewrite Eao3; exact Rl2)) as R. cbv zeta in R.
        destruct R as (HS5 & _ & _ & _ & Eao5 & Eai5 & _).
        split; [exact HS5|]. rewrite Eai5, Eao5, Eai3, Eao3, Ehdr. clear - Rl1 Hh5. lia.
    - set (l := lc_len (ds_strstart t - ds_block_start t) (sb_len t)).
      assert (Hl : 0 <= l <= sb_len t /\ l <= ds_strstart t - ds_block_start t /\ sb_len t - l <= cs_avail_in (ds_strm t)).
      { subst l. unfold lc_len. destruct (Z.ltb_spec (sb_len t) (ds_strstart t - ds_block_start t)) as [l0|l0]; clear - l0 Rl1 Rl3 Rl4 Hbs Hai; lia. }
      pose proof (lcopy_stage c0 s0 HC0 t3 l HS3 ltac:(clear - Hl; lia) ltac:(rewrite Ebs3, Estr3; clear - Hl; lia) ltac:(rewrite Eao3; clear - Hl Rl2; lia)) as C. cbv zeta in C.
      destruct C as (HS4 & _ & _ & _ & Eao4 & Eai4 & _).
      set (t4 := st_lcopy t3 l) in *. clearbody t4.
      destruct (Z.eq_dec (sb_len t - l) 0) as [N0|N0].
      + rewrite N0. unfold st_rdo. cbn [negb Z.eqb]. split; [exact HS4|]. rewrite Eai4, Eao4, Eai3, Eao3, Ehdr. clear - Hh5 Hl. lia.
      + pose proof (rdo_stage c0 s0 HC0 t4 (sb_len t - l) HS4 ltac:(rewrite Eai4, Eai3; clear - Hl N0; lia) ltac:(rewrite Eao4, Eao3; clear - Hl Rl2; lia)) as R. cbv zeta in R.
        destruct R as (HS5 & _ & _ & _ & Eao5 & Eai5 & _).
        split; [exact HS5|]. rewrite Eai5, Eao5, Eai4, Eao4, Eai3, Eao3, Ehdr. clear - Hl Hh5 Rl1. lia.
  Qed.

  
  Lemma loop_prog : forall fuel t mb, SI t ->
    let r := deflate_stored_loop fuel t flush mb in
    SI (fst r) /\ cs_avail_in (ds_strm (fst r)) <= cs_avail_in (ds_strm t) /\ cs_avail_out (ds_strm (fst r)) <= cs_avail_out (ds_strm t).
  Proof.
    induction fuel as [|f IH]; intros t mb HS r; subst r.
    - cbn [deflate_stored_loop fst]. split; [exact HS | lia].
    - rewrite sloop_S'. destruct (sb_broke t flush mb) eqn:Hb; [cbn [fst]; split; [exact HS | lia]|].
      pose proof (trip_prog t mb HS Hb) as T. cbv zeta in T. destruct T as (HS1 & Hai1 & Hao1).
      destruct (sb_lastv t flush =? 0).
      + pose proof (IH (st_trip t flush) mb HS1) as T. cbv zeta in T. destruct T as (HS2 & Hai2 & Hao2). split; [exact HS2 | lia].
      + cbn [fst]. split; [exact HS1 | lia].
  Qed.

  
  Lemma loop_last : forall fuel t mb, flush <> Z_FINISH -> snd (deflate_stored_loop fuel t flush mb) = 0.
  Proof.
    induction fuel as [|f IH]; intros t mb Hnf.
    - reflexivity.
    - rewrite sloop_S'. destruct (sb_broke t flush mb); [reflexivity|].
      rewrite (sb_lastv_nf t flush Hnf). cbn [Z.eqb]. apply IH. exact Hnf.
  Qed.

  
  Lemma loop_facts : forall f t mb, SI t ->
    let r := deflate_stored_loop (S f) t flush mb in
    SI (fst r) /\ cs_avail_in (ds_strm (fst r)) <= cs_avail_in (ds_strm t)
    /\ (cs_avail_out (ds_strm (fst r)) < cs_avail_out (ds_strm t) \/ (fst r = t /\ snd r = 0))
    /\ (snd r <> 0 -> flush = Z_FINISH).
  Proof.
    intros f t mb HS r. subst r. rewrite sloop_S'.
    destruct (sb_broke t flush mb) eqn:Hb.
    - cbn [fst snd]. split; [exact HS|]. split; [lia|]. split; [right; split; reflexivity|]. intros X. exfalso. exact (X eq_refl).
    - pose proof (trip_prog t mb HS Hb) as T. cbv zeta in T. destruct T as (HS1 & Hai1 & Hao1).
      destruct (Z.eqb_spec (sb_lastv t flush) 0) as [El|El].
      + pose proof (loop_prog f (st_trip t flush) mb HS1) as T. cbv zeta in T. destruct T as (HS2 & Hai2 & Hao2).
        split; [exact HS2|]. split; [lia|]. split; [left; lia|].
        intros Hl. destruct (Z.eq_dec flush Z_FINISH) as [F|F]; [exact F|]. exfalso. apply Hl. apply loop_last. exact F.
      + cbn [fst snd]. split; [exact HS1|]. split; [lia|]. split; [left; lia|].
        intros _. destruct (Z.eq_dec flush Z_FINISH) as [F|F]; [exact F|]. exfalso. apply El. apply sb_lastv_nf. exact F.
  Qed.

  
  Lemma slide3_bs : forall t have,
    let r := st_slide3 t have in
    (fst r = t /\ snd r = have /\ ((have <? cs_avail_in (ds_strm t)) && (ds_w_size t <=? ds_block_start t)) = false)
    \/ (ds_block_start (fst r) = ds_block_start t - ds_w_size t /\ ((have <? cs_avail_in (ds_strm t)) && (ds_w_size t <=? ds_block_start t)) = true).
  Proof.
    intros t have r. subst r. unfold st_slide3.
    destruct ((have <? cs_avail_in (ds_strm t)) && (ds_w_size t <=? ds_block_start t)) eqn:C.
    - right. split; [| reflexivity]. cbv zeta. cbn [fst]. dsred.
      destruct (ds_matches t <? 2); dsred; destruct (ds_strstart t - ds_w_size t <? ds_insert t); dsred; reflexivity.
    - left. cbn [fst snd]. repeat split; reflexivity.
  Qed.

  
  Lemma final_prog : forall t, SI t ->
    let r := st_final t flush in
    cs_avail_in (ds_strm (fst r)) = cs_avail_in (ds_strm t)
    /\ cs_avail_out (ds_strm (fst r)) <= cs_avail_out (ds_strm t)
    /\ ((t_mb t <= ds_strstart t - ds_block_start t \/ (flush = Z_FINISH /\ cs_avail_in (ds_strm t) = 0)) ->
        0 < cs_avail_out (ds_strm t) -> cs_avail_out (ds_strm (fst r)) < cs_avail_out (ds_strm t))
    /\ (snd r = finish_started \/ snd r = need_more).
  Proof.
    intros t HS r. subst r. pose proof HS as (HDC & HK & Hm & Hst & Ho & Hp).
    pose proof (SI_facts c0 s0 HC0 t HS) as (D & X & V & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & Hins & Hinsw & Hhw).
    unfold st_final. cbv zeta.
    assert (Hleft : wrap32 (ds_strstart t - ds_block_start t) = ds_strstart t - ds_block_start t) by (apply wrap32_id; clear - Hbs Hstr Sw; lia).
    rewrite Hleft.
    pose proof (t_have_eq t ltac:(clear - Hbv; lia) ltac:(rewrite Epbs; clear - Sl; lia)) as (Eh & Rh & Rhdr).
    assert (Hmb : t_mb t <= t_have t /\ t_mb t <= ds_w_size t) by (unfold t_mb; split; [apply MIN_le_l | apply MIN_le_r]).
    match goal with |- context [if ?c then _ else (t, need_more)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [lia|]. split; [| right; reflexivity].
        intros HC Hao0. exfalso. apply orb_false_iff in Hcond as [C1 C2]. apply Z.leb_gt in C1.
        destruct HC as [HC|[HF0 Hai0]]; [clear - HC C1; lia|].
        rewrite HF0, Hai0 in C2.
        replace (Z_FINISH =? Z_FINISH) with true in C2 by reflexivity.
        replace (negb (Z_FINISH =? Z_NO_FLUSH)) with true in C2 by reflexivity.
        rewrite orb_true_r in C2. change (0 =? 0) with true in C2. cbn [andb] in C2.
        apply Z.leb_gt in C2. clear - C1 C2 Hmb. lia. }
    set (len := MIN (ds_strstart t - ds_block_start t) (t_have t)).
    assert (Hlen : 0 <= len <= t_have t) by (subst len; split; [apply MIN_nonneg; [clear - Hbs; lia | clear - Rh; lia] | apply MIN_le_r]).
    set (last := if (flush =? Z_FINISH) && (cs_avail_in (ds_strm t) =? 0) && (len =? ds_strstart t - ds_block_start t) then 1 else 0). clearbody last.
    pose proof (k_tr_stored_block ds_strm true true keeps_strm eq_refl t (Some (ds_block_start t)) len last) as Est1.
    pose proof (tr_stored_block_pending t (Some (ds_block_start t)) len last) as Ep1.
    pose proof (bi_windup_pending_mono (send_bits t (Z.shiftl STORED_BLOCK 1 + last) 3)) as B1.
    pose proof (send_bits_pending_mono t (Z.shiftl STORED_BLOCK 1 + last) 3) as B2.
    set (X1 := tr_stored_block t (Some (ds_block_start t)) len last) in *. clearbody X1.
    set (X2 := set_block_start X1 (ds_block_start X1 + len)).
    assert (Est2 : ds_strm X2 = ds_strm t) by (subst X2; dsred; exact Est1).
    assert (Ep2 : ds_pending X2 = ds_pending X1) by (subst X2; dsred; reflexivity).
    clearbody X2.
    pose proof (flush_pending_avail X2 ltac:(rewrite Est2; clear - Hao; lia) ltac:(rewrite Ep2, Ep1; clear - B1 B2 Hp Hlen; lia)
                  ltac:(rewrite Ep2, Ep1; clear - B1 B2 Hp Hlen Rh; lia)) as (Fai & Fao & Fdec).
    cbn [fst snd]. rewrite Fai, Est2. split; [reflexivity|]. split; [rewrite <- Est2; exact Fao|].
    split; [| destruct (negb (last =? 0)); [left | right]; reflexivity].
    intros _ Hao0. rewrite <- Est2. apply Fdec; [rewrite Ep2, Ep1; clear - B1 B2 Hp Hlen; lia | rewrite Est2; exact Hao0].
  Qed.
End StoredP.

Lemma deflate_stored_prog : forall c0 s flush, C0OK' c0 -> OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL2.RefDeflSafeL0.SI c0 s s -> HF flush s -> 0 < cs_avail_out (ds_strm s) ->
  BPOST flush s (deflate_stored s flush).
Proof.
  intros c0 s flush HC0 HS HH Hao0. pose proof (c0'_ok _ HC0) as HC0w.
  pose proof HS as (HDC & _ & Hm & Hst & _ & Hp). pose proof HDC as [[D X] V].
  pose proof (SI_facts c0 s HC0 s HS) as (_ & _ & _ & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & _).
  rewrite deflate_stored_eq. cbv zeta.
  set (mb := wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))). clearbody mb.
  set (fuel := Z.to_nat (cs_avail_out (ds_strm s) + 1)).
  destruct fuel as [|f] eqn:Ef.
  { exfalso. subst fuel. clear - Ef Hao0. lia. }
  clear Ef.
  pose proof (loop_facts c0 s flush HC0 f s mb HS) as LF. cbv zeta in LF. destruct LF as (HSL & HaiL & Hprog & Hlast).
  set (sL := fst (deflate_stored_loop (S f) s flush mb)) in *. clearbody sL.
  set (last := snd (deflate_stored_loop (S f) s flush mb)) in *. clearbody last.
  pose proof (SI_facts c0 s HC0 sL HSL) as (DL & XL & VL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HaiL2 & _).
  assert (Eused : wrap32 (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)) = cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))
    by (apply wrap32_id; clear - HaiL Hai HaiL2; lia).
  rewrite Eused.
  pose proof (sv_inlen _ _ V) as Il. pose proof (sv_inlen _ _ VL) as IlL. pose proof (sv_nin _ _ V) as Ni.
  pose proof (wupd_stage c0 s HC0 sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)) HSL ltac:(clear - HaiL Il IlL Ni; lia)) as W. cbv zeta in W.
  destruct W as (HSW & EstrmW & HbsW).
  set (sW := st_wupd sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))) in *. clearbody sW.
  pose proof (hw_stage c0 s HC0 sW HSW) as (HS2 & Estrm2 & Estr2 & Ebs2 & Ewsz2 & Ews2 & _).
  set (s2 := hw_st sW) in *. clearbody s2.
  pose proof (SI_facts c0 s HC0 s2 HS2) as (D2 & X2 & V2 & Sw2 & _ & _ & Hl02 & Hbs2 & _ & _ & Hstr2 & Ewsz2' & _ & _ & _ & _ & _ & Hai2 & _).
  destruct (Z.eqb_spec last 0) as [El|El]; cbn [negb].
  2:{ unfold BPOST; cbn [fst snd]. split; [intros HH'; discriminate HH'|]. split; [intros _; exact (Hlast El)|]. intros [HH'|HH']; discriminate HH'. }
  match goal with |- context [if ?c then (s2, block_done) else _] => destruct c eqn:Hcond end.
  { exfalso. destruct HH as [F|[F _]]; rewrite F in Hcond; cbn in Hcond; discriminate Hcond. }
  clear Hcond.
  assert (Ehave : wrap32 (ds_window_size s2 - ds_strstart s2) = 2 * ds_w_size s2 - ds_strstart s2) by (rewrite Ewsz2'; apply wrap32_id; clear - Hstr2 Hbs2 Sw2; lia).
  rewrite Ehave.
  pose proof (slide3_stage c0 s HC0 s2 _ HS2 eq_refl) as SL3. cbv zeta in SL3. destruct SL3 as (HS3 & Estrm3 & Ehave3 & Ews3).
  pose proof (slide3_bs s2 (2 * ds_w_size s2 - ds_strstart s2)) as SB. cbv zeta in SB.
  destruct (st_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2)) as [s3 have]. cbn [fst snd] in *.
  pose proof (SI_facts c0 s HC0 s3 HS3) as (_ & _ & _ & _ & _ & _ & _ & Hbs3 & _ & _ & Hstr3 & _ & _ & _ & _ & _ & _ & Hai3 & _).
  assert (Hfm : 0 <= fmin have (cs_avail_in (ds_strm s3)) <= cs_avail_in (ds_strm s3) /\ fmin have (cs_avail_in (ds_strm s3)) <= 2 * ds_w_size s3 - ds_strstart s3).
  { unfold fmin. rewrite Ehave3, Ews3. destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) (2 * ds_w_size s2 - ds_strstart s3)) as [l|l]; clear - l Hai3 Hstr3 Hbs3 Ews3; lia. }
  pose proof (fillw_stage c0 s HC0 s3 (fmin have (cs_avail_in (ds_strm s3))) HS3 (proj1 Hfm) (proj2 Hfm)) as FW. cbv zeta in FW.
  destruct FW as (HS4 & Estr4 & Ebs4 & Ews4 & Eai4 & Eao4 & _).
  set (n := fmin have (cs_avail_in (ds_strm s3))) in *.
  assert (Hn : n = 0 -> cs_avail_in (ds_strm s3) = 0 \/ (have = 0 /\ 0 < cs_avail_in (ds_strm s3))).
  { subst n. unfold fmin. destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) have) as [l|l]; intros E0; [left; exact E0|].
    destruct (Z.eq_dec (cs_avail_in (ds_strm s3)) 0) as [A|A]; [left; exact A | right; split; [exact E0 | clear - A Hai3; lia]]. }
  clearbody n.
  set (s4 := st_fillw s3 n) in *. clearbody s4.
  pose proof (hw_stage c0 s HC0 s4 HS4) as (HS5 & Estrm5 & Estr5 & Ebs5 & _ & Ews5 & _).
  set (s5 := hw_st s4) in *. clearbody s5.
  pose proof (final_prog c0 s flush HC0 s5 HS5) as FN. cbv zeta in FN. destruct FN as (Eaif & Haof & Hdecf & Hbsf).
  destruct (st_final s5 flush) as [sf bs]. cbn [fst snd] in *.
  unfold BPOST; cbn [fst snd].
  split; [destruct Hbsf as [-> | ->]; intros HH'; discriminate HH'|].
  split; [destruct Hbsf as [-> | ->]; intros HH'; discriminate HH'|].
  intros _.
  assert (Eai5 : cs_avail_in (ds_strm s5) = cs_avail_in (ds_strm sL) - n).
  { rewrite Estrm5, Eai4, Estrm3, Estrm2, EstrmW. reflexivity. }
  assert (Eao5 : cs_avail_out (ds_strm s5) = cs_avail_out (ds_strm sL)).
  { rewrite Estrm5, Eao4, Estrm3, Estrm2, EstrmW. reflexivity. }
  destruct Hprog as [Hlt | [EsL _]].
  - right; right. rewrite <- Eao5 in Hlt. clear - Hlt Haof. lia.
  - subst sL.
    destruct (Z.eq_dec n 0) as [N0|N0].
    2:{ right; left. rewrite Eaif, Eai5. clear - N0 Hfm. lia. }
    right; right.
    assert (Hao5 : 0 < cs_avail_out (ds_strm s5)) by (rewrite Eao5; exact Hao0).
    rewrite <- Eao5. apply Hdecf; [| exact Hao5].
    destruct (Hn N0) as [A0 | [Hv0 Aip]].
    + 
      right. destruct HH as [F|[F Aip]]; [| exfalso; rewrite Estrm3, Estrm2, EstrmW in A0; clear - A0 Aip; lia].
      split; [exact F|]. rewrite Eai5, N0. rewrite Estrm3, Estrm2, EstrmW in A0. clear - A0. lia.
    + 
      left. rewrite Estr5, Ebs5, Estr4, Ebs4, N0, Z.add_0_r.
      assert (Hmb5 : t_mb s5 <= ds_w_size s5) by (unfold t_mb; apply MIN_le_r).
      rewrite Ews5, Ews4 in Hmb5.
      assert (Hbs3w : ds_block_start s3 <= ds_w_size s3).
      { rewrite Ews3. destruct SB as [(Es3 & Ehv & C) | (Ebs3' & C)].
        - subst s3. apply andb_false_iff in C. destruct C as [C|C].
          + apply Z.ltb_ge in C. exfalso. clear - C Hv0 Aip Ehv. subst have. lia.
          + apply Z.leb_gt in C. clear - C. lia.
        - rewrite Ebs3'. clear - Hbs2 Hstr2. lia. }
      clear - Hmb5 Hbs3w Ehave3 Hv0 Ews3. lia.
Qed.






Local Notation Hst := stored_bf_spec.
Local Notation Hhf := (huff_bf_spec FB_CALL_ok).
Local Notation Hrl := (rle_bf_spec FB_CALL_ok).
Local Notation Hfa := (fast_bf_spec FB_CALL_ok).
Local Notation Hsl := (slow_bf_spec FB_CALL_ok).



Lemma strategy_put_byte : forall s b, ds_strategy (put_byte s b) = ds_strategy s. Proof. reflexivity. Qed.
Lemma strategy_putShortMSB : forall s w, ds_strategy (putShortMSB s w) = ds_strategy s.
Proof. intros s w. unfold putShortMSB. rewrite !strategy_put_byte. reflexivity. Qed.
Lemma strstart_putShortMSB : forall s w, ds_strstart (putShortMSB s w) = ds_strstart s. Proof. reflexivity. Qed.
Lemma strategy_set_status : forall s v, ds_strategy (set_status s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma strategy_set_strm : forall s v, ds_strategy (set_strm s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma strategy_zhdr_st : forall s, ds_strategy (zhdr_st s) = ds_strategy s.
Proof.
  intros s. unfold zhdr_st. cbv zeta. rewrite !strstart_putShortMSB, strategy_set_status, strategy_set_strm.
  destruct (negb _); rewrite !strategy_putShortMSB; reflexivity.
Qed.
Lemma strategy_gzhdr_st : forall s, ds_strategy (gzhdr_st s) = ds_strategy s.
Proof. intros s. unfold gzhdr_st. cbv zeta. rewrite strategy_set_status, !strategy_put_byte, strategy_set_strm. reflexivity. Qed.
Lemma strategy_flush_pending : forall c0 s, C0OK c0 -> DC c0 s -> ds_strategy (flush_pending s) = ds_strategy s.
Proof.
  intros c0 s HC0 HDC. destruct (DC_flush_pending c0 s HC0 HDC) as (_ & _ & _ & C2 & _).
  pose proof (dx_core2_fields _ _ C2) as (_ & _ & _ & _ & _ & E & _). exact E.
Qed.


Lemma dmode_strategy0 : forall s, ds_strategy s = 0 -> dmode s = 0 \/ dmode s = 3 \/ dmode s = 4.
Proof.
  intros s Hsg. unfold dmode. rewrite Hsg. change (0 =? Z_HUFFMAN_ONLY) with false. change (0 =? Z_RLE) with false.
  destruct (ds_level s =? 0); [left; reflexivity|]. destruct (ds_level s <=? 3); [right; left | right; right]; reflexivity.
Qed.


Lemma ao_mono : forall c0 a b, SV c0 a -> SV c0 b -> OUTLE a b -> cs_avail_out (ds_strm b) <= cs_avail_out (ds_strm a).
Proof.
  intros c0 a b Va Vb Ho. pose proof (sv_out _ _ Va) as A. pose proof (sv_out _ _ Vb) as B. pose proof (OUTLE_len _ _ Ho) as L.
  unfold zlen in A, B. lia.
Qed.

Section CoreP.
  Variable c0 : cstrm.
Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Local Notation ST := (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI4.ST c0 s0).

  
  Definition HFc (flush : Z) : Prop := flush = Z_FINISH \/ (flush = Z_NO_FLUSH /\ 0 < cs_avail_in c0).

  
  Definition PRG (s : deflate_state) : Prop :=
    0 < cs_avail_out c0
    /\ (cs_avail_out (ds_strm s) = 0 \/ cs_avail_in (ds_strm s) < cs_avail_in c0 \/ cs_avail_out (ds_strm s) < cs_avail_out c0).

  Definition RES (r : deflate_state * Z) : Prop := ST (fst r) /\ (snd r = Z_OK -> PRG (fst r)).

  Lemma ST_aout_le : forall s, ST s -> 0 <= cs_avail_out (ds_strm s) <= cs_avail_out c0.
  Proof.
    intros s [[[D X] V] K]. pose proof (sv_out _ _ V) as A. pose proof (sv_aout _ _ V) as B. pose proof (c0_out _ HC0w) as O0.
    rewrite O0 in A. unfold zlen in A. cbn [length Z.of_nat] in A. pose proof (Zle_0_nat (length (cs_out_rev (ds_strm s)))). lia.
  Qed.

  Lemma RES_noprog : forall s rc, ST s -> rc <> Z_OK -> RES (s, rc).
  Proof. intros s rc HS Hrc. split; [exact HS | intros E; exfalso; exact (Hrc E)]. Qed.
  Lemma RES_err : forall s e, ST s -> e <> Z_OK -> RES (err_return s e).
  Proof. intros s e HS He. split; [exact (ST_err_return c0 s0 s e HS) | cbn [snd err_return]; intros E; exfalso; exact (He E)]. Qed.

  
  Lemma blocks_prog : forall s flush, ST s -> ds_pending s = 0 -> ds_strategy s = 0 -> 0 <= flush <= 5 -> HFc flush ->
    cs_avail_in (ds_strm s) = cs_avail_in c0 -> 0 < cs_avail_out c0 ->
    (ds_status s = FINISH_STATE -> cs_avail_in (ds_strm s) = 0) ->
    let r := deflate_blocks s flush in
    ST (fst r)
    /\ (snd r = Some Z_OK -> PRG (fst r))
    /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE) /\ (flush <> Z_FINISH -> PRG (fst r))).
  Proof.
    intros s flush HS Hp Hsg Hfl HH Eai Hao0 Hfin r. subst r. pose proof HS as [H K]. pose proof H as [[D X] V].
    unfold deflate_blocks.
    match goal with |- context [if ?c then _ else (s, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [exact HS|]. split; [intros HH'; discriminate HH'|]. intros _. split; [exact Hp|].
        apply orb_false_iff in Hcond as [Hcond C3]. apply orb_false_iff in Hcond as [C1 C2].
        split.
        - intros Hf. apply andb_false_iff in C3. destruct C3 as [C3|C3].
          + exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
          + destruct (Z.eqb_spec (ds_status s) FINISH_STATE); [assumption | discriminate C3].
        - intros Hnf. exfalso. destruct HH as [F|[F Hai]]; [exact (Hnf F)|].
          destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A|A]; [| discriminate C1]. rewrite Eai in A. clear - A Hai. lia. }
    assert (Hst0 : ds_status s <> FINISH_STATE).
    { intros Ef. rewrite (Hfin Ef), (dx_fin _ X Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    assert (HHs : HF flush s) by (destruct HH as [F|[F Hai]]; [left; exact F | right; split; [exact F | rewrite Eai; exact Hai]]).
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s0 HC0 s flush HS Hp Hst0 Hfl) as [_ HPOST].
    assert (PRE : BFPRE c0 s flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | exact Hfl]).
    assert (HB : 0 < cs_avail_out (ds_strm s) -> BPOST flush s (run_compress_func s flush)).
    { intros Hao. rewrite run_compress_func_dmode.
      destruct (dmode_strategy0 s Hsg) as [Em|[Em|Em]]; rewrite Em.
      - apply (deflate_stored_prog c0 s flush HC0); [| exact HHs | exact Hao].
        split; [exact H|]. split; [reflexivity|]. split; [exact Em|]. split; [exact Hst0|]. split; [apply OUTLE_refl | exact Hp].
      - apply (deflate_fast_prog c0 s flush HC0); [| exact HHs].
        split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Em|]. split; [exact Hst0 | apply OUTLE_refl].
      - apply (deflate_slow_prog c0 s flush HC0); [| exact HHs].
        split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Em|]. split; [exact Hst0 | apply OUTLE_refl]. }
    destruct (run_compress_func s flush) as [s1 bst]. cbv beta iota zeta.
    unfold BFPOST in HPOST. cbn [fst snd] in HPOST. destruct HPOST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof H1 as [[D1 X1] V1].
    pose proof (ao_mono c0 s s1 V V1 O1) as AO1. pose proof (ST_aout_le s HS) as AOs. pose proof (ST_aout_le s1 HS1) as AOs1.
    unfold BPOST in HB. cbn [fst snd] in HB.
    set (s2 := if block_state_eqb bst finish_started || block_state_eqb bst finish_done then set_status s1 FINISH_STATE else s1) in *.
    assert (HS2 : ST s2 /\ ds_pending s2 = ds_pending s1 /\ ds_strm s2 = ds_strm s1
                  /\ (block_state_eqb bst finish_started || block_state_eqb bst finish_done = true -> ds_status s2 = FINISH_STATE)
                  /\ (block_state_eqb bst finish_started || block_state_eqb bst finish_done = false -> s2 = s1)).
    { subst s2. destruct (block_state_eqb bst finish_started || block_state_eqb bst finish_done) eqn:Eb.
      - assert (Hl : ds_lookahead s1 = 0).
        { apply Pfin. destruct bst; cbn in Eb; try discriminate Eb; [left | right]; reflexivity. }
        destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity) ltac:(intros _; exact Hl)) as (H2 & K2 & S2).
        split; [split; [exact H2 | rewrite K2, K1; exact K]|].
        split; [reflexivity|]. split; [exact S2|]. split; [intros; reflexivity | intros HH'; discriminate HH'].
      - split; [exact HS1|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros HH'; discriminate HH' | intros; reflexivity]. }
    clearbody s2. destruct HS2 as (HS2 & P2 & S2 & Fin2 & NFin2).
    destruct (block_state_eqb bst need_more || block_state_eqb bst finish_started) eqn:Enm.
    { assert (Hnm : bst = need_more \/ bst = finish_started) by (destruct bst; cbn in Enm; try discriminate Enm; [left | right]; reflexivity).
      assert (HP : PRG s2).
      { split; [exact Hao0|]. rewrite S2.
        destruct (Z.eq_dec (cs_avail_out (ds_strm s)) 0) as [A0|A0].
        - left. clear - A0 AO1 AOs1. lia.
        - destruct (HB ltac:(clear - A0 AOs; lia)) as (_ & _ & HB3). destruct (HB3 Hnm) as [B|[B|B]].
          + left; exact B.
          + right; left. rewrite <- Eai. exact B.
          + right; right. clear - B AOs. lia. }
      cbn [fst snd]. destruct (cs_avail_out (ds_strm s2) =? 0).
      - split; [apply (ST_set_last_flush c0 s0); [exact HS2 | lia]|]. split; [intros _; exact HP | intros HH'; discriminate HH'].
      - split; [exact HS2|]. split; [intros _; exact HP | intros HH'; discriminate HH']. }
    destruct (block_state_eqb bst block_done) eqn:Ebd.
    + assert (Eb : bst = block_done) by (destruct bst; cbn in Ebd; try discriminate Ebd; reflexivity). subst bst.
      
      assert (A0 : cs_avail_out (ds_strm s) = 0).
      { destruct (Z.eq_dec (cs_avail_out (ds_strm s)) 0) as [A0|A0]; [exact A0|]. exfalso.
        destruct (HB ltac:(clear - A0 AOs; lia)) as (HB1 & _). exact (HB1 eq_refl). }
      destruct (Pbd eq_refl) as (Hp1 & Hnf & Hma1). cbn in NFin2. rewrite (NFin2 eq_refl).
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & B3 & _).
      assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2, K1; exact K]).
      destruct (ST_flush_pending c0 s0 HC0 _ HSb) as (HSf & _).
      pose proof (DC_flush_pending c0 (bdone_st s1 flush) HC0w B1) as FP. cbv zeta in FP. destruct FP as (Bf & _ & Of & _).
      pose proof (ao_mono c0 (bdone_st s1 flush) (flush_pending (bdone_st s1 flush)) (proj2 B1) (proj2 Bf) Of) as AOf.
      rewrite B3 in AOf. pose proof (ST_aout_le _ HSf) as AOf0.
      match goal with |- context [flush_pending ?b] => replace b with (bdone_st s1 flush) by (unfold bdone_st; reflexivity) end.
      assert (HP : PRG (flush_pending (bdone_st s1 flush))) by (split; [exact Hao0 | left; clear - A0 AO1 AOf AOf0; lia]).
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [Ea|Ea]; cbn [fst snd].
      * split; [apply (ST_set_last_flush c0 s0); [exact HSf | lia]|]. split; [intros _; exact HP | intros HH'; discriminate HH'].
      * exfalso. apply Ea. clear - A0 AO1 AOf AOf0. lia.
    + 
      assert (Eb : bst = finish_done) by (destruct bst; cbn in Enm, Ebd; try discriminate Enm; try discriminate Ebd; reflexivity). subst bst.
      cbn [fst snd]. split; [exact HS2|]. split; [intros HH'; discriminate HH'|].
      intros _. split; [rewrite P2; exact (Pfd eq_refl)|]. split; [intros _; apply Fin2; reflexivity|].
      intros Hnf. split; [exact Hao0|]. rewrite S2.
      destruct (Z.eq_dec (cs_avail_out (ds_strm s)) 0) as [A0|A0]; [left; clear - A0 AO1 AOs1; lia|].
      exfalso. destruct (HB ltac:(clear - A0 AOs; lia)) as (_ & HB2 & _). exact (Hnf (HB2 eq_refl)).
  Qed.

  
  Lemma trailer_prog : forall s, ST s -> ds_pending s = 0 -> ds_status s = FINISH_STATE -> 0 < ds_wrap s -> 0 < cs_avail_out c0 ->
    RES (deflate_trailer s).
  Proof.
    intros s HS Hp Hfs Hw Hao0. pose proof HS as [H K].
    destruct (finish_stage c0 s0 HC0 Hs0 D0 s Z_FINISH HS Hp ltac:(unfold Z_FINISH; lia) ltac:(intros _; exact Hfs)) as [_ HT].
    pose proof (HT eq_refl Hw) as HSt.
    split; [exact HSt|].
    revert HSt. rewrite deflate_trailer_eq. cbv zeta.
    destruct (trailer_facts c0 s H Hp) as ((Ht & _ & _) & Kt & _).
    assert (HSh : ST (trailer_st s)) by (split; [exact Ht | rewrite Kt; exact K]).
    destruct (ST_flush_pending c0 s0 HC0 _ HSh) as (HSf & _ & Hor & _).
    set (f := flush_pending (trailer_st s)) in *. clearbody f.
    intros _. cbn [fst snd].
    assert (Es : ds_strm (if 0 <? ds_wrap f then set_wrap f (- ds_wrap f) else f) = ds_strm f /\ ds_pending (if 0 <? ds_wrap f then set_wrap f (- ds_wrap f) else f) = ds_pending f).
    { destruct (0 <? ds_wrap f); dsred; split; reflexivity. }
    destruct Es as [Es Ep]. rewrite Ep. intros Hrc.
    destruct (Z.eqb_spec (ds_pending f) 0) as [P0|P0]; [cbn in Hrc; discriminate Hrc|].
    split; [exact Hao0|]. left. rewrite Es. destruct Hor as [X|X]; [exfalso; exact (P0 X) | exact X].
  Qed.

  
  Definition core_fin (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_blocks s flush in
    match r with Some rc => (s, rc) | None =>
    if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
    else if Z.leb (ds_wrap s) 0 then (s, Z_STREAM_END)
    else deflate_trailer s
    end.

  Lemma fin_prog : forall s flush, ST s -> ds_pending s = 0 -> ds_strategy s = 0 -> 0 <= flush <= 5 -> HFc flush ->
    cs_avail_in (ds_strm s) = cs_avail_in c0 -> 0 < cs_avail_out c0 ->
    (ds_status s = FINISH_STATE -> cs_avail_in (ds_strm s) = 0) ->
    RES (core_fin s flush).
  Proof.
    intros s flush HS Hp Hsg Hfl HH Eai Hao0 Hfin.
    pose proof (blocks_prog s flush HS Hp Hsg Hfl HH Eai Hao0 Hfin) as B. cbv zeta in B. destruct B as (HSr & HZ & HN).
    unfold core_fin. destruct (deflate_blocks s flush) as [b r]. cbn [fst snd] in HSr, HZ, HN.
    destruct r as [rc|].
    { split; [exact HSr | cbn [fst snd]; intros ->; exact (HZ eq_refl)]. }
    destruct (HN eq_refl) as (Hpb & Hfs & Hnf).
    destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; cbn [negb].
    2:{ split; [exact HSr | cbn [fst snd]; intros _; exact (Hnf F)]. }
    destruct (Z.leb_spec (ds_wrap b) 0) as [W|W].
    { apply RES_noprog; [exact HSr | intros X; discriminate X]. }
    exact (trailer_prog b HSr Hpb (Hfs F) W Hao0).
  Qed.

  
  Definition core_tail (s : deflate_state) (flush : Z) : deflate_state * Z :=
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    core_fin s flush
    end end.

  Lemma tail_prog : forall s flush, ST s -> ds_pending s = 0 -> ds_strategy s = 0 -> 0 <= flush <= 5 -> HFc flush ->
    cs_avail_in (ds_strm s) = cs_avail_in c0 -> 0 < cs_avail_out c0 ->
    RES (core_tail s flush).
  Proof.
    intros s flush HS Hp Hsg Hfl HH Eai Hao0. pose proof HS as [H K].
    unfold core_tail.
    destruct ((ds_status s =? FINISH_STATE) && negb (cs_avail_in (ds_strm s) =? 0)) eqn:Efa.
    { apply RES_err; [exact HS | intros X; discriminate X]. }
    assert (Hnf : ~ (ds_status s = FINISH_STATE /\ cs_avail_in (ds_strm s) <> 0)).
    { intros [A1 A2]. rewrite A1 in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0); [exact (A2 ltac:(assumption)) | discriminate Efa]. }
    cbv zeta.
    set (v := if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then set_status s BUSY_STATE else s).
    assert (HV : ST v /\ ds_pending v = 0 /\ ds_strategy v = 0 /\ cs_avail_in (ds_strm v) = cs_avail_in c0
                 /\ (ds_status v = FINISH_STATE -> ds_status s = FINISH_STATE)).
    { subst v. destruct ((ds_status s =? INIT_STATE) && (ds_wrap s =? 0)) eqn:E.
      - apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2.
        destruct (DC_set_status c0 s BUSY_STATE H ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia) ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (G1 & KG1 & _).
        split; [split; [exact G1 | rewrite KG1; exact K]|]. dsred. split; [exact Hp|]. split; [exact Hsg|]. split; [exact Eai|].
        unfold BUSY_STATE, FINISH_STATE. intros; lia.
      - split; [exact HS|]. split; [exact Hp|]. split; [exact Hsg|]. split; [exact Eai|]. intros X0; exact X0. }
    clearbody v. destruct HV as (HSv & Hpv & Hsgv & Aiv & Finv). pose proof HSv as [Hv Kv].
    
    destruct (Z.eqb_spec (ds_status v) INIT_STATE) as [Ei|Ei].
    - rewrite deflate_zlib_header_eq. cbv zeta.
      destruct (hdr_zlib c0 s0 HC0 Hs0 D0 v HSv Hpv Ei) as (_ & HSz & Stz & Horz & Aiz & _).
      pose proof (strategy_flush_pending c0 (zhdr_st v) HC0w (proj1 (proj1 (zhdr_facts c0 v Hv Hpv Ei)))) as Sgz.
      rewrite strategy_zhdr_st in Sgz.
      set (z := flush_pending (zhdr_st v)) in *. clearbody z.
      destruct (Z.eqb_spec (ds_pending z) 0) as [Pz|Pz]; cbn [negb].
      + rewrite Stz. change (BUSY_STATE =? GZIP_STATE) with false. cbv beta iota.
        apply fin_prog; [exact HSz | exact Pz | rewrite Sgz; exact Hsgv | exact Hfl | exact HH | rewrite Aiz; exact Aiv | exact Hao0 |].
        rewrite Stz. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      + split; [apply (ST_set_last_flush c0 s0); [exact HSz | lia]|]. cbn [fst snd]. intros _.
        split; [exact Hao0|]. left. dsred. destruct Horz as [X0|X0]; [exfalso; exact (Pz X0) | exact X0].
    - cbn [negb].
      
      destruct (Z.eqb_spec (ds_status v) GZIP_STATE) as [Eg|Eg].
      + rewrite deflate_gzip_header_eq. cbv zeta.
        destruct (hdr_gzip c0 s0 HC0 Hs0 D0 v HSv Hpv Eg) as (_ & HSz & Stz & Horz & Aiz & _).
        pose proof (strategy_flush_pending c0 (gzhdr_st v) HC0w (proj1 (proj1 (gzhdr_facts c0 v Hv Hpv Eg)))) as Sgz.
        rewrite strategy_gzhdr_st in Sgz.
        set (z := flush_pending (gzhdr_st v)) in *. clearbody z.
        destruct (Z.eqb_spec (ds_pending z) 0) as [Pz|Pz]; cbn [negb].
        * apply fin_prog; [exact HSz | exact Pz | rewrite Sgz; exact Hsgv | exact Hfl | exact HH | rewrite Aiz; exact Aiv | exact Hao0 |].
          rewrite Stz. unfold BUSY_STATE, FINISH_STATE. intros; lia.
        * split; [apply (ST_set_last_flush c0 s0); [exact HSz | lia]|]. cbn [fst snd]. intros _.
          split; [exact Hao0|]. left. dsred. destruct Horz as [X0|X0]; [exfalso; exact (Pz X0) | exact X0].
      + apply fin_prog; [exact HSv | exact Hpv | exact Hsgv | exact Hfl | exact HH | exact Aiv | exact Hao0 |].
        intros Ef. rewrite Aiv, <- Eai. destruct (Z.eq_dec (cs_avail_in (ds_strm s)) 0) as [A|A]; [exact A|]. exfalso. apply Hnf. split; [exact (Finv Ef) | exact A].
  Qed.

  
  Lemma core_prog : forall flush, ST s0 -> ds_strategy s0 = 0 -> 0 <= flush <= 5 -> HFc flush ->
    RES (deflate_core s0 flush).
  Proof.
    intros flush HS Hsg Hfl HH. pose proof HS as [H K]. pose proof H as [[D X] V].
    unfold deflate_core.
    destruct (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)) eqn:Echk.
    { apply RES_noprog; [exact HS | intros X0; discriminate X0]. }
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)).
    { apply RES_err; [exact HS | intros X0; discriminate X0]. }
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s0)) 0) as [Hao|Hao].
    { apply RES_err; [exact HS | intros X0; discriminate X0]. }
    assert (Hao0 : 0 < cs_avail_out c0) by (rewrite <- Hs0; pose proof (ST_aout_le s0 HS); lia).
    cbv zeta.
    pose proof (ST_set_last_flush c0 s0 s0 flush HS ltac:(lia)) as HSu.
    assert (Eu : ds_strm (set_last_flush s0 flush) = c0 /\ ds_pending (set_last_flush s0 flush) = ds_pending s0 /\ ds_strategy (set_last_flush s0 flush) = 0).
    { dsred. split; [exact Hs0 | split; [reflexivity | exact Hsg]]. }
    set (u := set_last_flush s0 flush) in *. clearbody u. destruct Eu as (Esu & Epu & Hsgu).
    pose proof HSu as [Hu Ku]. pose proof Hu as [[DWu Xu] Vu].
    destruct (Z.eqb_spec (ds_pending u) 0) as [Ep|Ep]; cbn [negb].
    - 
      destruct ((cs_avail_in (ds_strm u) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)).
      + unfold err_return. cbn [negb]. apply RES_err; [exact HSu | intros X0; discriminate X0].
      + apply tail_prog; [exact HSu | exact Ep | exact Hsgu | exact Hfl | exact HH | rewrite Esu; reflexivity | exact Hao0].
    - 
      destruct (ST_flush_pending c0 s0 HC0 u HSu) as (HSf & _ & Hor & _ & _ & _ & _ & Aif).
      pose proof (strategy_flush_pending c0 u HC0w Hu) as Sgf. rewrite Hsgu in Sgf.
      set (f := flush_pending u) in *. clearbody f.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm f)) 0) as [Ea|Ea]; cbn [negb].
      + split; [apply (ST_set_last_flush c0 s0); [exact HSf | lia]|]. cbn [fst snd]. intros _. split; [exact Hao0|]. left. dsred. exact Ea.
      + assert (Hpf : ds_pending f = 0) by (destruct Hor as [X0|X0]; [exact X0 | exfalso; exact (Ea X0)]).
        apply tail_prog; [exact HSf | exact Hpf | exact Sgf | exact Hfl | exact HH | rewrite Aif, Esu; reflexivity | exact Hao0].
  Qed.
End CoreP.





Lemma zlength_rev_append_nil : forall l : list Z, zlength (rev_append l []) = Z.of_nat (length l).
Proof. intros l. unfold zlength. rewrite rev_append_rev, app_nil_r, length_rev. reflexivity. Qed.

Theorem deflate_progress : DEFLATE_PROGRESS.
Proof.
  intros s zc flush I R Hzc HH Hrc.
  revert Hrc. unfold deflate_m.
  set (c0 := cstrm_of_call zc).
  pose proof (C0OK'_of_call zc Hzc) as HC0. fold c0 in HC0.
  pose proof (dreach_DD _ R) as DD1.
  assert (G : DC c0 (set_strm s c0)) by (split; [apply DD_set_strm; exact DD1 | subst c0; apply SV_entry; exact Hzc]).
  assert (HS : OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI4.ST c0 (set_strm s c0) (set_strm s c0)) by (split; [exact G | reflexivity]).
  assert (Hsg : ds_strategy (set_strm s c0) = 0) by (dsred; exact (iv_strat s I)).
  assert (Hfl : 0 <= flush <= 5) by (destruct HH as [F|[F _]]; rewrite F; unfold Z_FINISH, Z_NO_FLUSH; lia).
  assert (HH' : HFc c0 flush).
  { destruct HH as [F|[F Hai]]; [left; exact F | right; split; [exact F|]]. subst c0. cbn [cstrm_of_call cs_avail_in]. exact Hai. }
  pose proof (core_prog c0 (set_strm s c0) HC0 eq_refl (proj1 (proj1 G)) flush HS Hsg Hfl HH') as [HSt HP].
  destruct (deflate_core (set_strm s c0) flush) as [t rc]. cbn [fst snd] in HSt, HP |- *.
  cbn [zr_rc zr_consumed zr_output zret_of_cs]. intros Hrc. destruct (HP Hrc) as [Hao0 HPR].
  pose proof HSt as [[[Dt Xt] Vt] Kt].
  pose proof (sv_inlen _ _ Vt) as Il. pose proof (sv_nin _ _ Vt) as Ni. pose proof (sv_out _ _ Vt) as Ou. pose proof (sv_aout _ _ Vt) as Ao.
  pose proof (c0'_ain _ HC0) as A0. pose proof (c0_out _ (c0'_ok _ HC0)) as O0.
  rewrite O0 in Ou. unfold zlen in Ou. cbn [length Z.of_nat] in Ou.
  unfold cs_output. rewrite zlength_rev_append_nil.
  clear - Il Ni Ou Ao A0 Hao0 HPR. lia.
Qed.
