(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeI6.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 7 of its 3501 lines of code are new or changed and 129 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import OverlayCoreL.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeE5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeI6 () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI12DDI47Corelib4Init5Logic3and00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflateRel3dwf00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI12DX00C47Corelib4Init9Datatypes3fstI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface4ZRet00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM6sd_finC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflateRel7df_wrapC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z03K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_wrapK47Corelib7Numbers7BinNums1Z02C47Corelib4Init5Logic8eq_ind_rI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel6wf_wsrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_sizeC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM3SDKC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM5sdputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCset_match_availableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState@set_match_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_prev_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=set_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9MIN_MATCHC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cset_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cset_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=cset_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7DeflateAdeflateStateCheckK47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic3notI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5ZProg3blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_window_blkK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_prev_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_head_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateBds_pending_buf_blkK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_bitsC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_hash_shiftC56Stdlib6ZArith6BinInt1Z3divC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCds_pending_buf_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9TreeModel9tree_lensC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_gzheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_methodC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface:Z_DEFLATEDC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7Z_FIXEDC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_ins_hC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_statusC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_last_flushC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_bi_bufI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5fw_wf00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_adlerK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflateRel3dwf01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_gzindexC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_match_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_prev_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateBds_match_availableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_prev_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCds_max_chain_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateAds_max_lazy_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_good_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_nice_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_bl_tree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_l_max_codeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_d_max_codeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_bl_max_codeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bl_countC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_heap_maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_depthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_self_blkC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:zret_of_csC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface4Z_OKC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefDeflateInitLib?pow2_range_9_15C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefDeflateInitLib?pow2_range_8_16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefDeflateInitLib?pow2_range_7_15C;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI6>RefDeflSafeI5b9InitState9dFg_head0C56Stdlib6ZArith6BinInt1Z6shiftlC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI6>RefDeflSafeI5b9InitState3dFgC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_fillC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7Deflate7blk_ushC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes4negbC47Corelib4Init9Datatypes3orbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:GZIP_STATEC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:INIT_STATEC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;EXTRA_STATEC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:NAME_STATEC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=COMMENT_STATEC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:HCRC_STATEC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:BUSY_STATEC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<FINISH_STATEK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indK46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7Deflate9blk_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_initC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8init_u16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<arr_len_initC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface;arr_len_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<arr_len_fillC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:arr_u16_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7L_CODESC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7D_CODESC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8BL_CODESC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:arr_s32_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9arr_u8_ofC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7swrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8init_u32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7init_u8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9END_BLOCKC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5wrap8I47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes:comparison03K46Stdlib9micromega:ZMicromega;ZArithProof03C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI6>RefDeflSafeI5b>init_u32_rangeC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI6>RefDeflSafeI5b=init_u8_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<arr_get_initC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI6>RefDeflSafeI5b>init_u16_rangeK46Stdlib9micromega5Tauto8GFormula06C;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI6>RefDeflSafeI5b9InitState6dFg_BQC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflSafeFBT2BQC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>DeflateOverlay4nsymC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>DeflateOverlay7sym_okbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>DeflateOverlay9freq_histC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI1;dmode_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI15dmodeK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI12DX01C47Corelib4Init5Logic6eq_symI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLzCconfiguration_tableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefDeflateInitLib8cfg_goodC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefDeflateInitLib8cfg_lazyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefDeflateInitLib8cfg_niceC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefDeflateInitLib9cfg_chainC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZARefDeflateInitLib7cfg_etaC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9MAX_MATCHC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=MIN_LOOKAHEADI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7tree_id00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7tree_fcC47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_inbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface<wrap16_rangeC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI6>RefDeflSafeI5b9InitState:fill_cellsC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI6>RefDeflSafeI5b9InitState9u16_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface;arr_get_setK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7tree_id01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7tree_id02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7tree_id03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7tree_dlC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel=RefDeflSafeL1<CHAIN_heads0C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel=RefDeflSafeL15CHAINC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8put_byteC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface>Z_HUFFMAN_ONLYC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;PRESET_DICTC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_statusC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cset_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz<adler32_initI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;putShortMSBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe7zhdr_stC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeI6;RefDeflate46zh2_stC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe;RefDeflateM5zh_st".

Module RefDeflSafeI5.



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateSafe.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateSafe.RefDeflateDictM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFastM.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFastM.RefDeflSafeW.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require SendModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.SendModel.RefDeflSafeL1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeFBT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeLW.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeLW0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).






Lemma setdict_inner_S' : forall k t str m,
  setdict_inner (S k) t str m =
  (if negb (m - 1 =? 0) then setdict_inner k (fst (insert_string t str)) (str + 1) (m - 1)
   else (fst (insert_string t str), str + 1)).
Proof. intros. reflexivity. Qed.


Definition sd_fuel (f : nat) (t : deflate_state) : Prop :=
  cs_avail_in (ds_strm t) + 1 + (if MIN_MATCH <=? ds_lookahead t then 1 else 0) <= Z.of_nat f.

Section Loops.
  Variables ws hs wk : Z.
  Hypothesis Hwk : 0 <= wk /\ ws = 2 ^ wk.

  
  Lemma insert1_facts : forall (c : bool) u str,
    fw_wf ws hs u -> 0 <= str < 2 ^ 16 ->
    (c = true -> CHAIN u (str - 1) (str - 1)) ->
    let u' := fst (insert_string u str) in
    fw_wf ws hs u' /\ 0 <= ds_ins_h u' < 65536 /\ (c = true -> CHAIN u' str str)
    /\ ds_strm u' = ds_strm u /\ ds_lookahead u' = ds_lookahead u /\ ds_strstart u' = ds_strstart u
    /\ ds_insert u' = ds_insert u /\ ds_high_water u' = ds_high_water u /\ ds_window_size u' = ds_window_size u.
  Proof.
    intros c u str HW Hstr Hc u'. subst u'.
    pose proof (wf_hmask _ _ _ HW) as Vhm. pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_hs _ _ _ HW) as Vhs.
    pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wmask _ _ _ HW) as Vwm. pose proof (wf_pl _ _ _ HW) as Vpl.
    pose proof (wf_hl _ _ _ HW) as Vhl. pose proof (wf_wsr _ _ _ HW) as Lws.
    assert (Hh : 0 <= update_hash u (ds_ins_h u) (arr_get (ds_window u) (str + (MIN_MATCH - 1))) <= ds_hash_mask u).
    { apply update_hash_range. rewrite Vhm. lia. }
    assert (HC : c = true -> CHAIN (fst (insert_string u str)) str str).
    { intros Ec. destruct (CHAIN_insert_string u str (str - 1) (str - 1) wk (Hc Ec)
                  ltac:(rewrite Vws; lia) ltac:(lia) ltac:(rewrite Vwm, Vws; reflexivity) ltac:(rewrite Vpl, Vws; reflexivity)
                  ltac:(rewrite Vhl, Vhs; reflexivity) ltac:(rewrite Vhm; lia) ltac:(rewrite Vhm, Vhs; reflexivity) ltac:(lia)) as [H _].
      replace (Z.max (str - 1) str) with str in H by lia. replace (Z.max (str - 1) (str - 1)) with (str - 1) in H by lia.
      apply (CHAIN_mono _ str (str - 1)); [lia | lia | exact H]. }
    revert HC. rewrite insert_string_fst. cbv zeta. intros HC.
    split.
    { destruct HW; constructor; dsred; try assumption; try lia.
      - rewrite arr_len_set. assumption.
      - rewrite arr_len_set. assumption.
      - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wf_hb; rewrite Vhm in Hh; lia | apply wf_pb; exact Hi].
      - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | apply wf_hb; exact Hi]. }
    split; [dsred; rewrite Vhm in Hh; lia|].
    split; [exact HC|].
    dsred. repeat split; reflexivity.
  Qed.

  
  Lemma inner_facts : forall (c : bool) k u str m,
    k = Z.to_nat m -> 1 <= m -> 0 <= str -> str + m <= 2 ^ 16 ->
    fw_wf ws hs u -> 0 <= ds_ins_h u < 65536 ->
    (c = true -> CHAIN u (str - 1) (str - 1)) ->
    let r := setdict_inner k u str m in
    fw_wf ws hs (fst r) /\ 0 <= ds_ins_h (fst r) < 65536 /\ (c = true -> CHAIN (fst r) (str + m - 1) (str + m - 1))
    /\ snd r = str + m
    /\ ds_strm (fst r) = ds_strm u /\ ds_lookahead (fst r) = ds_lookahead u /\ ds_strstart (fst r) = ds_strstart u
    /\ ds_insert (fst r) = ds_insert u /\ ds_high_water (fst r) = ds_high_water u /\ ds_window_size (fst r) = ds_window_size u.
  Proof.
    intros c k. induction k as [|k IH]; intros u str m Hk Hm Hstr Hsm HW Hih Hc r; subst r; [lia|].
    rewrite setdict_inner_S'.
    pose proof (insert1_facts c u str HW ltac:(lia) Hc) as F. cbv zeta in F.
    destruct F as (W1 & I1 & C1 & E1 & E2 & E3 & E4 & E5 & E6).
    set (u1 := fst (insert_string u str)) in *.
    destruct (Z.eqb_spec (m - 1) 0) as [M|M]; cbn [negb].
    - cbn [fst snd]. replace (str + m - 1) with str by lia. replace (str + m) with (str + 1) by lia.
      split; [exact W1|]. split; [exact I1|]. split; [exact C1|]. split; [reflexivity|].
      split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E5 | exact E6].
    - pose proof (IH u1 (str + 1) (m - 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W1 I1
                    ltac:(intros Ec; replace (str + 1 - 1) with str by lia; exact (C1 Ec))) as R. cbv zeta in R.
      destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
      replace (str + 1 + (m - 1) - 1) with (str + m - 1) in R3 by lia. replace (str + 1 + (m - 1)) with (str + m) in R4 by lia.
      rewrite E1 in R5. rewrite E2 in R6. rewrite E3 in R7. rewrite E4 in R8. rewrite E5 in R9. rewrite E6 in R10.
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      split; [exact R5|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9 | exact R10].
  Qed.

  
  Definition sd_trip (t : deflate_state) : deflate_state :=
    let n := ds_lookahead t - (MIN_MATCH - 1) in
    let r := setdict_inner (Z.to_nat n) t (ds_strstart t) n in
    set_lookahead (set_strstart (fst r) (snd r)) (MIN_MATCH - 1).

  Lemma sd_trip_facts : forall (c : bool) t,
    fw_wf ws hs t -> 0 <= ds_ins_h t < 65536 -> MIN_MATCH <= ds_lookahead t ->
    (c = true -> CHAIN t (ds_strstart t - 1) (ds_strstart t - 1)) ->
    let t1 := sd_trip t in
    fw_wf ws hs t1 /\ 0 <= ds_ins_h t1 < 65536 /\ (c = true -> CHAIN t1 (ds_strstart t1 - 1) (ds_strstart t1 - 1))
    /\ ds_strm t1 = ds_strm t /\ ds_lookahead t1 = MIN_MATCH - 1
    /\ ds_insert t1 = ds_insert t /\ ds_high_water t1 = ds_high_water t /\ ds_window_size t1 = ds_window_size t.
  Proof.
    intros c t HW Hih Hl Hc t1. subst t1. unfold sd_trip. cbv zeta.
    pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_wsr _ _ _ HW) as Lws.
    unfold MIN_MATCH in *.
    pose proof (inner_facts c (Z.to_nat (ds_lookahead t - (3 - 1))) t (ds_strstart t) (ds_lookahead t - (3 - 1))
                  eq_refl ltac:(lia) ltac:(lia) ltac:(lia) HW Hih Hc) as R. cbv zeta in R.
    destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
    set (u := fst (setdict_inner _ _ _ _)) in *. rewrite R4.
    split.
    { destruct R1; constructor; dsred; try assumption; try lia. }
    split; [dsred; exact R2|].
    split; [intros Ec; dsred; replace (ds_strstart t + (ds_lookahead t - (3 - 1)) - 1) with (ds_strstart t + (ds_lookahead t - (3 - 1)) - 1) by lia;
            apply (CHAIN_same u); dsred; try reflexivity; exact (R3 Ec)|].
    dsred. rewrite R5, R8, R9, R10. repeat split; reflexivity.
  Qed.

  Lemma setdict_outer_S' : forall f t,
    setdict_outer (S f) t = (if MIN_MATCH <=? ds_lookahead t then setdict_outer f (fill_window (sd_trip t)) else t).
  Proof. intros f t. rewrite setdict_outer_S. reflexivity. Qed.

  
  Section Outer.
    Variable P : deflate_state -> Prop.
    Hypothesis HPtrip : forall t, fw_wf ws hs t -> P t -> MIN_MATCH <= ds_lookahead t -> fw_wf ws hs (sd_trip t) /\ P (sd_trip t).
    Hypothesis HPfw : forall t, fw_wf ws hs t -> P t -> ds_lookahead t < MIN_LOOKAHEAD -> P (fill_window t).

    Lemma setdict_outer_P : forall f t, fw_wf ws hs t -> P t -> sd_fuel f t ->
      let t' := setdict_outer f t in fw_wf ws hs t' /\ P t' /\ ds_lookahead t' < MIN_MATCH.
    Proof.
      induction f as [|f IH]; intros t HW HP Hf t'; subst t'.
      - exfalso. unfold sd_fuel in Hf. pose proof (wf_ai _ _ _ HW). destruct (_ <=? _); cbn in Hf; lia.
      - rewrite setdict_outer_S'. unfold sd_fuel in Hf.
        destruct (Z.leb_spec MIN_MATCH (ds_lookahead t)) as [GE|LT]; [| split; [exact HW | split; [exact HP | exact LT]]].
        destruct (HPtrip t HW HP GE) as [HW1 HP1].
        assert (L1 : ds_lookahead (sd_trip t) = MIN_MATCH - 1 /\ ds_strm (sd_trip t) = ds_strm t).
        { unfold sd_trip. cbv zeta. dsred.
          pose proof (proj1 (setdict_inner_eq (Z.to_nat (ds_lookahead t - (MIN_MATCH - 1))) t (ds_strstart t) (ds_lookahead t - (MIN_MATCH - 1)))) as E.
          rewrite E. unfold sdput3. dsred. split; reflexivity. }
        destruct L1 as [L1 S1].
        pose proof (fill_window_facts ws hs (sd_trip t) HW1 ltac:(rewrite L1; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as F.
        cbv zeta in F. destruct F as (HW2 & _ & _ & HL2 & HA2 & _).
        pose proof (HPfw (sd_trip t) HW1 HP1 ltac:(rewrite L1; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as HP2.
        apply (IH _ HW2 HP2). unfold sd_fuel. rewrite HA2, S1. rewrite L1 in HL2 |- *.
        replace (if MIN_MATCH <=? ds_lookahead t then 1 else 0) with 1 in Hf by (symmetry; destruct (Z.leb_spec MIN_MATCH (ds_lookahead t)); [reflexivity | lia]).
        destruct (Z.leb_spec MIN_MATCH (ds_lookahead (fill_window (sd_trip t)))); unfold MIN_MATCH in *; lia.
    Qed.
  End Outer.

  
  Lemma sd_trip_FWX : forall t, fw_wf ws hs t -> FWX t -> MIN_MATCH <= ds_lookahead t -> fw_wf ws hs (sd_trip t) /\ FWX (sd_trip t).
  Proof.
    intros t HW X Hl.
    pose proof (sd_trip_facts true t HW (fx_insh _ X) Hl (fun _ => fx_chain _ X)) as R. cbv zeta in R.
    destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
    split; [exact R1|]. constructor.
    - exact (R3 eq_refl).
    - exact R2.
    - rewrite R6, (wf_ws _ _ _ R1). rewrite <- (wf_ws _ _ _ HW). exact (fx_ins _ X).
    - rewrite R7, R8. exact (fx_hw _ X).
    - rewrite R4. exact (fx_ad _ X).
  Qed.

  Lemma setdict_outer_FWX : forall f t, fw_wf ws hs t -> FWX t -> sd_fuel f t ->
    let t' := setdict_outer f t in fw_wf ws hs t' /\ FWX t' /\ ds_lookahead t' < MIN_MATCH.
  Proof.
    apply (setdict_outer_P FWX sd_trip_FWX).
    intros t HW X Hl. exact (proj1 (fill_window_FWX ws hs wk Hwk t HW X Hl)).
  Qed.

  
  Lemma sd_trip_FWX0 : forall t, fw_wf ws hs t -> FWX0 t -> MIN_MATCH <= ds_lookahead t -> fw_wf ws hs (sd_trip t) /\ FWX0 (sd_trip t).
  Proof.
    intros t HW X Hl.
    pose proof (sd_trip_facts false t HW (fx0_insh _ X) Hl ltac:(intros E; discriminate E)) as R. cbv zeta in R.
    destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
    split; [exact R1|]. constructor.
    - exact R2.
    - rewrite R7, R8. exact (fx0_hw _ X).
  Qed.

  Lemma setdict_outer_FWX0 : forall f t, fw_wf ws hs t -> FWX0 t -> sd_fuel f t ->
    let t' := setdict_outer f t in fw_wf ws hs t' /\ FWX0 t' /\ ds_lookahead t' < MIN_MATCH.
  Proof.
    apply (setdict_outer_P FWX0 sd_trip_FWX0).
    intros t HW X Hl. exact (fill_window_FWX0 ws hs t HW X Hl).
  Qed.
End Loops.





Lemma bytes_okP_zskipn : forall k l, bytes_okP l -> bytes_okP (zskipn k l).
Proof.
  intros k l H. unfold zskipn, bytes_okP in *. rewrite Forall_forall in H |- *. intros x Hx. apply H.
  rewrite <- (firstn_skipn (Z.to_nat k) l). apply in_app_iff. right. exact Hx.
Qed.

Lemma zlength_zskipn' : forall (l : list Z) k, 0 <= k <= zlength l -> zlength (zskipn k l) = zlength l - k.
Proof. intros l k Hk. unfold zskipn, zlength in *. rewrite length_skipn. lia. Qed.


Lemma dwf_set_wrap : forall s w, - 2 <= w <= 2 -> dwf s -> dwf (set_wrap s w).
Proof. intros s w Hw D. destruct D; constructor; dsred; try assumption. Qed.

Lemma head_cleared : forall s h, arr_len (ds_head s) = ds_hash_size s -> 0 <= h < ds_hash_size s ->
  arr_get (arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0) h = 0.
Proof.
  intros s h Hhl Hh. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, Hhl.
  destruct (Z_lt_le_dec h (ds_hash_size s - 1)).
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with false
      by (symmetry; apply andb_false_iff; left; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    replace h with (ds_hash_size s - 1) by lia. rewrite arr_get_set_same by (rewrite Hhl; lia). reflexivity.
Qed.

Lemma dwf_sd_clear : forall s, dwf s -> ds_lookahead s = 0 -> dwf (sd_clear s).
Proof.
  intros s D Hl. pose proof (df_hl _ D) as Hhl. pose proof (dwf_sizes s D) as (Sw & Sh & _).
  unfold sd_clear, clear_hash. destruct D; constructor; dsred; try assumption; try lia.
  - rewrite arr_len_fill, arr_len_set. assumption.
  - intros i Hi. rewrite (head_cleared s i Hhl Hi). lia.
Qed.


Lemma sd_split_cases : forall w s2 dict s3 dict',
  sd_split w s2 dict = (s3, dict') ->
  s3 = (if (ds_w_size s2 <=? zlength dict) && (w =? 0) then sd_clear s2 else s2)
  /\ (dict' = dict \/ (ds_w_size s2 <= zlength dict /\ dict' = zskipn (zlength dict - ds_w_size s2) dict)).
Proof.
  intros w s2 dict s3 dict' E. unfold sd_split in E.
  destruct (Z.leb_spec (ds_w_size s2) (zlength dict)) as [Le|Gt]; cbn [andb] in *.
  - destruct (w =? 0); apply pair_equal_spec in E; destruct E as [E1 E2]; subst s3 dict'.
    + split; [reflexivity | right; split; [exact Le | reflexivity]].
    + split; [reflexivity | right; split; [exact Le | reflexivity]].
  - apply pair_equal_spec in E; destruct E as [E1 E2]; subst s3 dict'. split; [reflexivity | left; reflexivity].
Qed.


Lemma sd_s2_facts : forall s zc dict, DD s -> zstrm_okP (zc_strm zc) -> bytes_okP dict ->
  let s2 := sd_s2 (set_strm s (cstrm_of_call zc)) dict in
  dwf s2 /\ SDK s s2 /\ ds_wrap s2 = 0 /\ ds_lookahead s2 = ds_lookahead s /\ ds_ins_h s2 = ds_ins_h s /\ ds_high_water s2 = ds_high_water s
  /\ ds_window_size s2 = ds_window_size s /\ ds_insert s2 = ds_insert s
  /\ ds_head s2 = ds_head s /\ ds_prev s2 = ds_prev s /\ ds_strstart s2 = ds_strstart s /\ ds_hash_size s2 = ds_hash_size s
  /\ ds_w_size s2 = ds_w_size s /\ ds_w_mask s2 = ds_w_mask s
  /\ 0 <= cs_adler (ds_strm s2) < 2 ^ 64 /\ 0 <= cs_total_in (ds_strm s2) < 2 ^ 64.
Proof.
  intros s zc dict [D X] (Ht1 & Ht2 & Had & Hdt) Hb s2. subst s2.
  assert (Hadl : 0 <= adler32_upd (zs_adler (zc_strm zc)) dict < 2 ^ 64).
  { apply adler32_upd_range. intros b Hin. unfold bytes_okP in Hb. rewrite Forall_forall in Hb. exact (Hb b Hin). }
  unfold sd_s2, set_strm. cbn [ds_wrap ds_strm]. destruct (ds_wrap s =? 1); dsred; unfold cstrm_of_call; cbn [cs_adler cs_total_in].
  all: split; [destruct D; constructor; dsred; try assumption; lia|].
  all: split; [unfold SDK, sdput; dsred; destruct s; reflexivity|].
  all: repeat (split; [reflexivity|]).
  all: split; [first [exact Hadl | exact Had] | exact Ht1].
Qed.


Lemma sd_clear_facts : forall t, dwf t -> ds_lookahead t = 0 ->
  let t' := sd_clear t in
  dwf t' /\ SDK t t' /\ ds_wrap t' = ds_wrap t /\ ds_lookahead t' = 0 /\ ds_ins_h t' = ds_ins_h t /\ ds_high_water t' = ds_high_water t
  /\ ds_window_size t' = ds_window_size t /\ ds_insert t' = 0 /\ ds_strstart t' = 0 /\ ds_strm t' = ds_strm t
  /\ (forall BH BP, CHAIN t' BH BP).
Proof.
  intros t D Hl t'. subst t'. pose proof (df_hl _ D) as Hhl. pose proof (dwf_sizes t D) as (Sw & Sh & _).
  unfold sd_clear, clear_hash. dsred.
  split. { destruct D; constructor; dsred; try assumption; try lia.
           - rewrite arr_len_fill, arr_len_set. assumption.
           - intros i Hi. rewrite (head_cleared t i Hhl Hi). lia. }
  split; [unfold SDK, sdput; dsred; destruct t; reflexivity|].
  repeat (split; [first [reflexivity | exact Hl]|]).
  intros BH BP. apply CHAIN_heads0. dsred. intros h Hh. apply head_cleared; [exact Hhl | exact Hh].
Qed.

Section SetDict.
  Variable s : deflate_state.
Variable zc : ZCall.
Variable dict : list Z.
  Hypothesis HDD : DD s.
  Hypothesis Hz : zstrm_okP (zc_strm zc).
  Hypothesis Hb : bytes_okP dict.
  Hypothesis Hlen : 0 < zlength dict < 2 ^ 32.

  Let s0 : deflate_state := set_strm s (cstrm_of_call zc).

  
  Lemma sd3_facts : forall s3 dict', sd_bad s0 = false ->
    sd_split (ds_wrap s0) (sd_s2 s0 dict) dict = (s3, dict') ->
    dwf s3 /\ SDK s s3 /\ ds_wrap s3 = 0 /\ ds_lookahead s3 = 0
    /\ ds_ins_h s3 = ds_ins_h s /\ ds_high_water s3 = ds_high_water s /\ ds_window_size s3 = ds_window_size s
    /\ ds_insert s3 <= ds_w_size s
    /\ (dmode s <> 0 -> CHAIN s3 (ds_strstart s3 - 1) (ds_strstart s3 - 1))
    /\ 0 <= cs_adler (ds_strm s3) < 2 ^ 64 /\ 0 <= cs_total_in (ds_strm s3) < 2 ^ 64
    /\ bytes_okP dict' /\ 0 <= zlength dict' <= zlength dict
    /\ (ds_wrap s = 1 -> ds_status s = INIT_STATE).
  Proof.
    intros s3 dict' Hbad E. pose proof HDD as [D X]. pose proof (dwf_sizes s D) as (Sw & Sh & _).
    unfold sd_bad in Hbad. change (ds_wrap s0) with (ds_wrap s) in Hbad. change (ds_status s0) with (ds_status s) in Hbad.
    change (ds_lookahead s0) with (ds_lookahead s) in Hbad.
    apply Bool.orb_false_iff in Hbad as [Hbad Hl0]. apply Bool.orb_false_iff in Hbad as [Hw2 Hw1].
    apply Bool.negb_false_iff in Hl0. apply Z.eqb_eq in Hl0. apply Z.eqb_neq in Hw2.
    assert (Hw1' : ds_wrap s = 1 -> ds_status s = INIT_STATE).
    { intros W1. rewrite W1 in Hw1. cbn [Z.eqb Pos.eqb andb] in Hw1. apply Bool.negb_false_iff in Hw1. apply Z.eqb_eq in Hw1. exact Hw1. }
    change (ds_wrap s0) with (ds_wrap s) in E.
    apply sd_split_cases in E. destruct E as [E1 Ed].
    pose proof (sd_s2_facts s zc dict HDD Hz Hb) as F2. cbv zeta in F2. fold s0 in F2.
    set (s2 := sd_s2 s0 dict) in *.
    destruct F2 as (D2 & K2 & W2 & L2 & I2 & H2 & Z2 & N2 & Ehd & Epv & Ess & Ehs & Ews & Ewm & A2 & Ti2).
    rewrite Hl0 in L2.
    assert (Hd' : bytes_okP dict' /\ 0 <= zlength dict' <= zlength dict).
    { rewrite Ews in Ed. destruct Ed as [-> | [Le ->]]; [split; [exact Hb | lia]|].
      split; [apply bytes_okP_zskipn; exact Hb | rewrite zlength_zskipn' by lia; lia]. }
    destruct ((ds_w_size s2 <=? zlength dict) && (ds_wrap s =? 0)); subst s3.
    - pose proof (sd_clear_facts s2 D2 L2) as F3. cbv zeta in F3.
      destruct F3 as (D3 & K3 & W3 & L3 & I3 & H3 & Z3 & N3 & S3 & T3 & C3).
      split; [exact D3|]. split; [exact (SDK_trans _ _ _ K2 K3)|]. split; [rewrite W3; exact W2|]. split; [exact L3|].
      split; [rewrite I3; exact I2|]. split; [rewrite H3; exact H2|]. split; [rewrite Z3; exact Z2|].
      split; [rewrite N3; lia|].
      split; [intros _; apply C3|].
      rewrite T3. split; [exact A2|]. split; [exact Ti2|]. split; [exact (proj1 Hd')|]. split; [exact (proj2 Hd') | exact Hw1'].
    - split; [exact D2|]. split; [exact K2|]. split; [exact W2|]. split; [exact L2|]. split; [exact I2|]. split; [exact H2|]. split; [exact Z2|].
      split; [rewrite N2; exact (dx_ins _ X)|].
      split; [intros Hm; rewrite Ess; apply (CHAIN_same s); try assumption; exact (dx_chain _ X Hm)|].
      split; [exact A2|]. split; [exact Ti2|]. split; [exact (proj1 Hd')|]. split; [exact (proj2 Hd') | exact Hw1'].
  Qed.
End SetDict.





Section Fin.
  Variable s : deflate_state.
Variable T : deflate_state.
Variable wrap : Z.
Variable saved : cstrm.
  Hypothesis HDD : DD s.
  Hypothesis Hk : SDK s T.
  Hypothesis HW : fw_wf (ds_w_size s) (ds_hash_size s) T.
  Hypothesis HX0 : FWX0 T.
  Hypothesis HCT : dmode s <> 0 -> CHAIN T (ds_strstart T - 1) (ds_strstart T - 1).
  Hypothesis HLT : ds_lookahead T < MIN_MATCH.
  Hypothesis Hwrap : wrap = ds_wrap s.

  Lemma fin_dwf : dwf (fst (sd_fin wrap saved T)).
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefDeflSafeI6 ()) [] "p%1p%2p%3p%4p%5p'2p'3p,3HDDg0000p,1sO1g001HS10g001cS11p,1sO1g003>S12p,1sO1Q11g004XS13g0055S14g006YS15g007np,4wrapp,5savedp,1TO3O3O1S16f0Q11p,1sO1Q12p,1sO1g009Xp,1sf1O2Q10g00;5S17g00;Qg00;oS18g00<TS19O1O1S1:g00=9S1;p,1sO1O2Q17Q1;p,1sO1g00>US1<Q18Q19O1O1S1=O2O2S1>g00?3S1?g00?QS1@Q1;p,1sO1Q1@Q10Q17Q1:f0O2Q17f0Q1=O2O2i201zpB0120f0p,4wrapp,5HwrapO6Q10Q17Q1:p,4wrapO2Q17p,4wrapQ1=O2O2g00?og00AJS1Ap,1sO1g00BhS1Bp,1sO1p,1Tp,2HWO4Q10Q17Q1<Q18Q18Q18Q18Q18Q18Q18Q18Q18Q19O1O1S1CO1O1S1DO1S1EO1S1FO1O1S1GO1S1HO1Q1Ap,1sO1O2S1IQ17Q1Ap,1sO1Q1<Q18Q18Q18Q18Q18Q18Q1HO1O1O1O1O1O1S1JO1S1KO2O2S1Lp,2Hkg00DIp,1sp,1TO2Q1?Q14g00F0p,1sp,1TO2S1MQ14Q11g00GYS1Ng00I6S1Og00JSS1Pg00L;S1Qg00M`S1Rg00ODS1Sg00PfS1Tg00RES1Ug00SiS1Vf0g00UJS1Wg00UgS1Xf0O1g00WGS1Yf0O1O2O2S1ZQ1XQ1ZO1O2S1[Q1YQ1[O1O2g00XhS1\O2g00YFS1]g00YcS1^Q1<Q19O1O2S1_O2Q1_O2Q1\O2S1`g00[AS1ag00\`S1bg00^AS1cg00_cS1dQ1`O1g00a?S1ep,5savedO1O2g00b_S1fp,5savedO1O2g00d>S1gp,5savedO1O2O2p,4wrapO2O1i211TpB0121Q11p,1sQ11Q1NQ1OQ1PQ1QQ1RQ1SQ1TQ1UQ1VQ1MQ1WQ1XQ1MO1Q1YQ1MO1O2O2S1hQ1XQ1hO1O2S1iQ1YQ1iO1O2Q1\O2Q1_O2Q1_O2Q1\O2S1jQ1aQ1bQ1cQ1dQ1jO1Q1ep,5savedO1O2Q1fp,5savedO1O2Q1gp,5savedO1O2O2p,4wrapO2S1kO1S1lf5g00e[S1mg00f5S1ng00fUS1op,1sO1g00h6S1pO3g00hVS1qQ1mg00hoS1rg00iQS1sO1g00jbS1tp,1sO1g00lDS1uQ1sO1O3O1Q1qQ1mQ1rQ1sO1g00lfS1vp,1sO1Q1uQ1sO1O3O1Q1qQ1mQ1rQ1sO1g00nFS1wp,1sO1Q1uQ1sO1O3O1Q1qQ1mQ1rQ1sO1g00ofS1xp,1sO1Q1uQ1sO1O3O1Q10Q17Q1<g011MS1yQ1CO1O1S1zg0122S1{p,1sO1O2Q17Q1{p,1sO1Q1<Q1yQ1yQ1yQ19O1O1S1|O1S1}O1S1~O2S20O2Q1mQ1@Q1Ap,1sO1g013PS21Q1=Q1{p,1sO1O2S22O3Q1mQ1@g013mS23p,1sO1Q1]Q1Ap,1sO1Q1<Q19O1O2S24O3Q1mQ1@g015KS25p,1sO1g016nS26Q1=Q1Ap,1sO1O2S27O3Q10Q17Q1<Q18Q18Q1yQ19O1O1S28O1O1S29g017KS2:p,1sO1O2Q17Q2:p,1sO1Q1<Q1DO1S2;O2S2<O2Q1mQ1@Q1Bp,1sO1Q21Q1=Q2:p,1sO1O2S2=O3Q1mQ1@g018lS2>p,1sO1Q1]Q1Bp,1sO1Q1<Q19O1O2S2?O3Q1mQ1@g01:MS2@p,1sO1g01;oS2AQ1]Q1WQ2:p,1sO1Q1^O2Q1<Q19O1O2S2BQ1^O2S2CO3Q1mQ1@g01<LS2Dp,1sO1Q21Q1=Q1]Q2:p,1sO1Q1<Q19O1O2S2EO2S2FO3Q1mQ1@g01=oS2Gp,1sO1Q26Q2Dp,1sO1Q1<Q1CO1S2HO2S2IO3Q1mQ1@g01?WS2Jp,1sO1Q26Q1]Q2Dp,1sO1Q1<Q19O1O2Q1<Q1yQ19O1O1S2KO2O3Q1mQ1@g01A6S2LQ1@g01BLS2Mp,1sO1O2Q27O3Q1mQ1@Q2LQ1@g01CjS2Np,1sO1O2Q1Ap,1sO1O3Q1mQ1@Q2LQ1@g01EFS2Op,1sO1O2Q1Bp,1sO1O3Q1mQ1@Q2LQ1@g01FbS2Pp,1sO1O2Q2IO3g01HES2Qp,1sO1Q1mQ1@g01I`S2Rp,1sO1Q1\O3Q1mQ1@g01K>S2Sp,1sO1g01L\S2TO3Q10Q17Q1\g01N5S2Up,1sO1O2Q17Q2Up,1sO1Q1zO2O2Q10Q17Q1\g01ORS2Vp,1sO1O2Q17Q2Vp,1sO1g01Q2S2WO2O2Q1>Q10Q17Q1\Q1Xp,1sO1O2g01RHS2XQ1Xp,1sO1Q21Q1=Q1<Q1EO1S2YO2S2ZO2O2Q10Q17Q1\g01RdS2[p,1sO1O2Q17Q2[p,1sO1Q1Xp,1sO1O2O2Q17Q1\Q1Yp,1sO1O2Q17Q1WQ1Xp,1sO1Q1Yp,1sO1O2Q27O2Q10Q17Q1\g01TBS2\p,1sO1O2Q2XQ2\p,1sO1Q2ZO2O2Q10Q17Q1\g01UeS2]p,1sO1O2Q2XQ2]p,1sO1Q2ZO2O2Q10Q17Q1\g01WBS2^p,1sO1O2Q2XQ2^p,1sO1Q21Q1=Q1<Q1FO1S2_O2S2`O2O2Q1@Q10Q17Q1\f0O2S2aQ2Xf0Q27O2O2S2bQ10Q17Q1\g01XdS2cQ1@Q2Mp,1sO1f1O3S2dO2Q2XQ2dQ1<Q1GO1S2eO2O2pB1000i221ipB1122Q1@Q10Q2aQ2Xf0Q1Ap,1sO1O2O2S2fQ10Q17Q1\Q2cQ1@Q2Np,1sO1f1O3S2gO2Q2XQ2gQ1<Q18Q1JO1O1S2hO2O2pB1000pB1122Q1@Q10Q2aQ2Xf0Q1Bp,1sO1O2O2S2iQ10Q17Q1\Q2cQ1@Q2Op,1sO1f1O3S2jO2Q2XQ2jQ2hO2O2pB1000pB1122Q1@Q10Q2aQ2Xf0Q2IO2O2Q10Q17Q1\Q2cQ1@Q2Pp,1sO1f1O3S2kO2Q2XQ2kQ2eO2O2pB1000pB1122g01Z:S2lQ1mQ1@g01ZTS2mp,1sO1Q1<Q18Q1yQ18Q1yQ18Q19O1O1S2nO1S2oO1O1O1S2pO3Q2lQ1mQ1@Q2mp,1sO1Q1<Q1yQ18Q18Q1|O1O1S2qO1O1S2rO3Q2lQ1mQ1@Q2mp,1sO1Q1<Q1yQ18Q2qO1O1O1S2sO3Q1mQ1@Q2mp,1sO1Q1<Q18Q1yQ18Q1yQ1yQ18Q2oO1O1O1O1O1O1O1S2tO3O2O2O2Q10Q17Q1:g01\2S2up,1sO1O2Q17Q2up,1sO1Q1<Q2nO1S2vO2O2Q10Q17Q1\g01]TS2wp,1sO1O2Q10Q17Q1\g01_7S2xp,1sO1O2Q17Q1WQ2wp,1sO1Q2xp,1sO1O2Q2IO2O2O2Q10Q10Q17Q1\g01`VS2yp,1sO1O2Q17Q2yp,1sO1Q2;O2O2Q10Q17Q1\g01b6S2zp,1sO1O2Q2XQ2zp,1sO1Q21Q1=Q2;O2S2{O2O2O2p,2HWg01cTS2|Q1Ap,1sO1Q1Bp,1sO1p,1TO3Q2|Q1Ap,1sO1Q1Bp,1sO1p,1TQ1lf0Q1mQ1@Q1Ap,1TO1Q1Ap,1sO1O3Q1LQ1mQ1@Q2LQ1@Q2Mp,1TO1O2Q27O3Q1mQ1@Q25p,1TO1Q27O3Q1mQ1@Q2LQ1@Q2Np,1TO1O2Q1Ap,1sO1O3Q1mQ1@Q23p,1TO1Q24O3Q1mQ1@Q1Bp,1TO1Q1Bp,1sO1O3Q10Q17Q1<Q19O1Q1Bp,1sO1O2Q17Q1Bp,1sO1Q2hO2O2Q1mQ1@Q2LQ1@Q2Op,1TO1O2Q1Bp,1sO1O3Q1mQ1@Q2>p,1TO1Q2?O3Q10Q17Q1\Q2@p,1TO1O2Q2XQ2@p,1TO1Q2YO2O2Q10Q17Q1\Q2[p,1TO1O2Q17Q2[p,1TO1Q1Xp,1TO1O2O2Q17Q1\Q1Yp,1TO1O2S2}Q17Q1WQ1Xp,1TO1Q1Yp,1TO1O2S2~Q27O2Q10Q17Q1\Q2\p,1TO1O2Q2XQ2\p,1TO1Q2ZO2O2Q10Q17Q1\Q2]p,1TO1O2Q2XQ2]p,1TO1Q2ZO2O2Q10Q17Q1\Q2^p,1TO1O2Q2XQ2^p,1TO1Q2`O2O2Q17Q1\Q1fQ1dp,1TO1O1S30O2Q10Q17Q1\Q1eQ1dp,1TO1O1S31O2Q2XQ31Q2ZO2O2Q17Q1WQ30Q31O2Q2LQ1@Q1gQ1dp,1TO1O1S32O2S33O2Q10Q17Q1\g01e0Q1dp,1TO1O1S34O2Q2XQ34Q2`O2O2Q10Q17Q1\Q1;p,1TO1O2S35Q17Q1;p,1TO1Q1=O2O2Q1mQ1@Q1;p,1TO1Q1<Q19O1O3Q10Q17Q1\g01fPQ1dp,1TO1O1S36O2Q2XQ36Q2`O2O2S37pB1000Q1mQ1@Q1;p,1TO1Q1=O3Q37pB1000Q1@Q2bQ10Q17Q1\Q2cQ1@Q2Mp,1TO1f1O3S38O2Q2XQ38Q2eO2O2pB1000pB1122Q1@Q2fQ10Q17Q1\Q2cQ1@Q2Np,1TO1f1O3S39O2Q2XQ39Q2hO2O2pB1000pB1122Q1@Q2iQ10Q17Q1\Q2cQ1@Q2Op,1TO1f1O3S3:O2Q2XQ3:Q2hO2O2pB1000pB1122Q1@Q10Q2aQ2Xf0Q33O2O2Q10Q17Q1\Q2cQ1@Q32f1O3S3;O2Q2XQ3;Q2eO2O2pB1000pB1122g01gmQ1kp+01RQ1mQ1nQ1oQ1NQ1OQ1PQ1QQ1RQ1SQ1TQ1UQ1Vg01iHQ2mp,1sO1Q2Pp,1sO1Q2Gp,1sO1Q2wp,1sO1Q2xp,1sO1Q1;p,1TO1Q2Rp,1sO1g01jlp,1sO1Q2Sp,1sO1Q2up,1sO1Q1Ap,1sO1Q1{p,1sO1Q23p,1sO1Q2Mp,1TO1Q25p,1sO1Q2Np,1TO1Q2Op,1TO1Q2]p,1TO1Q1Bp,1sO1Q2:p,1sO1Q2>p,1sO1Q2@p,1sO1g01lKp,1TO1g01mnp,1TO1g01oRp,1sO1g0214p,1TO1Q1Xp,1TO1Q2\p,1TO1Q1Yp,1TO1g022[p,1TO1g024>p,1sO1g025fp,1sO1Q2Up,1sO1Q2Vp,1sO1g027Lp,1sO1g028np,1sO1g02:Pp,1sO1g02<4p,1sO1g02=Xp,1sO1g02?<p,1sO1g02@`p,1sO1g02BBp,1sO1g02Cdp,1sO1g02EFp,1sO1g02Fhp,1sO1g02HKp,1sO1g02Ikp,1sO1g02KGp,1sO1g02Lgp,1sO1g02NGp,1sO1Q2Dp,1sO1g02Odp,1sO1Q2Jp,1sO1g02QDp,1sO1g02Rcp,1sO1g02TEp,1sO1Q2[p,1TO1Q2zp,1sO1Q2yp,1sO1Q2^p,1TO1g02Udp,1sO1Q1tp,1sO1Q1vp,1sO1Q1wp,1sO1Q1xp,1sO1Q1dp,1TO1OrS3<Q1WQ1XQ3<O1Q1YQ3<O1O2O2S3=Q1XQ3=O1O2S3>Q1YQ3>O1O2Q1\O2Q1_O2Q1_O2Q1\O2S3?Q1aQ1bQ1cQ1dQ3?O1Q1ep,5savedO1O2Q1fp,5savedO1O2Q1gp,5savedO1O2O2p,4wrapO2S3@O1Q1pO3eQ1mQ1nQ1oQ1kO1Q1pO3ep+01QQ1qQ1mQ1rQ1sO1Q1tQ3@O1Q1uQ1sO1O3O1eQ1qQ1mQ1rQ1sO1Q1tQ1kO1Q1uQ1sO1O3O1ep+01PQ1qQ1mQ1rQ1sO1Q1vQ3@O1Q1uQ1sO1O3O1eQ1qQ1mQ1rQ1sO1Q1vQ1kO1Q1uQ1sO1O3O1ep+01OQ1qQ1mQ1rQ1sO1Q1wQ3@O1Q1uQ1sO1O3O1eQ1qQ1mQ1rQ1sO1Q1wQ1kO1Q1uQ1sO1O3O1ep+01NQ1qQ1mQ1rQ1sO1Q1xQ3@O1Q1uQ1sO1O3O1eQ1qQ1mQ1rQ1sO1Q1xQ1kO1Q1uQ1sO1O3O1ep+01MQ10Q17Q1zQ1{Q3@O1S3AO2Q17Q3AQ1~O2O2eQ10Q17Q1zQ1{Q1kO1S3BO2Q17Q3BQ1~O2O2ep+01LQ1mQ1@Q1AQ3@O1S3CQ21Q1=Q3AO2O3eQ1mQ1@Q1AQ1kO1S3DQ21Q1=Q3BO2O3ep+01KQ1mQ1@Q23Q3@O1Q1]Q3CQ1<Q19O1O2O3eQ1mQ1@Q23Q1kO1Q1]Q3DQ1<Q19O1O2O3ep+01JQ1mQ1@Q25Q3@O1Q26Q1=Q3CO2S3EO3eQ1mQ1@Q25Q1kO1Q26Q1=Q3DO2S3FO3ep+01IQ10Q17Q29Q2:Q3@O1S3GO2Q17Q3GQ2;O2O2eQ10Q17Q29Q2:Q1kO1S3HO2Q17Q3HQ2;O2O2ep+01HQ1mQ1@Q1BQ3@O1S3IQ21Q1=Q3GO2O3eQ1mQ1@Q1BQ1kO1S3JQ21Q1=Q3HO2O3ep+01GQ1mQ1@Q2>Q3@O1Q1]Q3IQ1<Q19O1O2O3eQ1mQ1@Q2>Q1kO1Q1]Q3JQ1<Q19O1O2O3ep+01FQ1mQ1@Q2@Q3@O1Q2AQ1]Q1WQ3GQ1^O2Q1<Q19O1O2Q1^O2O3eQ1mQ1@Q2@Q1kO1Q2AQ1]Q1WQ3HQ1^O2Q1<Q19O1O2Q1^O2O3ep+01EQ1mQ1@Q2DQ3@O1S3KQ21Q1=Q1]Q3GQ1<Q19O1O2O2O3eQ1mQ1@Q2DQ1kO1S3LQ21Q1=Q1]Q3HQ1<Q19O1O2O2O3ep+01DQ1mQ1@Q2GQ3@O1Q26Q3KQ2HO2S3MO3eQ1mQ1@Q2GQ1kO1Q26Q3LQ2HO2S3NO3ep+01CQ1mQ1@Q2JQ3@O1Q26Q1]Q3KQ1<Q19O1O2Q2KO2O3eQ1mQ1@Q2JQ1kO1Q26Q1]Q3LQ1<Q19O1O2Q2KO2O3efIQ1mQ1@Q2LQ1@Q2MQ3@O1S3OO2Q3EO3eQ1mQ1@Q2LQ1@Q2MQ1kO1S3PO2Q3FO3efGQ1mQ1@Q2LQ1@Q2NQ3@O1S3QO2Q3CO3eQ1mQ1@Q2LQ1@Q2NQ1kO1S3RO2Q3DO3efCQ1mQ1@Q2LQ1@Q2OQ3@O1S3SO2Q3IO3eQ1mQ1@Q2LQ1@Q2OQ1kO1S3TO2Q3JO3ef~Q1mQ1@Q2LQ1@Q2PQ3@O1S3UO2Q3MO3eQ1mQ1@Q2LQ1@Q2PQ1kO1S3VO2Q3NO3ef}Q2QQ3@O1eQ2QQ1kO1ef|Q1mQ1@Q2RQ3@O1Q1\O3eQ1mQ1@Q2RQ1kO1Q1\O3ef{Q1mQ1@Q2SQ3@O1Q2TO3eQ1mQ1@Q2SQ1kO1Q2TO3efzQ10Q17Q1\Q2UQ3@O1S3WO2Q17Q3WQ1zO2O2eQ10Q17Q1\Q2UQ1kO1S3XO2Q17Q3XQ1zO2O2efyQ10Q17Q1\Q2VQ3@O1S3YO2Q17Q3YQ2WO2O2eQ10Q17Q1\Q2VQ1kO1S3ZO2Q17Q3ZQ2WO2O2ep+02>Q10Q17Q1:Q1;Q3@O1S3[O2Q17Q3[Q1=O2O2eQ10Q17Q1:Q1;Q1kO1S3\O2Q17Q3\Q1=O2O2eg02WDQ2BQ1^O2S3]Q17Q1\Q2BO2Q17Q1\Q1^O2Q17Q1\Q2CO2pB1000pB1000S3^g02X5S3_Q1=Q2:p,1sO1O2S3`Q2XQ1\Q1=O2S3aQ17Q1\Q2:p,1sO1O2Q2XQ1\Q2=O2pB1000pB1000S3bQ17Q1\Q1=O2S3cg02X]S3dg02Y9S3eQ1=Q2:p,1sO1f1O3pB0000i232HapB0123S3fQ3cQ3dQ17Q1\Q2=O2pB1000pB1123S3gQ3_Q1=Q2YO2S3hQ3aQ17Q1\Q2YO2Q2XQ1\Q2ZO2pB1000pB1000S3iQ3cQ3dQ3eQ1=Q2Yf1O3pB0000pB0123S3jQ3cQ3dQ17Q1\Q2ZO2pB1000pB1123S3kQ3_Q1=Q1{p,1sO1O2S3lQ3aQ17Q1\Q1{p,1sO1O2Q2XQ1\Q22O2pB1000pB1000S3mQ3cQ3dQ3eQ1=Q1{p,1sO1f1O3pB0000pB0123S3nQ3cQ3dQ17Q1\Q22O2pB1000pB1123S3oQ3_Q1=Q2_O2S3pQ3aQ17Q1\Q2_O2Q2XQ1\Q2`O2pB1000pB1000S3qQ3cQ3dQ3eQ1=Q2_f1O3pB0000pB0123S3rQ3cQ3dQ17Q1\Q2`O2pB1000pB1123S3sQ3_Q1=Q2;O2S3tQ3aQ17Q1\Q2;O2Q2XQ1\Q2{O2pB1000pB1000S3uQ3cQ3dQ3eQ1=Q2;f1O3pB0000pB0123S3vQ3cQ3dQ17Q1\Q2{O2pB1000pB1123S3wQ3_Q1=Q2EO2S3xQ3aQ17Q1\Q2EO2Q2XQ1\Q2FO2pB1000pB1000S3yQ3cQ3dQ3eQ1=Q2Ef1O3pB0000pB0123S3zQ3cQ3dQ17Q1\Q2FO2pB1000pB1123S3{p-0p-0p-0p-0Q1@Q1@Q1@Q1@Q1@Q1@Q1@g02Y]S3|g02Z=S3}g02ZiS3~g02[US40Q1@g02\>S41Q1@g02\gS42Q42Q42Q42Q42Q42Q42g02]FS43O1O1O1S44O1S45O1S46O1S47O1O2Q40Q1@g02]eQ1@g02^NQ1@Q1=O2Q41Q1@Q44O2S48O3Q41Q1@Q43O2S49O3O3g02_7S4:O2Q3|Q3}Q3~Q40Q1@Q41Q1@Q47O2Q40Q1@Q41Q1@Q46O2Q40Q1@Q41Q1@Q45O2S4;Q49O3O3O3Q4:O2g02_cS4<Q3}O1O3O3g02`CS4=Q3}O1g02`cS4>Q1@Q4>Q1@Q4>Q1@g02aAS4?Q1@O1f7Q4>Q1@Q4>Q1@Q4?Q1@O1f7g02a_S4@Q1@f6O2S4AO4f7Q4>Q1@Q4?Q1@O1f7Q4@Q1@f7O2O4O4O4f2Q4@Q1@f3O2S4BO4f1Q4>Q1@Q4?Q1@O1f7Q4>Q1@Q4@Q1@f5O2S4Cf4Q4?Q1@O1O4O4O4g02b=S4DQ1@O1g02b[S4Eg02c?S4FQ1@O1g02cjS4Gg02dIS4HQ4Hg02diS4Ig02eIS4JQ4FQ1@O1Q4GQ4HQ4HQ4Ig02emS4KQ4FQ1@O1Q4GQ4HQ4HQ4If9O6S4Lg02fQS4MQ4FQ1@O1Q4GQ4HQ4HQ4Ig02g5S4NQ1@g02g`S4OQ1@Q18Q18Q1}O1O1O2g02hCS4Pg02hjS4QQ1@Q1=O2S4RO4g02iMS4SO7S4TO7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@g02imS4UQ1@Q4OQ1@Q19O2S4VQ4OQ1@Q18Q19O1O2S4WO3S4XQ4Pg02jPS4YQ1@Q4RQ4OQ1@Q1|O2S4ZO3O4Q4SO7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4QQ1@Q1\O2S4[Q4PQ4WO4Q4SO7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4[Q4PQ4OQ1@Q18Q18Q1yQ28O1O1O1O2S4\O4Q4SO7S4]Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4\Q4PQ4VO4Q4SO7O7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4KQ4FQ1@O1Q4GQ4HQ4HQ4If:O6S4^Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4ZQ4PQ4QQ1@Q1KO2O4Q4SO7O7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4QQ1@Q29O2Q4PQ4OQ1@Q1yQ2nO1O2O4Q4SO7S4_Q4KQ4FQ1@O1Q4GQ4HQ4HQ4If;O6O7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4QQ1@Q1zO2Q4PQ4OQ1@Q28O2O4Q4SO7S4`Q4KQ4FQ1@O1Q4GQ4HQ4HQ4If<O6O7Q1uQ4HO1Q4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4[Q4PQ4XO4Q4SO7Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4Xg02k3g02kZQ1@Q4Rg02l=Q1EO1O3O4Q4SO7O7O8O8O8O8O8O8O8g02l[Q4FQ1@O1Q4IO2S4ag02m=f0f2g02moQ1ng02nIS4bO2Q1mQ1ng02nif0f2O2Q4bO3dg02oUQ1@Q1\f1O3O4S4ci244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__x2pB0128i294__x3pB0129i2:4__x4pB012:i2;4__x5pB012;i2<4__x6pB012<i2=4__x7pB012=i2>4__p1pB012>i2?4__p2pB012?i2@4__p3pB012@i2A4__p4pB012Ap-0p-0p-0p-0Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q10f7Q17f6Q1=O2O2Q17Q1Wf1f2O2S4dQ26Q1=f4O2O2Q17Q1\f3O2Q10Q17Q1\f8O2Q17f8f3O2O2Q10f<Q17f7Q1KO2O2Q10Q17Q29f9O2f>O2Q10Q17Q1zf8O2f@O2Q10Q17Q1\Q1Wf7f8O2S4eO2Q2XQ4eQ2ZO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112:pB112;pB112<pB112=pB112>pB112?pB112@pB112Af0Q20Q2<Q1IQ35Q1;p,1TO1Q2[p,1TO1Q2:p,1sO1Q1Ap,1sO1Q1{p,1sO1Q1Yp,1TO1Q1Xp,1TO1fDfLfMfNfXp+01Wp+01[OBi2B7__arithpB212Bi2C6__sat5pB212Ci2D6__sat6pB212Di2E6__sat7pB212Ei2F6__sat8pB212Fi2G6__sat9pB212Gi2H7__sat10pB212Hi2I7__sat11pB212Ii2J7__sat12pB212Ji2K7__sat13pB212Ki2L7__sat14pB212Li2M7__sat15pB212Mi2N7__sat16pB212Ni2O7__sat17pB212OQ10Q17Q1\Q2~O2Q2XQ2~Q2ZO2O2eQ10Q17Q1\Q1XQ3@O1S4fO2Q2XQ4fQ2ZO2O2eQ10Q17Q1\Q1XQ1kO1S4gO2Q2XQ4gQ2ZO2O2eQ3]Q3^Q3`Q3bQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{p-0p-0p-0Q1@Q1@Q1@Q1@Q1@Q1@Q3|Q3}Q3~Q40Q1@Q4;Q40Q1@Q48Q49O3O3Q4:O2Q4<Q3}O1O3Q4=Q3}O1Q4>Q1@Q4>Q1@Q4>Q1@Q4?Q1@O1f6Q4>Q1@Q4>Q1@Q4?Q1@O1f6Q4CO4f6Q4>Q1@Q4?Q1@O1f6Q4AO4O4O4f2Q4BO4f1Q4>Q1@Q4?Q1@O1f6Q4>Q1@Q4@Q1@f4O2f6Q4?Q1@O1O4O4O4Q4DQ1@O1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4KQ4FQ1@O1Q4GQ4HQ4HQ4If8O6Q4TO7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4[Q4PQ4VO4Q4SO7S4hQ1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4]Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4\Q4PQ4WO4Q4SO7O7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4_Q4LO7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4`Q4^O7Q1uQ4HO1Q4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4hQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4VQ4PQ4UQ1@Q4WQ4VO3O4Q4SO7O7O8O8O8O8O8Q4aQ4cpB2124pB2125pB2126pB0127pB0128pB0129pB012:pB012;pB012<pB012>pB012?pB012@p-0p-0p-0Q1@Q1@Q1@Q1@Q1@Q1@Q10f6Q17f5Q1=O2O2Q17Q1\f1O2Q10Q17Q1\f6O2Q17f6f3O2O2Q10Q17Q29f6O2f:O2Q10Q17Q1zf6O2f<O2Q10Q17Q1\f5O2Q17f5Q1Wf6f5O2O2O2pB1000pB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112:pB112;pB112<pB112>pB112?pB112@f0Q20Q2<Q35Q1;p,1TO1Q2[p,1TO1Q2:p,1sO1Q1{p,1sO1Q1Xp,1TO1Q1Yp,1TO1fDfMfNp+01Wp+01[O>pB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OQ10Q2}Q17Q1Yp,1TO1Q2~O2O2eQ10Q17Q1\Q2[Q3@O1S4iO2Q17Q4iQ4fO2O2eQ10Q17Q1\Q2[Q1kO1S4jO2Q17Q4jQ4gO2O2eQ3]Q3^Q3`Q3bQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q4<Q3}O1Q4=Q3}O1Q4?Q1@O1Q4DQ1@O1Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4[Q4PQ4[O4Q4SO7Q4aQ4cpB2124pB2125pB2126Q17Q1\Q1\O2S4kf0pB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OQ4keQ17Q1\Q1YQ3@O1S4lO2eQ17Q1\Q1YQ1kO1S4mO2eQ3]Q3^Q3`Q3bQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q1@Q1@Q1@Q4<Q3}O1Q4=Q3}O1Q4>Q1@Q4@Q1@f2O2f1Q4BO4Q4DQ1@O1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4XQ4PQ4YQ1@Q4RQ4OQ1@Q1yQ19O1O2O3S4nO4Q4SO7Q1uQ4HO1Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4UQ1@Q4XQ4[O3Q4PQ4nO4Q4SO7O8Q4aQ4cpB2124pB2125pB2126pB0127pB0128pB0129Q1@Q1@Q1@Q17Q1Wf0f1O2Q26Q1=f2O2O2Q17Q1WQ4dQ1\O2Q26Q1=f3O2O2pB1000pB1127pB1128pB1129f0Q1Ap,1sO1Q1Yp,1TO1Q1Xp,1TO1fLO4pB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OQ17Q1WQ2~Q1\O2Q27O2eQ17Q1WQ4fQ4lO2Q3EO2eQ17Q1WQ4gQ4mO2Q3FO2ef=Q10Q17Q1\Q2\Q3@O1S4oO2Q2XQ4oQ2ZO2O2eQ10Q17Q1\Q2\Q1kO1S4pO2Q2XQ4pQ2ZO2O2ef<Q10Q17Q1\Q2]Q3@O1S4qO2Q2XQ4qQ2ZO2O2eQ10Q17Q1\Q2]Q1kO1S4rO2Q2XQ4rQ2ZO2O2ef;Q10Q17Q1\Q2^Q3@O1S4sO2Q2XQ4sQ2`O2O2eQ10Q17Q1\Q2^Q1kO1S4tO2Q2XQ4tQ2`O2O2ef3Q1@Q10Q2aQ2Xf0Q3EO2O2Q10Q17Q1\Q2cQ1@Q3Of1O3S4uO2Q2XQ4uQ2eO2O2pB1000pB1122eQ1@Q10Q2aQ2Xf0Q3FO2O2Q10Q17Q1\Q2cQ1@Q3Pf1O3S4vO2Q2XQ4vQ2eO2O2pB1000pB1122ef2Q1@Q10Q2aQ2Xf0Q3CO2O2Q10Q17Q1\Q2cQ1@Q3Qf1O3S4wO2Q2XQ4wQ2hO2O2pB1000pB1122eQ1@Q10Q2aQ2Xf0Q3DO2O2Q10Q17Q1\Q2cQ1@Q3Rf1O3S4xO2Q2XQ4xQ2hO2O2pB1000pB1122ef1Q1@Q10Q2aQ2Xf0Q3IO2O2Q10Q17Q1\Q2cQ1@Q3Sf1O3S4yO2Q2XQ4yQ2hO2O2pB1000pB1122eQ1@Q10Q2aQ2Xf0Q3JO2O2Q10Q17Q1\Q2cQ1@Q3Tf1O3S4zO2Q2XQ4zQ2hO2O2pB1000pB1122efmQ1@Q10Q2aQ2Xf0Q3MO2O2Q10Q17Q1\Q2cQ1@Q3Uf1O3S4{O2Q2XQ4{Q2eO2O2pB1000pB1122eQ1@Q10Q2aQ2Xf0Q3NO2O2Q10Q17Q1\Q2cQ1@Q3Vf1O3S4|O2Q2XQ4|Q2eO2O2pB1000pB1122eflQ2lQ1mQ1@Q2mQ3@O1S4}Q2pO3Q2lQ1mQ1@Q4}Q2rO3Q2lQ1mQ1@Q4}Q2sO3Q1mQ1@Q4}Q2tO3O2O2O2eQ2lQ1mQ1@Q2mQ1kO1S4~Q2pO3Q2lQ1mQ1@Q4~Q2rO3Q2lQ1mQ1@Q4~Q2sO3Q1mQ1@Q4~Q2tO3O2O2O2efkQ10Q17Q1:Q2uQ3@O1S50O2Q17Q50Q2vO2O2eQ10Q17Q1:Q2uQ1kO1S51O2Q17Q51Q2vO2O2efjQ10Q17Q1\Q2wQ3@O1S52O2Q10Q17Q1\Q2xQ3@O1S53O2Q17Q1WQ52Q53O2Q3MO2O2O2eQ10Q17Q1\Q2wQ1kO1S54O2Q10Q17Q1\Q2xQ1kO1S55O2Q17Q1WQ54Q55O2Q3NO2O2O2efiQ10Q10Q17Q1\Q2yQ3@O1S56O2Q17Q56Q2;O2O2Q10Q17Q1\Q2zQ3@O1S57O2Q2XQ57Q2{O2O2O2eQ10Q10Q17Q1\Q2yQ1kO1S58O2Q17Q58Q2;O2O2Q10Q17Q1\Q2zQ1kO1S59O2Q2XQ59Q2{O2O2O2eOZi2P5wf_ibpB012Pi2Q5wf_hbpB012Qi2R5wf_pbpB012Ri2S5wf_wbpB012Si2T6wf_ad2pB012Ti2U6wf_ad1pB012Ui2V7wf_wrappB012Vi2W5wf_tipB012Wi2X8wf_inlenpB012Xi2Y5wf_aipB012Yi2Z5wf_nipB012Zi2[5wf_hwpB012[i2\5wf_ihpB012\i2]5wf_mspB012]i2^5wf_slpB012^i2_7wf_lookpB012_i2`6wf_inspB012`i2a9wf_hshiftpB012ai2b8wf_hmaskpB012bi2c5wf_hlpB012ci2d6wf_hsrpB012di2e5wf_hspB012ei2f8wf_wmaskpB012fi2g5wf_plpB012gi2h6wf_wszpB012hi2i5wf_wlpB012ii2j6wf_wsrpB012ji2k5wf_wspB012kfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OLn300010000101L112k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12Pi2l1fpB212li2m5df_bipB012mi2n7df_pendpB012ni2o5df_lfpB012oi2p6df_st4pB012pi2q5df_bbpB012qi2r5df_hbpB012ri2s5df_pbpB012si2t5df_wbpB012ti2u5df_hwpB012ui2v5df_ihpB012vi2w5df_mspB012wi2x5df_slpB012xi2y7df_lookpB012yi2z6df_inspB012zi2{;df_strstartpB012{i2|7df_wrappB012|i2};df_strategypB012}i2~8df_levelpB012~i309df_methodpB0130i319df_gzheadpB0131i325df_tlpB0132i335df_blpB0133i345df_hlpB0134i355df_plpB0135i365df_wlpB0136i379df_symendpB0137i386df_pbspB0138i396df_lbspB0139i3:9df_hshiftpB013:i3;8df_hmaskpB013;i3<8df_hsizepB013<i3=8df_hbitspB013=i3>6df_wszpB013>i3?8df_wmaskpB013?i3@8df_wsizepB013@i3A8df_wbitspB013Ai3B7df_blkbpB013Bi3C7df_blkhpB013Ci3D7df_blkppB013Di3E7df_blkwpB013Ei3F9df_statuspB013FfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OYn1010000101Y113F13E13D13C13B13A13@13?13>13=13<13;13:13913813713613513413313213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12mp,1Tf0O6i3G3Hk'pB213GQ11Q13Q14Q15g0304Q14Q15Q1NQ1OQ1PQ1QQ1RQ1SQ1TQ1UQ1Vp,1TQ2~O2S5:Q1XQ5:O1O2S5;Q1YQ5;O1O2Q1\O2Q1_O2Q1_O2Q1\O2S5<Q1aQ1bQ1cQ1dQ5<O1Q1ep,5savedO1O2Q1fp,5savedO1O2Q1gp,5savedO1O2O2p,4wrapO2S5=g030TQ1dQ5=O1g0323O2O4O3O1S5>eQ5>eQ16ei3H3LwspB213Hi3I2HwpB213IpB213Ii3J1XpB013Ji3K1DpB013Kf1f0O2n2001000000121000000i3L1HpB213Lo").
Qed.

  Lemma fin_DX : DX (fst (sd_fin wrap saved T)).
  Proof.
    pose proof HDD as [D X]. pose proof (dwf_sizes s D) as (Sw & Sh & Sl & _).
    pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_look _ _ _ HW) as Vlook. unfold MIN_MATCH in HLT.
    pose proof Hk as Hk'. unfold SDK in Hk'.
    assert (EwszT : ds_window_size T = ds_window_size s) by (rewrite Hk' at 1; reflexivity).
    assert (EwsT : ds_w_size T = ds_w_size s) by (rewrite Hk' at 1; reflexivity).
    assert (EhsT : ds_hash_size T = ds_hash_size s) by (rewrite Hk' at 1; reflexivity).
    assert (EwmT : ds_w_mask T = ds_w_mask s) by (rewrite Hk' at 1; reflexivity).
    unfold sd_fin. cbv zeta. cbn [fst]. rewrite Hk'. unfold sdput. dsred.
    match goal with |- DX ?f => set (F := f) end.
    assert (Em : dmode F = dmode s) by reflexivity.
    assert (En : nsym F = nsym s) by reflexivity.
    constructor; rewrite ?Em, ?En.
    - exact (dx_cfg _ X).
    - subst F; dsred. exact (fx0_insh _ HX0).
    - subst F; dsred. lia.
    - subst F; dsred. unfold MIN_MATCH, MAX_MATCH. lia.
    - subst F; dsred. unfold MIN_MATCH, MAX_MATCH. lia.
    - subst F; dsred. left; reflexivity.
    - exact (dx_pm _ X).
    - exact (dx_matches _ X).
    - subst F; dsred. rewrite <- EwszT. exact (fx0_hw _ HX0).
    - intros _. subst F; dsred. unfold MIN_MATCH. split; [reflexivity | lia].
    - intros _. subst F; dsred. reflexivity.
    - intros _. subst F; dsred. unfold MIN_MATCH. split; [lia|]. split; [intros H; discriminate H | intros H; exfalso; lia].
    - intros Hm0. subst F; dsred. destruct (dx_st0 _ X Hm0) as (A & B & C & D'). split; [reflexivity|]. split; [lia|]. split; [exact C | exact D'].
    - subst F; dsred. rewrite Hwrap. exact (dx_wrapneg _ X).
    - intros _. subst F; dsred. reflexivity.
    - exact (dx_sn _ X).
    - exact (dx_nsym _ X).
    - exact (dx_syms _ X).
    - exact (dx_hist _ X).
    - exact (dx_opt _ X).
    - exact (dx_stat _ X).
    - intros _. subst F; dsred. pose proof (dx_nsym _ X). lia.
    - exact (dx_tfc _ X).
    - exact (dx_tdl _ X).
    - exact (dx_depth _ X).
    - exact (dx_blc _ X).
    - intros Hm. apply (CHAIN_mono _ (ds_strstart T - 1) (ds_strstart T - 1)); [subst F; dsred; lia | subst F; dsred; lia |].
      apply (CHAIN_same T); [subst F; dsred; reflexivity | subst F; dsred; reflexivity
                            | subst F; dsred; symmetry; exact EhsT | subst F; dsred; symmetry; exact EwsT
                            | subst F; dsred; symmetry; exact EwmT | exact (HCT Hm)].
    - exact (dx_pout0 _ X).
    - exact (dx_biv _ X).
  Qed.

  Lemma fin_DD : DD (fst (sd_fin wrap saved T)).
  Proof. split; [exact fin_dwf | exact fin_DX]. Qed.
End Fin.





Section SetDictMain.
  Variable s : deflate_state.
Variable zc : ZCall.
Variable dict : list Z.
  Hypothesis HDD : DD s.
  Hypothesis Hz : zstrm_okP (zc_strm zc).
  Hypothesis Hb : bytes_okP dict.
  Hypothesis Hlen : 0 < zlength dict < 2 ^ 32.

  Theorem setdict_DD : DD (fst (deflateSetDictionary_m s zc dict)).
  Proof.
    pose proof HDD as [D X]. pose proof (dwf_sizes s D) as (Sw & Sh & _).
    assert (Hwk : 0 <= ds_w_bits s /\ ds_w_size s = 2 ^ ds_w_bits s) by (pose proof (df_wbits _ D); split; [lia | exact (df_wsize _ D)]).
    rewrite sdm_unfold. cbv zeta. set (s0 := set_strm s (cstrm_of_call zc)).
    destruct (deflateStateCheck s0) eqn:Hchk; [cbn [fst]; apply DD_set_strm; exact HDD|].
    destruct (sd_bad s0) eqn:Hbad; [cbn [fst]; apply DD_set_strm; exact HDD|].
    destruct (sd_split (ds_wrap s0) (sd_s2 s0 dict) dict) as [s3 dict'] eqn:E.
    pose proof (sd3_facts s zc dict HDD Hz Hb Hlen s3 dict' Hbad E) as F3. cbv zeta in F3.
    destruct F3 as (D3 & K3 & W3 & L3 & I3 & H3 & Z3 & N3 & C3 & A3 & Ti3 & Bd & Ld & Hw1).
    unfold sd_tail. set (s4 := sd_s4 s3 dict').
    pose proof K3 as K3'. unfold SDK in K3'.
    assert (Ews3 : ds_w_size s3 = ds_w_size s) by (rewrite K3' at 1; reflexivity).
    assert (Ehs3 : ds_hash_size s3 = ds_hash_size s) by (rewrite K3' at 1; reflexivity).
    assert (K4 : SDK s s4) by (eapply SDK_trans; [exact K3 | apply SDK_strm]).
    assert (HW4 : fw_wf (ds_w_size s) (ds_hash_size s) s4).
    { rewrite <- Ews3, <- Ehs3. change (ds_w_size s3) with (ds_w_size s4). change (ds_hash_size s3) with (ds_hash_size s4).
      apply dwf_fw_wf; subst s4; unfold sd_s4; dsred.
      - apply dwf_set_strm. exact D3.
      - rewrite W3. lia.
      - lia.
      - lia.
      - rewrite arr_len_of_list. lia.
      - exact Ti3.
      - exact A3.
      - intros i Hi. rewrite arr_len_of_list in Hi. apply bytes_okP_get; [exact Bd | exact Hi]. }
    assert (X04 : FWX0 s4).
    { constructor; subst s4; unfold sd_s4; dsred.
      - rewrite I3. exact (dx_insh _ X).
      - rewrite H3, Z3. exact (dx_hw _ X). }
    assert (X4 : dmode s <> 0 -> FWX s4).
    { intros Hm. constructor; subst s4; unfold sd_s4; dsred.
      - apply (CHAIN_same s3); try reflexivity. exact (C3 Hm).
      - rewrite I3. exact (dx_insh _ X).
      - rewrite Ews3. exact N3.
      - rewrite H3, Z3. exact (dx_hw _ X).
      - exact A3. }
    assert (L4 : ds_lookahead s4 = 0) by (subst s4; unfold sd_s4; dsred; exact L3).
    assert (Ai4 : cs_avail_in (ds_strm s4) = zlength dict') by (subst s4; unfold sd_s4; dsred; reflexivity).
    assert (L4' : ds_lookahead s4 < MIN_LOOKAHEAD) by (rewrite L4; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
    pose proof (fill_window_facts (ds_w_size s) (ds_hash_size s) s4 HW4 L4') as F5. cbv zeta in F5.
    destruct F5 as (HW5 & _ & _ & HL5 & HA5 & _).
    pose proof (fill_window_FWX0 (ds_w_size s) (ds_hash_size s) s4 HW4 X04 L4') as X05.
    assert (X5 : dmode s <> 0 -> FWX (fill_window s4)) by (intros Hm; exact (proj1 (fill_window_FWX (ds_w_size s) (ds_hash_size s) (ds_w_bits s) Hwk s4 HW4 (X4 Hm) L4'))).
    pose proof (fill_window_SDK s4) as K5.
    set (t5 := fill_window s4) in *.
    assert (Hf : sd_fuel (Z.to_nat (zlength dict' + 2)) t5).
    { unfold sd_fuel. rewrite HA5, Ai4, L4. rewrite Z2Nat.id by lia. rewrite L4 in HL5.
      destruct (MIN_MATCH <=? ds_lookahead t5); lia. }
    pose proof (setdict_outer_FWX0 (ds_w_size s) (ds_hash_size s) (ds_w_bits s) Hwk (Z.to_nat (zlength dict' + 2)) t5 HW5 X05 Hf) as R. cbv zeta in R.
    destruct R as (HWT & X0T & HLT).
    assert (HCT : dmode s <> 0 -> CHAIN (setdict_outer (Z.to_nat (zlength dict' + 2)) t5)
                                        (ds_strstart (setdict_outer (Z.to_nat (zlength dict' + 2)) t5) - 1)
                                        (ds_strstart (setdict_outer (Z.to_nat (zlength dict' + 2)) t5) - 1)).
    { intros Hm. pose proof (setdict_outer_FWX (ds_w_size s) (ds_hash_size s) (ds_w_bits s) Hwk (Z.to_nat (zlength dict' + 2)) t5 HW5 (X5 Hm) Hf) as R.
      cbv zeta in R. exact (fx_chain _ (proj1 (proj2 R))). }
    pose proof (setdict_outer_SDK (Z.to_nat (zlength dict' + 2)) t5) as K6.
    set (T := setdict_outer (Z.to_nat (zlength dict' + 2)) t5) in *.
    apply (fin_DD s T (ds_wrap s0) (ds_strm s3) HDD).
    - eapply SDK_trans; [exact K4|]. eapply SDK_trans; [exact K5 | exact K6].
    - exact HWT.
    - exact X0T.
    - exact HCT.
    - exact HLT.
    - reflexivity.
  Qed.
End SetDictMain.
End RefDeflSafeI5.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflSafeI5.

Module RefDeflSafeI5b.



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateInitLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require SendModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.SendModel.RefDeflSafeL1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeFBT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Lemma wrap8_range' : forall z, 0 <= wrap8 z < 256.
Proof. intros z. pose proof (wrap8_range z). change (2 ^ 8) with 256 in H. lia. Qed.
Lemma init_u8_range : forall g b i, 0 <= init_u8 g b i < 256.
Proof. intros. unfold init_u8. apply wrap8_range'. Qed.
Lemma init_u16_range : forall g b i, 0 <= init_u16 g b i < 65536.
Proof. intros. unfold init_u16. pose proof (wrap8_range' (g (b + 2 * i))). pose proof (wrap8_range' (g (b + 2 * i + 1))). lia. Qed.
Lemma init_u32_range : forall g b i, 0 <= init_u32 g b i < 2 ^ 32.
Proof. intros. unfold init_u32. pose proof (init_u16_range g b (2 * i)). pose proof (init_u16_range g b (2 * i + 1)). lia. Qed.


Lemma cleared_get : forall (a : arr) n h, arr_len a = n -> 0 <= h < n ->
  arr_get (arr_fill (arr_set a (n - 1) NIL) 0 (n - 1) 0) h = 0.
Proof.
  intros a n h Hl Hh. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, Hl.
  destruct (Z_lt_le_dec h (n - 1)).
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (n - 1)) && ((0 <=? h) && (h <? n))) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (n - 1)) && ((0 <=? h) && (h <? n))) with false
      by (symmetry; apply andb_false_iff; left; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    replace h with (n - 1) by lia. rewrite arr_get_set_same by (rewrite Hl; lia). reflexivity.
Qed.

Section InitState.
  Variable b0 : blk.
Variable bw : blk.
Variable bp : blk.
Variable bh : blk.
Variable bb : blk.
Variable g0 : Z -> Z.
Variable gw : Z -> Z.
Variable gp : Z -> Z.
Variable gh : Z -> Z.
Variable gb : Z -> Z.
Variable cs : cstrm.
Variable wrap : Z.
Variable wb9 : Z.
Variable meml : Z.
Variable lv : Z.
Variable strat : Z.
Variable method : Z.

  
  Definition S5g : deflate_state :=
    s_pb (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 cs wrap wb9 meml) (Some (bw, gw))) (Some (bp, gp))) (Some (bh, gh))) meml) (Some (bb, gb)).

  
  Definition dFg : deflate_state :=
   {| ds_status := if wrap =? 2 then GZIP_STATE else INIT_STATE;
      ds_pending_buf := blk_bytes gb (Z.shiftl 1 (meml + 6) * 4);
      ds_pending_buf_size := Z.shiftl 1 (meml + 6) * 4;
      ds_pending_out := 0;
      ds_pending := 0;
      ds_wrap := wrap;
      ds_gzhead := 0;
      ds_gzindex := init_u64 g0 64 0;
      ds_method := wrap8 method;
      ds_last_flush := -2;
      ds_w_size := Z.shiftl 1 wb9;
      ds_w_bits := wb9;
      ds_w_mask := Z.shiftl 1 wb9 - 1;
      ds_window := blk_bytes gw (2 * Z.shiftl 1 wb9);
      ds_window_size := 2 * Z.shiftl 1 wb9;
      ds_prev := blk_ush gp (Z.shiftl 1 wb9);
      ds_head := arr_fill (arr_set (blk_ush gh (Z.shiftl 1 (meml + 7))) (Z.shiftl 1 (meml + 7) - 1) 0) 0 (Z.shiftl 1 (meml + 7) - 1) 0;
      ds_ins_h := 0;
      ds_hash_size := Z.shiftl 1 (meml + 7);
      ds_hash_bits := meml + 7;
      ds_hash_mask := Z.shiftl 1 (meml + 7) - 1;
      ds_hash_shift := (meml + 7 + MIN_MATCH - 1) / MIN_MATCH;
      ds_block_start := 0;
      ds_match_length := MIN_MATCH - 1;
      ds_prev_match := init_u32 g0 164 0;
      ds_match_available := 0;
      ds_strstart := 0;
      ds_match_start := init_u32 g0 176 0;
      ds_lookahead := 0;
      ds_prev_length := MIN_MATCH - 1;
      ds_max_chain_length := cfg_chain lv;
      ds_max_lazy_match := cfg_lazy lv;
      ds_level := lv;
      ds_strategy := strat;
      ds_good_match := cfg_good lv;
      ds_nice_match := cfg_nice lv;
      ds_dyn_ltree_fc := arr_set (arr_fill (arr_u16_of g0 212 4 573) 0 L_CODES 0) END_BLOCK (wrap16 1);
      ds_dyn_ltree_dl := arr_u16_of g0 214 4 573;
      ds_dyn_dtree_fc := arr_fill (arr_u16_of g0 2504 4 61) 0 D_CODES 0;
      ds_dyn_dtree_dl := arr_u16_of g0 2506 4 61;
      ds_bl_tree_fc := arr_fill (arr_u16_of g0 2748 4 39) 0 BL_CODES 0;
      ds_bl_tree_dl := arr_u16_of g0 2750 4 39;
      ds_l_max_code := swrap32 (init_u32 g0 2912 0);
      ds_d_max_code := swrap32 (init_u32 g0 2936 0);
      ds_bl_max_code := swrap32 (init_u32 g0 2960 0);
      ds_bl_count := arr_u16_of g0 2976 2 16;
      ds_heap := arr_s32_of g0 3008 4 573;
      ds_heap_len := swrap32 (init_u32 g0 5300 0);
      ds_heap_max := swrap32 (init_u32 g0 5304 0);
      ds_depth := arr_u8_of g0 5308 1 573;
      ds_lit_bufsize := Z.shiftl 1 (meml + 6);
      ds_sym_next := 0;
      ds_sym_end := (Z.shiftl 1 (meml + 6) - 1) * 3;
      ds_opt_len := 0;
      ds_static_len := 0;
      ds_matches := 0;
      ds_insert := 0;
      ds_bi_buf := 0;
      ds_bi_valid := 0;
      ds_high_water := 0;
      ds_self_blk := b0;
      ds_window_blk := Some bw;
      ds_prev_blk := Some bp;
      ds_head_blk := Some bh;
      ds_pending_buf_blk := Some bb;
      ds_strm := cset_adler (cset_data_type (cset_msg (cset_total_out (cset_total_in cs 0) 0) MSG_NULL) Z_UNKNOWN)
                            (if wrap =? 2 then crc32_init else adler32_init) |}.

  Lemma dFg_eq : LM (tr_init (RK0 (s_fin S5g lv strat method))) = dFg.
  Proof. reflexivity. Qed.

  Lemma reset_S5g : 0 <= wrap -> deflateReset (s_fin S5g lv strat method) = (dFg, Z_OK).
  Proof.
    intros Hw. rewrite deflateReset_eq; [| reflexivity | exact Hw].
    rewrite dFg_eq. reflexivity.
  Qed.

  Hypothesis H1 : 9 <= wb9 <= 15.
  Hypothesis H2 : 5 <= meml <= 9.
  Hypothesis H3 : 0 <= lv <= 9.
  Hypothesis H4 : 0 <= strat <= 4.
  Hypothesis H5 : 0 <= wrap <= 2.
  Hypothesis H6 : method = 8.

  Let Ews : Z.shiftl 1 wb9 = 2 ^ wb9 := Z.shiftl_1_l wb9.
  Let Ehs : Z.shiftl 1 (meml + 7) = 2 ^ (meml + 7) := Z.shiftl_1_l (meml + 7).
  Let Elbs : Z.shiftl 1 (meml + 6) = 2 ^ (meml + 6) := Z.shiftl_1_l (meml + 6).

  Lemma dFg_head0 : forall h, 0 <= h < Z.shiftl 1 (meml + 7) -> arr_get (ds_head dFg) h = 0.
  Proof.
    intros h Hh. cbn [ds_head dFg]. apply (cleared_get (blk_ush gh (Z.shiftl 1 (meml + 7)))); [| exact Hh].
    unfold blk_ush. rewrite arr_len_init. reflexivity.
  Qed.

  Lemma dFg_dwf : dwf dFg.
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefDeflSafeI6 ()) [] "p%1p%2p%3p%4p%5p%6p'2g033Fp,3wb9p,2H1O2g001HS10g00;5S11g00>US12g00;oS13Q13Q13Q13Q13Q13Q13Q13Q13g00<TS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g013PS1>Q12Q13Q14O1O1S1?p,3wb9O2S1@O2Q11Q1@Q12Q13Q13Q13Q13Q13Q13Q1<O1O1O1O1O1O1S1AO1S1BO2S1CO2g034og00UJS1Dp,4memlQ12g011MS1EQ1EQ14O1O1S1FO1S1GO2S1Hg02X5S1IQ1?p,3wb9O2S1Jg01RHS1Kg00XhS1LQ1?O2S1MQ11Q1Lp,3wb9O2Q1KQ1LQ1@O2pB1000pB1000S1NQ11Q1LQ1?O2S1Og02X]S1Pg02Y9S1QQ1?p,3wb9f1O3pB0000i202HapB0120S1RQ1OQ1PQ11Q1LQ1@O2pB1000pB1120S1SQ1IQ1?Q1Dp,4memlQ12Q13Q1EQ14O1O1S1TO1S1UO2S1VO2S1WQ1MQ11Q1LQ1VO2Q1KQ1LQ1>Q1?Q1VO2S1XO2pB1000pB1000S1YQ1OQ1PQ1QQ1?Q1Vf1O3pB0000pB0120S1ZQ1OQ1PQ11Q1LQ1XO2pB1000pB1120S1[Q1IQ1?Q1HO2S1\Q1MQ11Q1LQ1HO2Q1KQ1LQ1>Q1?Q1HO2S1]O2pB1000pB1000S1^Q1OQ1PQ1QQ1?Q1Hf1O3pB0000pB0120S1_Q1OQ1PQ11Q1LQ1]O2pB1000pB1120S1`g00?QS1ag02_cS1bg02Z=S1cO1g02`CS1dQ1cO1g02a_S1eQ1af1O2S1fg02b=S1gQ1aO1g02b[S1hg02c?S1iQ1aO1g02cjS1jg02dIS1kQ1kg02diS1lg02eIS1mQ1iQ1aO1Q1jQ1kQ1kQ1lg02fQS1nQ1iQ1aO1Q1jQ1kQ1kQ1lg02g5S1oQ1ag02hjS1pQ1aQ12Q1EQ13Q14O1O1S1qO1S1rO2S1sg02hCS1tg02g`S1uQ1aQ14O2S1vO4g02iMS1wO7Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1vQ1tQ1pQ1aQ12Q1EQ15O1S1xO1S1yO2S1zO4Q1wO7S1{O7S1|g00lDS1}Q1kO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1pQ1aQ12Q16O1S1~O2Q1tg02imS20Q1aQ1vQ1pQ1aQ1GO2S21O3S22O4Q1wO7Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ22Q1tQ1pQ1aQ12Q17O1S23O2S24O4Q1wO7S25O7O8g02l[Q1iQ1aO1Q1lO2S26g02m=f0f2g02moS27g00f5S28g02nIS29O2g00e[S2:Q28g02nif0f2O2Q29O3dg02oUQ1aQ1Lf1O3O4S2;i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124Q1aQ10Q11Q1rf0O2Q11f0Q1yO2S2<O2S2=Q10Q11Q1~Q1Df1Q1GO2S2>O2Q11Q2>Q23O2S2?O2pB1000pB1124f0p,4memlp,2H2O2S2@i257__arithpB2125i267__sat10pB2126i277__sat11pB2127i287__sat12pB2128i297__sat13pB2129i2:7__sat14pB212:i2;7__sat15pB212;O2Q10Q11Q12Q1;O1S2AQ1]O2Q11Q1]Q12Q13Q1AO1O1S2BO2O2g036XQ1VQ1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1|Q1}Q1kO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ21Q1tQ20Q1aQ1vQ1pQ1aQ1UO2O3S2CO4Q1wO7Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ2CQ1tQ1pQ1aQ12Q1EQ1FO1S2DO1S2EO2S2FO4Q1wO7O7O8Q26Q2;pB2121pB2122pB2123pB0124Q1aQ2=Q10Q11Q1GQ1Df1Q1UO2S2GO2Q11Q2GQ2EO2O2pB1000pB1124Q2@pB2125pB2126pB2127pB2128pB2129pB212:pB212;O2Q10Q11Q12Q1:O1S2HQ1XO2Q11Q1XQ1BO2S2IO2g038AQ1aQ10Q11Q1Lf0O2S2JQ1Kf0g03:9S2KQ12Q14O1Q1HO2S2LO2O2Q2:Q1ag01XdS2MQ1ag01EFS2Ng03:YS2OO1f1O3S2PQ1LO3pB1000i2<1hpB112<g01gmQ2Og03<KS2QQ1aQ2LQ1aQ1aQ10Q2JQ1Kf0f1O2O2S2RQ2:Q1aQ2MQ1ag03<gS2SQ1ag03>>S2TQ1ag03?TS2Up,2ghf2O2g00YFS2Vf2Q12Q14O1O2S2WQ1LO4Q1LQ2WQ1LO5f1O3S2XQ1LO3pB1000pB112<i2=1zpB012=f0Q1]p,3EhsO6S2YQ1aQ10Q2JQ1Kf0Q1]O2O2S2ZQ2:Q1aQ2MQ1aQ2SQ1aQ2TQ1aQ2Up,2ghQ1]O2S2[Q2VQ1]Q12Q14O1O2S2\Q1LO4S2]Q1LQ2\Q1LO5S2^f1O3S2_Q1LO3pB1000pB112<S2`g03@kS2ap,4wrapQ1?O2S2bQ28Q28Q2:Q28g03AHS2cg03AfS2dQ2dQ2dQ2dQ2dQ2dQ2dQ2aQ28Q1af0g03BCS2eg03CbS2fn0100000020000S2gQ2fO2Q2aQ2gQ2eO2O2Q2aQ2gg03EAS2hO2O2Q2aQ2gg03FaS2iO2O2Q2aQ2gg03H@S2jO2O2Q2aQ2gg03IbS2kO2O2Q2aQ2gg03KAS2lO2O2Q2aQ2gg03L`S2mO2O2O1g00h6S2nO3f0Q27Q28Q2nO2S2oQ2oi2>1bn0112>01020000pB212>Q2:Q28Q2cQ2dQ2dQ2dQ2dQ2dQ2dQ2dQ2ag01ZTS2pQ2OO1Q2fO2Q2aQ2pQ2OO1Q2eO2O2Q2aQ2pQ2OO1Q2hO2O2Q2aQ2pQ2OO1Q2iO2O2Q2aQ2pQ2OO1Q2jO2O2Q2aQ2pQ2OO1Q2kO2O2Q2aQ2pQ2OO1Q2lO2O2Q2aQ2pQ2OO1Q2mO2O2O1Q2nO3eQ2:Q28g00fUQ2OO1Q2nO3S2qei2?3Hh0pB212?Q2qeQ2YQ2`Q2:g00hoS2rg00iQS2sO1g03NAS2tQ2sp,2bwO2S2uQ1}Q2sO1O3S2vQ2QQ2rQ2sO1Q2uQ2rQ2sO1Q2rQ2sp-0f0Q1Pg03NcS2wi2@1on10112@00021000000i2A1epB012AS2xg03O@S2yQ1}Q2sO1f0O6Q2wg03O\Q2wf0O2S2zi2B2H0pB212Bi2C1HpB012Cg00hVS2{Q2vO1epB212?Q2{Q2:Q2rQ2sO1g00jbQ2OO1Q1}Q2sO1O3O1eQ2YQ2`Q2:Q2rQ2sO1Q2tQ2sp,2bpO2S2|Q1}Q2sO1O3S2}Q2QQ2rQ2sO1Q2|Q2xQ2yQ1}Q2sO1f0O6Q2wQ2zpB212BpB012CQ2{Q2}O1epB212?Q2{Q2:Q2rQ2sO1g00lfQ2OO1Q1}Q2sO1O3O1eQ2YQ2`Q2:Q2rQ2sO1Q2tQ2sp,2bhO2S2~Q1}Q2sO1O3S30Q2QQ2rQ2sO1Q2~Q2xQ2yQ1}Q2sO1f0O6Q2wQ2zpB212BpB012CQ2{Q30O1epB212?Q2{Q2:Q2rQ2sO1g00nFQ2OO1Q1}Q2sO1O3O1eQ2YQ2`Q2:Q2rQ2sO1Q2tQ2sp,2bbO2S31Q1}Q2sO1O3S32Q2QQ2rQ2sO1Q31Q2xQ2yQ1}Q2sO1f0O6Q2wQ2zpB212BpB012CQ2{Q32O1epB212?Q2{Q2:Q2rQ2sO1g00ofQ2OO1Q1}Q2sO1O3O1eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1zQ1tQ1vO4Q1wO7Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1vQ1tQ2FO4Q1wO7O7S33Q1}Q1kO1Q33O8Q26Q2;pB2121pB2122pB2123pB0124Q1aQ10Q11Q1yf0O2Q11f0Q2EO2O2Q10Q11Q1yf1O2Q11f1Q2EO2O2pB1000pB1124f0p,3wb9p,2H1O2pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q10Q11Q1yg0122S34Q2OO1O2Q11Q34Q2OO1Q2EO2O2eg00?3S35Q1aQ1@Q1aQ2:Q1af0Q1@O3pB012=Q2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1vg03P;S36Q1vO4Q1wO7Q26Q2;pB2121pB2122pB2123pB0124S37Q1aQ2:Q1af0f0O3pB1124S38f0Q1@O1S39pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q2KQ12Q14O1p,3wb9O2S3:p,3EwsO6Q2:Q1ag00AJS3;Q2OO1Q1>Q1?Q34Q2OO1O2O3eQ35Q1aQ1@Q1aQ2:Q1aQ2Vf0Q12Q14O1O2S3<Q3<O3S3=pB012=S3>Q2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1ag03PbS3?Q1aQ1vQ1pQ1aQ12Q14O1O2S3@O3S3AQ36Q3AO4Q1wO7Q26Q2;pB2121pB2122pB2123pB0124S3BQ1aQ3=pB1124S3CQ39pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q3:p,3EwsO6Q2:Q1ag013mQ2OO1Q2VQ3;Q2OO1Q12Q14O1O2O3eQ35Q1aQ1@Q1aQ2:Q1ag016nS3DQ1?f0O2S3EQ3EO3S3FpB012=Q2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1ag02jPS3GQ1aQ1pQ1aQ1?O2S3HQ1vO3S3IQ36Q3IO4Q1wO7Q26Q2;pB2121pB2122pB2123pB0124Q1aQ3FpB1124Q39pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q3:p,3EwsO6Q2:Q1ag015KQ2OO1Q3DQ1?Q3;Q2OO1O2S3JO3eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1|Q1}Q1kO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1pQ1aQ12Q13Q1TO1O1S3KO2Q1tQ22O4Q1wO7Q25O7O8Q26Q2;pB2121pB2122pB2123pB0124Q1aQ2=Q10Q11Q3KQ2>O2Q2?O2pB1000pB1124Q2@pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q10Q11Q3Kg017KS3LQ2OO1O2Q11Q3LQ2OO1Q23O2O2eQ35Q1aQ1]Q1aQ2:Q1af0Q1]O3pB012=S3MQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q37Q38f0Q1]O1S3NpB2125pB2126pB2127pB2128pB2129pB212:pB212;S3OpB212?Q2Lp,3EhsO6Q2:Q1ag00BhS3PQ2OO1Q1>Q1?Q3LQ2OO1O2O3eQ35Q1aQ1]Q3>Q2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q3BQ3CQ3NpB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q2Lp,3EhsO6Q2:Q1ag018lQ2OO1Q2VQ3PQ2OO1Q12Q14O1O2O3eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`g02WDQ2VQ1DQ1Hg00YcS3QO2Q12Q14O1O2S3RQ3QO2Q11Q1LQ3RO2Q11Q1LQ3QO2Q11Q1Lg01;oS3SQ3RQ3QO2S3TO2pB1000pB1000Q37Q38f0Q3TO1pB2125pB2126pB2127pB2128pB2129pB212:pB212;i2D7__sat16pB212DpB212?Q2:Q1ag01:MQ2OO1Q3SQ2VQ1DQ3LQ2OO1Q3QO2Q12Q14O1O2Q3QO2O3eQ2YQ2`Q35Q1aQ1XQ1aQ2:Q1af0Q1>Q1?Q2VQ1HQ12Q14O1O2S3UO2O3pB012=Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ2CQ36Q3?Q1aQ22Q3@O3O4Q1wO7Q26Q2;pB2121pB2122pB2123pB0124Q1aQ2:Q1aQ1Df0Q1UO2Q2VQ1Df0Q1GO2Q12Q14O1O2O3pB1124f0p,4memlO1pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q2:Q1aQ1VQ3UO3Q2QQ1aQ1VQ1aQ2:Q1aQ1XQ1>Q1?f0O2O3pB012=Q27Q1aQ1XO2Q3Uf0O6pB212CQ2KQ12Q14O1Q1VO2S3Vp,4ElbsO6pB212?Q2:Q1ag01<LS3WQ2OO1Q1>Q1?Q2VQ3LQ2OO1Q12Q14O1O2O2O3eQ2YQ2`Q35Q1aQ1XQ1aQ2:Q1aQ3Df0Q12Q15O1S3XO2S3YQ3YO3S3ZpB012=Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ3GQ1aQ1vQ1pQ1aQ3XO2S3[O3S3\Q36Q3\O4Q1wO7Q26Q2;pB2121pB2122pB2123pB0124Q1aQ3ZpB1124f0Q1XO1S3]pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q3Vp,4ElbsO6pB212?Q2:Q1ag01=oQ2OO1Q3DQ3WQ2OO1Q3XO2S3^O3eQ2YQ2`Q35Q1aQ1XQ1aQ2:Q1aQ3DQ3<Q12Q1EQ14O1O1S3_O2S3`Q3`O3S3apB012=Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ3GQ1aQ3AQ1pQ1aQ3_O2O3S3bQ36Q3bO4Q1wO7Q26Q2;pB2121pB2122pB2123pB0124Q1aQ3apB1124Q3]pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q3Vp,4ElbsO6pB212?Q2:Q1ag01?WQ2OO1Q3DQ2VQ3WQ2OO1Q12Q14O1O2Q3_O2O3eQ35Q1aQ1@Q1aQ2:Q1ag01A6S3cQ1ag03QES3dp,2gwQ3EO2O2Q3EO3pB012=Q2YQ2`Q2bQ28Q28Q2:Q1aQ3cQ1aQ3dp,2gwQ3DQ1?Q1@O2S3eO2S3fO2Q3eO3S3gf0Q27Q1aQ3eO2S3hQ3hn0112>00020000pB212>Q3geQ3gepB212?Q3:p,3EwsO6Q2:Q1aQ3cQ1ag01BLS3iQ2OO1O2Q3JO3eQ35Q1aQ1@Q1aQ2:Q1aQ3cQ1aQ2Up,2gpf0O2O2f0O3pB012=Q2YQ2`Q2bQ28Q28Q2:Q1aQ3cQ1aQ2Up,2gpQ1@O2S3jO2Q1@O3S3kf0Q27Q1aQ1@O2S3lQ3ln0112>00020000pB212>Q3keQ3kepB212?Q3:p,3EwsO6Q2:Q1aQ3cQ1ag01CjS3mQ2OO1O2Q3;Q2OO1O3eQ35Q1aQ1]Q1aQ2:Q1aQ3cQ1aQ2SQ1aQ2TQ1aQ2Up,2ghf0O2Q3<Q1LO4Q1LQ3<Q1LO5O2f0O3pB012=Q2YQ2`Q35Q1aQ3cQ1aQ2]O2S3nQ3MQ35Q1aQ3cQ1aQ2[O2S3oQ3MQ35Q1aQ1]Q3MQ3OQ3cQ1ag03R^S3pQ1aQ1]Q1ag03T5S3qp,2ghQ1Lf0O3i2E1ipB012ES3rO3O2g03ULS3sQ1aQ1]Q3rO3O6Q2:Q1aQ3oQ1]O3eQ3ng03VgS3tQ1aQ2[Q2\Q1LO4O6Q3cQ1aQ2^O2g03XAS3uQ1aQ2]Q1LQ2\Q1LO5O6pB212?Q2Lp,3EhsO6Q2:Q1aQ3cQ1aQ2NQ2OO1O2Q3PQ2OO1O3eQ2YQ2`Q35Q1aQ1XQ1aQ2:Q1aQ3cQ1aQ3dp,2gbQ3YO2O2Q3YO3pB012=Q2bQ28Q28Q2:Q1aQ3cQ1aQ3dp,2gbQ3DQ1XQ3XO2S3vO2S3wO2Q3vO3S3xf0Q27Q1aQ3vO2S3yQ3yn0112>00020000pB212>Q3xeQ3xeQ3Vp,4ElbsO6pB212?Q2:Q1aQ3cQ1ag01FbS3zQ2OO1O2Q3^O3eQ2YQ2`Q35Q1aQ3cQ1aQ2SQ1ag03Y\S3{p,2g0Q12Q13Q13Q1EQ13Q1EQ1TO1O1O1S3|O1O1O1S3}Q3XQ12Q1EQ13Q1EQ1EQ1EQ1EQ16O1O1O1O1O1O1O1S3~O4S40Q1Lg03[;S41Q1LO5S42O2S43Q1aQ10Q2:Q1af0Q3~O3S44Q10Q2:Q1aQ3cQ1aQ3{p,2g0Q12Q13Q1EQ3|O1O1O1S45Q3XQ3~O4O2Q3~O3S46Q10Q2:Q1aQ3cQ1aQ2SQ1aQ3{p,2g0Q12Q13Q13Q13Q1EQ13Q13Q1EQ1EQ1xO1O1S47O1O1O1O1S48O1O1O1S49Q3XQ12Q1EQ13Q2DO1O1O1S4:O4S4;Q1Lg03\WS4<Q1LO5O2S4=Q4:O3Q10Q2:Q1aQ3cQ1aQ3{p,2g0Q12Q13Q1EQ48O1O1O1S4>Q3XQ4:O4O2Q4:O3S4?Q10Q2:Q1aQ3cQ1aQ2SQ1aQ3{p,2g0Q12Q13Q13Q1EQ1EQ1EQ1EQ13Q1EQ13Q1qO1S4@O1O1S4AO1O1O1O1S4BO1O1O1S4CQ3XQ12Q47O1S4DO4S4EQ1Lg03^3S4FQ1LO5O2S4GQ4DO3Q10Q2:Q1aQ3cQ1aQ3{p,2g0Q12Q13Q1EQ4BO1O1O1S4HQ3XQ4DO4O2Q4DO3Q10Q2:Q1aQ3cQ1aQ3{p,2g0Q12Q13Q13Q13Q13Q13Q1EQ13Q1EQ1EQ1qO1S4IO1S4JO1O1O1O1O1O1O1O1S4KQ1?Q23O4O2Q23O3Q10Q2:Q1aQ3cQ1ag03_Pp,2g0Q12Q13Q13Q13Q13Q13Q13Q1EQ4JO1O1O1O1O1O1O1O1S4LQ3XQ3~O4O2Q3~O3Q2:Q1aQ3cQ1ag03`op,2g0Q12Q13Q13Q1EQ1EQ1EQ1EQ13Q1EQ13Q4@O1O1S4MO1O1O1O1O1O1O1O1S4NQ12Q14O1Q3~O4O2Q3~O3O2O2O2S4OO2O2S4PO2O2O2pB012=S4QQ35Q1aQ3cQ1aQ40O2S4RQ4QQ35Q1aQ3cQ1aQ4;O2S4SQ1aQ10Q2:Q1aQ4RQ3~O3S4TQ10Q46Q10Q2:Q1af0Q4:O3S4UQ4PO2O2O2pB012=Q35Q1aQ3cQ1aQ4EO2S4VQ1aQ10Q4TQ10Q46Q10Q2:Q1aQ4SQ4:O3S4WQ10Q4?Q10Q2:Q1af0Q4DO3S4XQ4OO2O2O2O2O2pB012=Q35Q1aQ3~Q1aQ10Q44Q10Q2:Q1aQ3cQ1aQ3pQ1aQ3~Q1aQ3qp,2g0Q1DQ45Q3DQ3Xf0O2S4YO2Q1LO3pB012ES4ZO3O2S4[Q3~O3Q10Q2:Q1aQ3cQ1aQ3pQ1aQ4:Q1aQ3qp,2g0Q1DQ49Q4YO2Q1LO3pB012ES4\O3O2S4]Q4:O3Q10Q2:Q1aQ3cQ1aQ3pQ1aQ4:Q1aQ3qp,2g0Q1DQ4>Q4YO2Q1LO3pB012ES4^O3O2S4_Q4:O3Q10Q2:Q1aQ3cQ1aQ3pQ1aQ4DQ1aQ3qp,2g0Q1DQ4CQ4YO2Q1LO3pB012ES4`O3O2S4aQ4DO3Q10Q2:Q1aQ3cQ1aQ3pQ1aQ4DQ1aQ3qp,2g0Q1DQ4HQ4YO2Q1LO3pB012ES4bO3O2S4cQ4DO3Q10Q2:Q1aQ3cQ1aQ3pQ1aQ23Q1aQ3qp,2g0Q1DQ4KQ3EO2Q1LO3pB012ES4dO3O2S4eQ23O3Q10Q2:Q1aQ3cQ1aQ3pQ1aQ3~Q1ag03bMg03ccS4fp,2g0Q1DQ4LQ4YO2Q1LO3O1pB012ES4gO3O2S4hQ3~O3Q2:Q1aQ3cQ1aQ3pQ1aQ3~Q1ag03e:S4ip,2g0Q1DQ4NQ3DQ12Q14O1f0O2O2Q1LO3pB012ES4jO3O2S4kQ3~O3S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2O2pB012=Q35Q1aQ3~Q1aQ10Q2:Q1aQ3~Q3~O3S4sQ10Q44Q4rO2O2pB012=Q35Q1aQ4:Q1aQ10Q4sQ10Q4sQ10Q4UQ4qO2O2O2pB012=Q35Q1aQ4:Q1aQ10Q4sQ10Q4sQ10Q2:Q1aQ4:Q4:O3S4tQ10Q4UQ4pO2O2O2O2pB012=Q35Q1aQ4DQ1aQ10Q4sQ10Q4sQ10Q4tQ10Q4tQ10Q4XQ4oO2O2O2O2O2pB012=Q35Q1aQ4DQ1aQ10Q4sQ10Q4sQ10Q4tQ10Q4tQ10Q2:Q1aQ4DQ4DO3S4uQ10Q4XQ4nO2O2O2O2O2O2pB012=Q35Q1aQ23Q1aQ10Q4sQ10Q4sQ10Q4tQ10Q4tQ10Q4uQ10Q4uQ10Q2:Q1af0Q23O3Q4mO2O2O2O2O2O2O2pB012=Q35Q1aQ3~Q1aQ10Q4sQ10Q4sQ10Q4tQ10Q4tQ10Q4uQ10Q4uQ10Q2:Q1aQ23Q23O3S4vQ10Q44Q4lO2O2O2O2O2O2O2O2pB012=Q35Q1aQ3~Q1aQ10Q4sQ10Q4sQ10Q4tQ10Q4tQ10Q4uQ10Q4uQ10Q4vQ10Q4sQ44O2O2O2O2O2O2O2O2pB012=Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1bQ1cO1Q1dQ1cO1g02aAS4wQ1aO1Q1gQ1aO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1pQ1aQ3~O2S4xQ36Q4xO4Q1wO7S4yQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ4yQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1pQ1aQ4:O2S4zQ36Q4zO4Q1wO7S4{Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ4{Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1pQ1aQ4DO2S4|Q36Q4|O4Q1wO7S4}Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ4}Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ24Q36Q24O4Q1wO7Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ4yQ4yO7O7O7O7O7O7O7O7Q26Q2;pB2121pB2122pB2123Q10Q4sQ10Q4sQ10Q4tQ10Q4tQ10Q4uQ10Q4uQ10Q4vQ10Q4sQ4sO2O2O2O2O2O2O2O2S4~f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q4~eQ4kQ3sQ1aQ3~Q4jO3O6Q4hQ3sQ1aQ3~Q4gO3O6Q4eQ3sQ1aQ23Q4dO3O6Q4cQ3sQ1aQ4DQ4bO3O6Q4aQ3sQ1aQ4DQ4`O3O6Q4_Q3sQ1aQ4:Q4^O3O6Q4]Q3sQ1aQ4:Q4\O3O6Q4[Q3sQ1aQ3~Q4ZO3O6Q3cQ1aQ3pQ1aQ3~Q1aQ3qp,2g0Q1DQ3}Q4YO2Q1LO3pB012ES50O3O2Q3sQ1aQ3~Q50O3O6Q10Q4TQ10Q46Q10Q4WQ10Q4?Q10Q2:Q1aQ4VQ4DO3Q4OO2O2O2O2O2eQ4GQ3uQ1aQ4EQ1LQ4FQ1LO5O6Q4=Q3uQ1aQ4;Q1LQ4<Q1LO5O6Q43Q3uQ1aQ40Q1LQ41Q1LO5O6Q3cQ1aQ2TQ1aQ42g03fPS51g03gnQ12Q14O1O1S52O4O2Q3tQ1aQ42Q51Q52O4O6Q10Q2:Q1aQ3cQ1ag02:PQ2OO1O2Q3~O3Q10Q2:Q1aQ3cQ1ag02<4Q2OO1O2Q3~O3Q10Q2:Q1aQ3cQ1ag02=XQ2OO1O2Q4:O3Q10Q2:Q1aQ3cQ1ag02?<Q2OO1O2Q4:O3Q10Q2:Q1aQ3cQ1ag02@`Q2OO1O2Q4DO3Q10Q2:Q1aQ3cQ1ag02BBQ2OO1O2Q4DO3Q10Q2:Q1aQ3cQ1ag02HKQ2OO1O2Q23O3Q10Q2:Q1aQ3cQ1ag02IkQ2OO1O2Q3~O3Q2:Q1aQ3cQ1ag02NGQ2OO1O2Q3~O3O2O2O2O2O2O2O2O2eg01HES53Q2OO1epB212?Q53Q2OO1eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1bQ1cO1Q1dQ1cO1Q4wQ1aO1Q1gQ1aO1Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1pQ1aQ1LO2S54Q36Q54O4Q1wO7Q26Q2;pB2121pB2122pB2123Q2:Q1aQ1LQ1LO3f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q2:Q1ag01I`Q2OO1Q1LO3eQ2YQ2`Q35Q1aQ1~Q1aQ2:Q1ag03iCf0O1g01L\S55O3i2F6methodpB012FQ27Q1aQ55O2p,6methodp,2H6O6pB212?Q2:Q1ag01K>Q2OO1Q55O3eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ54Q1tQ1vO4Q1wO7S56Q1{O7S57Q1}Q1kO1Q57O8Q26Q2;pB2121pB2122pB2123pB0124Q1aQ10Q2JQ2<O2Q10Q11Q1Lf1O2S58Q11f1Q1yO2O2pB1000pB1124f0p,2lvp,2H3O2pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q10Q11Q1Lg01N5S59Q2OO1O2Q11Q59Q2OO1Q1yO2O2eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ56Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1vQ1tQ3[O4Q1wO7O7S5:Q1}Q1kO1Q5:O8Q26Q2;pB2121pB2122pB2123pB0124Q1aQ10Q2JQ11f0Q3XO2O2Q10Q58Q11f1Q3XO2O2pB1000pB1124f0p,5stratp,2H4O2pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q10Q11Q1Lp,5stratO2Q11p,5stratg01Q2S5;O2O2epB212?Q10Q11Q1Lg01ORS5<Q2OO1O2Q11Q5<Q2OO1Q5;O2O2eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ56Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1vQ1tQ3HO4Q1wO7S5=O7Q1}Q1kO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1pQ1ag00;QQ13Q14O1O1S5>O2S5?Q1tQ1vO4Q1wO7Q5=O7O8Q26Q2;pB2121pB2122pB2123pB0124Q1aQ10Q2JQ11f0Q1?O2O2Q10Q11Q5>f1O2Q11f1Q1?O2O2pB1000pB1124f0p,4wrapp,2H5O2pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q10Q11Q5>g00=9S5@Q2OO1O2Q11Q5@Q2OO1Q1?O2O2eQ2YQ2`Q1JQ1NQ1RQ1SQ1IQ1?Q12Q18O1S5AO2S5BQ1MQ11Q1LQ5AO2Q1KQ1LQ1>Q1?Q5AO2S5CO2S5DpB1000pB1000S5EQ1OQ1PQ1QQ1?Q5Af1O3pB0000pB0120S5FQ1OQ1PQ11Q1LQ5CO2pB1000pB1120S5GQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1bQ1cO1Q1dQ1cO1Q4wQ1aO1Q1gQ1aO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ54Q1tQ54O4Q1wO7S5HQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ54g02k3S5Ig02kZS5JQ1aQ3Hg02l=S5KQ18O1O3S5LO4Q1wO7O7Q26Q2;pB2121pB2122pB2123Q10Q11Q1LQ1LO2S5MQ5DO2f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212Di2G7__sat17pB212GpB212?S5NQ10Q11Q1Lg00UgS5OQ2OO1O2Q1KQ5OQ2OO1Q5CO2O2eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1bQ1cO1Q1dQ1cO1Q4wQ1aO1Q1gQ1aO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ5HQ5HO7Q26Q2;pB2121pB2122pB2123Q10Q5MQ5MO2f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q10Q11Q1Lg01RdS5PQ2OO1O2Q11Q5PQ2OO1Q5OQ2OO1O2O2eQ2YQ2`Q2:g03jWS5Qg03k=Q1LQ1LO2S5Rg03k^S5SO3Q2QQ5QQ5RQ5QQ5Qp-0f0Q1PQ2wQ2wi2H1cn0112H0003000000pB012AQ2yQ5Sf0O6Q2wQ2zpB212BpB012CQ5MepB212?Q11Q1Lg00WGS5TQ2OO1O2eQ35Q1aQ1@Q1aQ11Q1DQ1LQ1LO2S5UQ3EO2pB012=Q2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`p-0p-0p-0Q1aQ1aQ1ag02Y]Q1cg03lDg02\>S5VQ1ag02]FS5WO2S5Xg02Zig02[UQ1aQ5XQ5VQ1ag02\gS5YQ5YQ5YQ5YQ5WO1O1O1O1O2O3g02_7O2O2Q1bQ1cO1O3S5ZQ1dQ1cO1g02`cQ1aQ1eQ1af2O2f1Q1eQ1af3O2O4S5[Q1gQ1aO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1pQ1aQ1=O2Q1tQ1vO4Q1wO7g02emS5\Q1iQ1aO1Q1jQ1kQ1kQ1lf5O6S5]O7Q1}Q1kO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1sQ1tQ1uQ1aQ1EQ14O1O2O4Q1wO7Q5\Q1iQ1aO1Q1jQ1kQ1kQ1lf6O6O7S5^Q1}Q1kO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1zQ1tQ1uQ1aQ13Q14O1O2O4Q1wO7Q5\Q1iQ1aO1Q1jQ1kQ1kQ1lf7O6O7S5_Q1}Q1kO1Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ20Q1aQ54Q54O3S5`Q1tQ3IO4Q1wO7O8O8O8Q26Q2;pB2121pB2122pB2123pB0124i2I4__x2pB012Ii2J4__x3pB012Ji2K4__p1pB012Ki2L4__p2pB012Li2M4__p3pB012Mp-0p-0p-0Q1aQ1aQ1aQ10Q11Q1=f0O2f3O2Q10Q11Q1rf3O2f5O2S5aQ10Q11Q1yf3O2f7O2S5bQ11Q5UQ3DQ1?f3O2O2pB1000pB1000pB1000pB1124pB112IpB112JpB112KpB112LpB112Mf0Q11p,3wb9Q2EO2S5cQ11p,4memlQ1yO2S5dQ1Cp,4memlp,3wb9Q1@f;p,2H2p,2H1O9pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q3:p,3EwsO6Q11Q1DQ5OQ2OO1Q5TQ2OO1O2Q3JO2eQ2YQ2`g03m0p,2g0Q12Q13Q13Q13Q13Q4IO1O1O1O1O1S5eQ1LO3Q10Q11Q1LQ4fp,2g0Q5eQ1LO3S5fO2Q1KQ5fQ5CO2O2Q1JQ1NQ1RQ1SQ5BQ5EQ5FQ5GQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1aQ1bQ1cO1Q1dQ1cO1Q1fQ1gQ1aO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ56Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1vQ5IQ5LO4Q1wO7O7S5gQ1}Q1kO1Q5gO8Q26Q2;pB2121pB2122pB2123pB0124Q1aQ10Q2JQ1Kf0Q5CO2O2Q10Q58Q1Kf1Q5CO2O2pB1000pB1124f0Q5ff9O2pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212DpB212GpB212CpB212?Q10Q11Q1Lg01TBS5hQ2OO1O2Q1KQ5hQ2OO1Q5CO2O2eQ5NQ10Q11Q1Lg01UeS5iQ2OO1O2Q1KQ5iQ2OO1Q5CO2O2eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1IQ1?Q12Q19O1S5jO2Q1MQ11Q1LQ5jO2Q1KQ1LQ1>Q1?Q5jO2S5kO2S5lpB1000pB1000Q1OQ1PQ1QQ1?Q5jf1O3pB0000pB0120Q1OQ1PQ11Q1LQ5kO2pB1000pB1120Q1bQ1cO1Q1dQ1cO1Q4wQ1aO1Q1gQ1aO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ5HQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ54Q5IQ5JQ1aQ3HQ5KQ19O1O3O4Q1wO7O7Q26Q2;pB2121pB2122pB2123Q10Q5MQ5lO2f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212DpB212GpB212?Q10Q11Q1Lg01WBS5mQ2OO1O2Q1KQ5mQ2OO1Q5kO2O2eQ35Q1aQ1@Q1aQ1aQ10Q2JQ1Kf0Q3DQ1?f1O2O2O2Q10Q11Q1LQ2MQ1aQ3dp,2gwQ3DQ1?f2O2O2f1O3S5nO2Q1KQ5nQ2AO2O2pB1000pB112EpB012=Q2YQ2`Q1aQ10Q2JQ1Kf0Q3eO2O2Q35Q1aQ4ip,2gwQ1Lf1O3Q1aQ10Q2JQ1Kf0Q2AO2O2pB012=S5og03ncS5pp,2gwQ1Lf1O3Q2MQ1aQ3pQ1aQ3eQ1aQ4ip,2gwQ1Lf0O3pB012ES5qO3f1O3g040US5rQ1aQ3eQ5qf1O4O6Q10Q11Q1LQ2MQ1aQ3ff1O3S5sO2Q1KQ5sQ2AO2O2ei2N2HipB012NpB012EpB212?Q3:p,3EwsO6Q1aQ10Q2JQ1Kf0Q3JO2O2Q10Q11Q1LQ2MQ1aQ3iQ2OO1f1O3S5tO2Q1KQ5tQ2AO2O2pB1000pB112EeQ35Q1aQ1@Q1aQ1aQ2RQ10Q11Q1LQ2MQ1aQ2Up,2gpf2O2f1O3S5uO2Q1KQ5uQ2BO2O2pB1000pB112EpB012=Q2YQ2`Q1aQ10Q2JQ1Kf0Q1@O2O2Q35Q1aQ3qp,2gpQ1Lf1O3Q1aQ10Q2JQ1Kf0Q2BO2O2pB012=S5vg0420p,2gpQ1Lf1O3Q2MQ1aQ3pQ1aQ1@Q1aQ3qp,2gpQ1Lf0O3pB012ES5wO3f1O3Q5rQ1aQ1@Q5wf1O4O6Q10Q11Q1LQ2MQ1aQ3jf1O3S5xO2Q1KQ5xQ2BO2O2epB012NpB012EpB212?Q3:p,3EwsO6Q1aQ10Q2JQ1Kf0Q3;Q2OO1O2O2Q10Q11Q1LQ2MQ1aQ3mQ2OO1f1O3S5yO2Q1KQ5yQ2BO2O2pB1000pB112EeQ35Q1aQ1]Q1aQ1aQ2RQ10Q11Q1LQ2XO2Q1KQ2XQ2BO2O2pB1000pB112EpB012=Q2YQ2`Q1aQ2ZQ35Q1aQ1LQ5vQ1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1bQ1cO1Q1dQ1cO1Q4wQ1aO1Q1gQ1aO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ5HQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ54Q5IQ1pQ1aQ2BO2O4Q1wO7O7Q26Q2;pB2121pB2122pB2123Q10Q5MQ1KQ1LQ2BO2O2f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q2_f2f1f0O2O6pB012NpB012EpB212?Q2Lp,3EhsO6Q1aQ10Q2JQ1Kf0Q3PQ2OO1O2O2Q10Q11Q1LQ2PO2Q1KQ2PQ2BO2O2pB1000pB112EeQ2YQ2`Q35Q1aQ1XQ1aQ1aQ10Q2JQ1Kf0Q3Df1Q3XO2O2O2Q10Q11Q1LQ2MQ1aQ3dp,2gbQ3Df2Q3XO2O2f1O3S5zO2Q1KQ5zQ2AO2O2pB1000pB112EpB012=Q1aQ10Q2JQ1Kf0Q3vO2O2Q35Q1aQ4ip,2gbQ1Lf1O3Q5oQ5pp,2gbQ1Lf1O3Q2MQ1aQ3pQ1aQ3vQ1aQ4ip,2gbQ1Lf0O3pB012ES5{O3f1O3Q5rQ1aQ3vQ5{f1O4O6Q10Q11Q1LQ2MQ1aQ3wf1O3S5|O2Q1KQ5|Q2AO2O2epB012NpB012EQ3Vp,4ElbsO6pB212?Q1aQ10Q2JQ1Kf0Q3^O2O2Q10Q11Q1LQ2MQ1aQ3zQ2OO1f1O3S5}O2Q1KQ5}Q2AO2O2pB1000pB112EeQ2YQ2`Q2bQ28Q28g01Z:S5~Q2:Q1aQ28Q1af0Q12Q1EQ13Q13Q1FO1O1S60O1O1S61Q12Q4AO1S62n0100000020000S63Q62O3Q5~Q2:Q1aQ63Q61O3Q5~Q2:Q1aQ63Q12Q1EQ13Q60O1O1O1S64O3Q2:Q1aQ63Q12Q13Q1EQ13Q1EQ4MO1O1O1O1O1S65O3O2O2O2f0Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1bQ1cO1Q1dQ1cO1Q4wQ1aO1Q1gQ1aO1g043cS66Q1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1pQ1aQ61O2S67Q36Q1pQ1aQ62O2S68O4Q1wO7Q66Q1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ67Q36Q67O4Q1wO7Q66Q1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ67Q36Q1pQ1aQ64O2S69O4Q1wO7Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ67Q36Q1pQ1aQ65O2S6:O4Q1wO7O7O7O7Q26Q2;pB2121pB2122pB2123Q5~Q2:Q1aQ61Q62O3Q5~Q2:Q1aQ61Q61O3Q5~Q2:Q1aQ61Q64O3Q2:Q1aQ61Q65O3O2O2O2f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1bQ1cO1Q1dQ1cO1Q4wQ1aO1Q1gQ1aO1Q66Q1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ68Q36Q68O4Q1wO7Q66Q1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ68Q36Q67O4Q1wO7Q66Q1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ68Q36Q69O4Q1wO7Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ68Q36Q6:O4Q1wO7O7O7O7Q26Q2;pB2121pB2122pB2123Q5~Q2:Q1aQ62Q62O3Q5~Q2:Q1aQ62Q61O3Q5~Q2:Q1aQ62Q64O3Q2:Q1aQ62Q65O3O2O2O2f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;n0112>01020101pB212>Q5~Q2:Q1aQ28Q1aQ2bQ2eQ2fn0100000020000S6;Q62O3Q5~Q2:Q1aQ6;Q61O3Q5~Q2:Q1aQ6;Q64O3Q2:Q1aQ6;Q65O3O2O2O2epB212?Q5~Q2:Q1aQ2pQ2OO1Q62O3Q5~Q2:Q1aQ2pQ2OO1Q61O3Q5~Q2:Q1aQ2pQ2OO1Q64O3Q2:Q1aQ2pQ2OO1Q65O3O2O2O2eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1bQ1cO1Q1dQ1cO1Q4wQ1aO1Q1gQ1aO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ5?Q1tQ5?O4Q1wO7Q1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ5?Q1tQ1sO4Q1wO7O7Q26Q2;pB2121pB2122pB2123Q10Q11Q5>Q5>O2Q11Q5>Q1rO2O2f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212?Q10Q11Q5>g01\2S6<Q2OO1O2Q11Q6<Q2OO1Q1rO2O2eQ2YQ2`Q35Q1aQ1XQ1aQ10Q5MQ10Q5MQ11Q5UQ3YO2O2O2pB012=Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`p-0p-0p-0Q1aQ1aQ1aQ5ZQ1dQ1cO1Q5[Q1gQ1aO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ1pQ1aQ2HO2Q1tQ1vO4Q1wO7Q5]O7Q1}Q1kO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ5^Q1}Q1kO1Q1hQ1iQ1aO1Q1jQ1kQ1kQ1lQ5_Q1}Q1kO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ5HQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ5HQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ5`Q1tQ3\O4Q1wO7O7O7O8O8O8Q26Q2;pB2121pB2122pB2123pB0124pB012IpB012JpB012KpB012LpB012Mp-0p-0p-0Q1aQ1aQ1aQ10Q11Q2Hf0O2f3O2Q5aQ5bQ10Q5MQ10Q5MQ11Q5UQ3Df3Q3XO2O2O2O2pB1000pB1000pB1000pB1124pB112IpB112JpB112KpB112LpB112Mf0Q5cQ5dQ2Ip,4memlp,3wb9Q1Xf9p,2H2p,2H1O9pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q3Vp,4ElbsO6pB212?Q10Q11Q1Lg01]TS6=Q2OO1O2Q10Q11Q1Lg01_7S6>Q2OO1O2Q11Q1DQ6=Q2OO1Q6>Q2OO1O2Q3^O2O2O2eQ2YQ2`Q1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`Q1IQ1?Q23O2Q1MQ11Q1LQ23O2S6?Q1KQ1LQ1>Q1?Q23O2S6@O2S6ApB1000pB1000Q1OQ1PQ1QQ1?Q23f1O3pB0000pB0120Q1OQ1PQ11Q1LQ6@O2pB1000pB1120Q1bQ1cO1Q1dQ1cO1Q4wQ1aO1Q1gQ1aO1Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ5HQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ54Q1tQ24O4Q1wO7O7Q1mQ1iQ1aO1Q1jQ1kQ1kQ1lQ5HQ1nQ1iQ1aO1Q1jQ1kQ1kQ1lQ1oQ1aQ54Q5IQ5JQ1aQ3HQ5KQ17O1O3O4Q1wO7O7O7Q26Q2;pB2121pB2122pB2123Q10Q10Q5MQ6?O2Q10Q5MQ6AO2O2f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212DpB212GpB212?Q10Q10Q11Q1Lg01`VS6BQ2OO1O2Q11Q6BQ2OO1Q23O2O2Q10Q11Q1Lg01b6S6CQ2OO1O2Q1KQ6CQ2OO1Q6@O2O2O2eOZpB212?i2O2R3pB212Oi2P2R2pB212Pi2Q2R1pB212Qo").
Qed.

  Lemma dFg_BQ : BQ dFg /\ nsym dFg = 0.
  Proof.
    apply BQ_fresh; cbn [ds_sym_next ds_dyn_ltree_fc ds_dyn_dtree_fc ds_bl_tree_fc dFg].
    - reflexivity.
    - intros c Hc. unfold L_CODES, LITERALS, LENGTH_CODES in *. rewrite arr_get_set. unfold arr_inb. rewrite arr_len_fill. unfold arr_u16_of. rewrite arr_len_init.
      unfold END_BLOCK. destruct (Z.eqb_spec 256 c) as [<-|Hne].
      + replace ((256 =? 256) && ((0 <=? 256) && (256 <? 573))) with true by reflexivity. reflexivity.
      + replace (256 =? c) with false by (symmetry; apply Z.eqb_neq; exact Hne). cbn [andb].
        rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_init.
        replace ((0 <=? c) && (c <? 0 + Z.max 0 286) && ((0 <=? c) && (c <? 573))) with true
          by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
        try replace (c =? 256) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    - intros d Hd. unfold D_CODES in *. rewrite arr_get_fill. unfold arr_inb, arr_u16_of. rewrite arr_len_init.
      replace ((0 <=? d) && (d <? 0 + Z.max 0 30) && ((0 <=? d) && (d <? 61))) with true
        by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
    - intros b Hb. unfold BL_CODES in *. rewrite arr_get_fill. unfold arr_inb, arr_u16_of. rewrite arr_len_init.
      replace ((0 <=? b) && (b <? 0 + Z.max 0 19) && ((0 <=? b) && (b <? 39))) with true
        by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
  Qed.

  Lemma u16_cells : forall g off st n i, 0 <= arr_get (arr_u16_of g off st n) i < 65536.
  Proof. intros. unfold arr_u16_of. rewrite arr_get_init. apply init_u16_range. Qed.

  Lemma fill_cells : forall (a : arr) ofs n i, (forall j, 0 <= arr_get a j < 65536) -> 0 <= arr_get (arr_fill a ofs n 0) i < 65536.
  Proof. intros a ofs n i Ha. rewrite arr_get_fill. destruct (_ && _); [lia | apply Ha]. Qed.

  Lemma dFg_DX : DX dFg.
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefDeflSafeI6 ()) [] "p%1p%2p%3p%4p'2g033Fp,3wb9p,2H1O2g001HS10g00;5S11g00>US12g00;oS13Q13Q13Q13Q13Q13Q13Q13Q13g00<TS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g013PS1>Q12Q13Q14O1O1S1?p,3wb9O2S1@O2Q11Q1@Q12Q13Q13Q13Q13Q13Q13Q1<O1O1O1O1O1O1S1AO1S1BO2S1CO2g034og00UJS1Dp,4memlQ12g011MS1EQ1EQ14O1O1S1FO1S1GO2S1Hg02X5S1IQ1?p,3wb9O2S1Jg01RHS1Kg00XhS1LQ1?O2S1MQ11Q1Lp,3wb9O2Q1KQ1LQ1@O2pB1000pB1000S1NQ11Q1LQ1?O2S1Og02X]S1Pg02Y9S1QQ1?p,3wb9f1O3pB0000i202HapB0120S1RQ1OQ1PQ11Q1LQ1@O2S1SpB1000pB1120S1TQ1IQ1?Q1Dp,4memlQ12Q13Q1EQ14O1O1S1UO1S1VO2S1WO2S1XQ1MQ11Q1LQ1WO2Q1KQ1LQ1>Q1?Q1WO2S1YO2pB1000pB1000S1ZQ1OQ1PQ1QQ1?Q1Wf1O3pB0000pB0120S1[Q1OQ1PQ11Q1LQ1YO2pB1000pB1120S1\Q1IQ1?Q1HO2S1]Q1MQ11Q1LQ1HO2Q1KQ1LQ1>Q1?Q1HO2S1^O2pB1000pB1000S1_Q1OQ1PQ1QQ1?Q1Hf1O3pB0000pB0120S1`Q1OQ1PQ11Q1LQ1^O2pB1000pB1120S1ag00?QS1bg02_cS1cg02Z=S1dO1g02`CS1eQ1dO1g02a_S1fQ1bf1O2S1gg02b=S1hQ1bO1g02b[S1ig02c?S1jQ1bO1g02cjS1kg02dIS1lQ1lg02diS1mg02eIS1nQ1jQ1bO1Q1kQ1lQ1lQ1mg02fQS1oQ1jQ1bO1Q1kQ1lQ1lQ1mg02g5S1pQ1bg02hjS1qQ1bQ12Q1EQ13Q14O1O1S1rO1S1sO2S1tg02hCS1ug02g`S1vQ1bQ14O2S1wO4g02iMS1xO7Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ1wQ1uQ1qQ1bQ12Q1EQ15O1S1yO1S1zO2S1{O4Q1xO7O7S1|g00lDS1}Q1lO1Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ1qQ1bQ12Q16O1S1~O2Q1ug02imS20Q1bQ1wQ1qQ1bQ1GO2S21O3S22O4Q1xO7Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ22Q1uQ1qQ1bQ12Q17O1S23O2O4Q1xO7O7O8g02l[Q1jQ1bO1Q1mO2S24g02m=f0f2g02mog00f5S25g02nIS26O2g00e[S27Q25g02nif0f2O2Q26O3dg02oUQ1bQ1Lf1O3O4S28i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124Q1bQ10Q11Q1sf0O2Q11f0Q1zO2O2S29Q10Q11Q1~Q1Df1Q1GO2S2:O2Q11Q2:Q23O2O2pB1000pB1124f0p,4memlp,2H2O2S2;i257__arithpB2125i267__sat10pB2126i277__sat11pB2127i287__sat12pB2128i297__sat13pB2129i2:7__sat14pB212:i2;7__sat15pB212;O2Q10Q11Q12Q1;O1S2<Q1^O2Q11Q1^Q12Q13Q1AO1O1S2=O2O2g036XQ1WQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1bQ1cQ1dO1Q1eQ1dO1Q1gQ1hQ1bO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1|Q1}Q1lO1Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ21Q1uQ20Q1bQ1wQ1qQ1bQ1VO2O3S2>O4Q1xO7Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2>Q1uQ1qQ1bQ12Q1EQ1FO1S2?O1S2@O2O4Q1xO7O7O8Q24Q28pB2121pB2122pB2123pB0124Q1bQ29Q10Q11Q1GQ1Df1Q1VO2S2AO2Q11Q2AQ2@O2O2pB1000pB1124Q2;pB2125pB2126pB2127pB2128pB2129pB212:pB212;O2Q10Q11Q12Q1:O1S2BQ1YO2Q11Q1YQ1BO2S2CO2g044GQ10g046<S2Dg03:YS2EO1Q27Q1bg047US2FQ2EO1Q1LO3S2GO2Q10Q2DQ2EO1Q2Gg003>S2HQ2EO1f0Q2DQ2EO1Q10Q27Q1bg02OdS2IQ2EO1g016nS2JQ12Q1EQ14O1O1S2KQ2FQ2EO1O2O3S2LQ10Q11Q1LQ2FQ2EO1O2S2MQ10Q1bQ10Q11Q1Lf0O2S2NQ1Kf0Q2FQ2EO1O2O2g0490S2OQ2Ef1O2S2PpB1000i2<1jpB112<S2Qg04:NS2RQ2EO1O2S2SO2S2TQ2GQ2HQ2EO1pB1000S2Uf0Q2LQ2TQ10Q2MQ2SQ2Uf0Q2MQ2SQ10Q2QQ2RQ2EO1Q2Uf0Q2QQ2RQ2EO1Q2Gg04;nQ2EO1Q10Q11Q1Lg04=OS2VQ2EO1O2Q11Q2VQ2EO1Q12Q15O1S2WO2O2g04>jQ2Eg04@Dg04@`S2XQ2XQ2XQ1bQ1bO2S2YQ1bO2S2ZQ1bO2S2[g04A@S2\p,2lvO1g0304S2]Q2ZQ1bQ2]Q2YQ1bQ2]Q1bQ1bg04Bep,2lvO1g04DGp,2lvO1O4g04Eip,2lvO1O4g04GKp,2lvO1O4S2^g04Hnp,2lvO1O4Q27Q2[Q2^Q2\p,2lvO1O3eQ27Q2[Q2]Q2ZQ1bQ2]Q2YQ1bQ2]Q1bQ1bg027LQ2EO1g025fQ2EO1O4g028nQ2EO1O4g024>Q2EO1O4Q2\g01N5Q2EO1O1O3eQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1cQ1dO1Q1eQ1dO1g02aAS2_Q1bO1Q1hQ1bO1Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ1qQ1bQ1LO2S2`Q1uQ2`O4Q1xO7S2aQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`g02k3S2bQ1qQ1bQ2=O2S2cO4Q1xO7O7Q24Q28pB2121pB2122pB2123Q10Q11Q1LQ1LO2S2dQ1KQ1LQ2=O2O2S2ef0pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q2eeQ10Q11Q1Lg01UeS2fQ2EO1O2Q1KQ2fQ2EO1Q2=O2O2eg00?3S2gQ1bQ1@Q1bQ2Ni2=1zpB012=Q1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1ap-0Q1bQ1cQ1dO1Q1eQ1dO1Q1gQ1hQ1bO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ1qQ1bQ1=O2Q1uQ1wO4Q1xO7S2hg02emS2iQ1jQ1bO1Q1kQ1lQ1lQ1mf3O6S2jO7Q1}Q1lO1Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q1uQ1wO4Q1xO7S2kO8Q24Q28pB2121pB2122pB2123pB0124i2>4__p1pB012>p-0Q1bQ10Q11Q1=f0O2S2lf1O2Q11Q1Lf1O2S2mpB1000pB1124pB112>f0Q1CQ1@fKO3pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q1Seg03:9S2nQ12Q14O1p,3wb9O2S2op,3EwsO6Q11g01RdQ2EO1g00AJS2pQ2EO1O2eQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1cQ1dO1Q1eQ1dO1Q2_Q1bO1Q1hQ1bO1Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q1ug03PbS2qQ1bQ1qQ1bQ2KO2S2rQ1qQ1bQ12Q14O1O2S2sO3S2tO4Q1xO7Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2tQ1uQ1qQ1bQ12Q13Q1EQ19O1O1O1S2uO2S2vO4Q1xO7O7Q24Q28pB2121pB2122pB2123Q10Q11Q1Lg00YFS2wQ2KQ12Q14O1O2S2xO2Q11Q2xQ2uO2O2f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q10Q11Q1LQ2wg00YcS2yQ12Q14O1O2S2zO2Q11Q2zg04JOS2{O2O2eS2|Q10Q11Q1Lg01mnS2}Q2EO1O2Q11Q2}Q2EO1Q2{O2O2eQ2|Q10Q11Q1Lg022[S2~Q2EO1O2Q11Q2~Q2EO1Q2{O2O2eQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1cQ1dO1Q1eQ1dO1Q2_Q1bO1Q1hQ1bO1g043cQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`g03P;S30Q2`O4Q1xO7S31Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q30Q2sO4Q1xO7S32O7Q24Q28pB2121pB2122pB2123g01Z:S33Q27Q1bQ1LQ1LO3S34Q27Q1bQ1LQ12Q14O1O3S35O2S36f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q36eQ33Q27Q1bg0214S37Q2EO1Q1LO3S38Q27Q1bQ37Q2EO1Q12Q14O1O3S39O2eg03m0p,2g0Q12Q13Q13Q1EQ13Q13Q1rO1S3:O1O1O1S3;O1O1S3<Q1LO3Q10Q11Q1Lg03ccS3=p,2g0Q3<Q1LO3S3>O2Q1KQ3>Q1>Q1?Q12Q18O1S3?O2S3@O2O2S3AQ1JQ1NQ1RQ1TQ1IQ1?Q3?O2Q1MQ11Q1LQ3?O2Q1KQ1LQ3@O2pB1000pB1000Q1OQ1PQ1QQ1?Q3?f1O3pB0000pB0120Q1OQ1PQ11Q1LQ3@O2pB1000pB1120Q1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1bQ1cQ1dO1Q1eQ1dO1Q1gQ1hQ1bO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ2kQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ1wQ2bg02kZQ1bQ1qQ1bQ1?O2S3Bg02l=Q18O1O3O4Q1xO7O7S3CQ1}Q1lO1Q3CO8Q24Q28pB2121pB2122pB2123pB0124Q1bQ10Q2NQ1Kf0Q3@O2O2Q10Q2mQ1Kf1Q3@O2O2pB1000pB1124f0Q3>f9O2pB2125pB2126pB2127pB2128pB2129pB212:pB212;i2?7__sat16pB212?i2@7__sat17pB212@i2A1HpB212AQ3AeQ10Q11Q1Lg01oRS3DQ2EO1O2Q1KQ3DQ2EO1Q3@O2O2eQ2gQ1bQ1LQ1bQ10Q11Q1Lg02TES3EQ2EO1O2S3FQ11Q3EQ2EO1Q1Df0Q1?O2O2O2pB012=Q1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1cQ1dO1Q1eQ1dO1Q2_Q1bO1Q1hQ1bO1Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ2aQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q1uQ20Q1bQ2`Q3BO3O4Q1xO7O7Q24Q28pB2121pB2122pB2123Q10Q2dQ11Q1LQ1DQ1LQ1?O2S3GO2O2S3Hf0pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q3HeQ10Q3FQ11Q3EQ2EO1Q3GO2O2eQ2FQ2EO1f1O6Q2gQ1bQ1@Q1bQ11Q1LQ2JQ1?f0O2O2pB012=Q1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1ap-0p-0p-0Q1bQ1bQ1bg02Y]Q1dg03lDg02\>S3IQ1bg02]FS3JO2S3Kg02Zig02[UQ1bQ3KQ3IQ1bg02\gS3LQ3LQ3LQ3LQ3JO1O1O1O1O2O3g02_7O2O2Q1cQ1dO1O3Q1eQ1dO1g02`cS3MQ1bQ1fQ1bf2O2f1Q1fQ1bf3O2O4Q1hQ1bO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ2hQ2iQ1jQ1bO1Q1kQ1lQ1lQ1mf5O6O7Q1}Q1lO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ1tQ1uQ1vQ1bQ1EQ14O1O2O4Q1xO7Q2iQ1jQ1bO1Q1kQ1lQ1lQ1mf6O6O7Q1}Q1lO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ1{Q1uQ1vQ1bQ13Q14O1O2O4Q1xO7Q2iQ1jQ1bO1Q1kQ1lQ1lQ1mf7O6O7Q1}Q1lO1Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q1ug02jPS3NQ1bQ3BQ1wO3O4Q1xO7O8O8O8Q24Q28pB2121pB2122pB2123pB0124i2B4__x2pB012Bi2C4__x3pB012CpB012>i2D4__p2pB012Di2E4__p3pB012Ep-0p-0p-0Q1bQ1bQ1bQ10Q2lf3O2Q10Q11Q1sf3O2f5O2Q10Q11Q1zf3O2f7O2Q11Q1LQ2JQ1?f3O2O2pB1000pB1000pB1000pB1124pB112BpB112CpB112>pB112DpB112Ef0Q11p,3wb9Q2@O2Q11p,4memlQ1zO2Q1Cp,4memlp,3wb9Q1@fKp,2H2p,2H1O9pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q11Q1LQ2JQ1?Q1@O2O2eQ2op,3EwsO6Q11g01WBQ2EO1g015KQ2EO1O2eQ27Q1bQ2VQ2EO1Q2KO3S3OQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1cQ1dO1Q1eQ1dO1Q2_Q1bO1Q1hQ1bO1Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2tQ30Q3BO4Q1xO7Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2tQ2bQ2rO4Q1xO7O7Q24Q28pB2121pB2122pB2123Q10Q27Q1bQ2xQ1?O3Q1KQ2xQ2KO2O2f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB0000Q3OQ10Q27Q1bQ2zQ1?O3Q1KQ2zQ2yO2O2pB1000eQ3OQ10Q27Q1bQ2~Q2EO1Q1?O3Q1KQ2}Q2EO1Q2yO2O2pB1000eg00hVS3PQ27Q1bQ2VQ2EO1Q2WO3S3QO1S3RQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1cQ1dO1Q1eQ1dO1Q2_Q1bO1Q1hQ1bO1Q31Q24Q28pB2121pB2122pB2123Q34f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;S3SpB0000Q3RQ34pB1000eQ3RQ38pB1000eQ2gQ1bQ1@Q1bQ3QQ10Q11Q1?Q2zO2S3TQ10Q35Q11Q12Q14O1Q1LO2S3UpB1000S3VQ11Q2yQ2zO2S3WQ10Q11Q2zQ1DQ1LQ12Q14O1O2S3XO2S3YQ10Q3UQ10Q11Q1?g04KmS3ZQ2wQ1LQ3=p,2g0Q12Q13Q13Q13Q13Q1EQ1rO1S3[O1O1O1O1O1Q1LO3O2O1S3\O2S3]Q11Q3\Q1DQ2wf2g04MBS3^O2Q12Q14O1O2O2O2O2O2pB1000O2O2pB1000pB012=Q3QQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1ap-0p-0Q1cQ1dO1Q1eQ1dO1Q2_Q1bO1Q1hQ1bO1Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ3BQ1uQ2tO4Q1xO7Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ32Q1}Q1lO1Q2iQ1jQ1bO1Q1kQ1lQ1lQ1mf2O6O8Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2rQ1uQ2tO4Q1xO7Q1}Q1lO1Q2jO8O7O7Q24Q28pB2121pB2122pB2123pB012>pB012Dp-0p-0Q10Q11Q1?Q2xO2Q10Q35f1pB1000Q11Q2KQ2xO2f2pB1000O2O2pB112>pB112Df0Q10Q11Q2xQ3XO2Q10Q3UQ10Q3]Q11Q3\Q1DQ2wQ1@Q3^O2Q12Q14O1O2O2O2O2S3_O2Q3UO2pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB0000Q3QQ10Q3TQ10Q3VQ3WQ10Q3YQ3_O2pB1000O2O2pB1000eQ2op,3EwsO6Q3QQ10Q11Q1?Q2}Q2EO1O2Q10Q39Q11Q12Q14O1g00UgS3`Q2EO1O2S3apB1000Q11Q2yQ2}Q2EO1O2Q10Q11Q2}Q2EO1Q1Dg00WGS3bQ2EO1Q12Q14O1O2O2Q10Q3aQ10Q11Q1?Q3ZQ2wQ3`Q2EO1g01TBQ2EO1O2O1S3cO2Q11Q3cQ1DQ2wQ2pQ2EO1Q3^O2Q12Q14O1O2O2O2O2O2pB1000O2O2pB1000eQ27Q1bQ2VQ2EO1Q1LO3S3dQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1cQ1dO1Q1eQ1dO1Q2_Q1bO1Q1hQ1bO1Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ31Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ2aQ2aO7Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ31Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q1uQ3BO4Q1xO7O7O7O7Q24Q28pB2121pB2122pB2123Q10Q34Q10Q10Q2dQ2dO2Q10Q34Q1OO2O2O2S3ef0pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB0000Q3dQ3epB1000eQ3dQ10Q27Q1bQ3bQ2EO1Q1LO3S3fQ10Q10Q11Q1Lg01lKS3gQ2EO1O2Q11Q3gQ2EO1Q3`Q2EO1O2O2Q10Q27Q1bQ2IQ2EO1Q1LO3Q11Q3EQ2EO1Q1?O2O2O2O2pB1000eQ1Kp,4wrapQ1LO2S3hQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1ap-0p-0Q1bQ1cQ1dO1Q1eQ1dO1Q3MQ1bQ2_Q1bO1f1Q3MQ1bQ2_Q1bO1f1Q1gO4O4Q1hQ1bO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ1vQ1bQ1FO2S3iQ2bQ2`O4Q1xO7Q1}Q1lO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q1uQ3iO4Q1xO7Q2jO7Q1}Q1lO1Q2iQ1jQ1bO1Q1kQ1lQ1lQ1mf4O6O8O8Q24Q28pB2121pB2122pB2123pB0124pB012>pB012Dp-0p-0Q1bQ1Kf0Q1LO2S3jQ10Q2mf2O2f4pB1000pB1000pB1124pB112>pB112Df0Q27Q1bQ25Q1bg03@kS3kp,4wrapQ1?O2g03BCg03Cbn0100000020000g03L`S3lO3S3mQ11p,4wrapQ1?O2p,4wrapf7p,2H5O5pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB0000Q3hQ3mpB1000eQ1Kg00=9Q2EO1Q1LO2Q27Q1bg01ZTQ2EO1Q3lO3S3npB1000eQ3mQ3SpB0000Q3mQ34pB1000eQ3nQ3fpB1000eQ2gQ1bQ1LQ1bQ27Q1bQ2IQ2EO1Q2JQ2Kf0O2O3pB012=Q1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1cQ1dO1Q1eQ1dO1Q2_Q1bO1Q1hQ1bO1Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q30Q3NQ1bQ2rQ2`O3O4Q1xO7Q24Q28pB2121pB2122pB2123Q27Q1bQ1LQ2JQ2KQ1LO2S3oO3S3pf0pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q3peQ27Q1bQ2IQ2EO1Q3oO3eQ2FQ2EO1f1O6Q2gQ1bQ1LQ1bQ10Q2NQ11f0Q2wg01<LQ2EO1Q1?O2S3qO2O2pB012=Q2gQ1bQ1YQ1bQ10Q2dQ11Q1LQ2wf0Q1?O2O2O2pB012=Q1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1ap-0Q1bQ1cQ1dO1Q1eQ1dO1Q1gQ1hQ1bO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ1qQ1bQ2BO2Q1uQ1wO4Q1xO7Q2jO7Q1}Q1lO1Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ2aQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q1uQ2qQ1bQ1wQ3BO3O4Q1xO7O7O8Q24Q28pB2121pB2122pB2123pB0124pB012>p-0Q1bQ10Q11Q2Bf0O2f1O2Q10Q2dQ11Q1LQ2wf1Q1?O2O2O2pB1000pB1124pB112>f0Q2CQ1YfIO3pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q10Q2dQ11Q1LQ2wQ1YQ1?O2O2O2eQ2nQ12Q14O1Q1WO2p,4ElbsO6Q10Q2dQ11Q1LQ3qO2O2eQ2FQ2EO1f1O6Q2gQ1bQ1LQ1bQ1bQ10Q2NQ1Kf0f1O2O2Q2PpB1000pB112<pB012=Q1bQ10Q2NQ3jO2S3rQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1ap-0Q1bQ1cQ1dO1Q1eQ1dO1Q3MQ1bQ3MQ1bQ3MQ1bQ3MQ1bQ1gf1Q2_Q1bO1O4f1Q2_Q1bO1O4f1Q2_Q1bO1O4f1Q2_Q1bO1O4Q1hQ1bO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q1uQ1vQ1bQ17O2S3sO4Q1xO7Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ3sQ2bQ2`O4Q1xO7O7Q1}Q1lO1Q2jO8Q24Q28pB2121pB2122pB2123pB0124pB012>p-0Q1bQ3rf2pB1000pB1124pB112>f0Q2OQ2Ef8O2f8f7O3pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB0000pB012<Q1bQ3rQ2PpB1000pB112<S3teQ3teQ2FQ2EO1f1O6f2Q2RQ2EO1eQ2RQ2EO1eQ3SQ34eS3uQ27Q1bg02QDQ2EO1Q1LO3eQ3uQ27Q1bg02RcQ2EO1Q1LO3eQ2gQ1bQ1LQ1bQ3PQ3dO1S3vQ10Q11Q1LQ2wQ3`Q2EO1Q3gQ2EO1O2S3wO2S3xQ11Q3wQ1DQ2JQ2uf1O2Q37Q2EO1O2O2O2pB1000pB012=Q3vQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1cQ1dO1Q1eQ1dO1Q2_Q1bO1Q1hQ1bO1Q1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q1uQ2qQ1bQ2`Q2`O3S3yO4Q1xO7Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ3yQ1uQ20Q1bQ3NQ1bQ2vQ2`O3Q2`O3O4Q1xO7O7Q24Q28pB2121pB2122pB2123Q10Q11Q1LQ2wQ1LQ1LO2S3zO2Q11Q3zQ1DQ2JQ2uQ1LO2S3{Q1LO2O2O2S3|f0pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB0000Q3vQ3|pB1000eQ3vQ10Q3xQ11Q3wQ1DQ3{Q37Q2EO1O2O2O2pB1000eQ2FQ2EO1f1O6g04NdS3}Q1bQ3}Q10Q11Q1Lg01XdS3~Q1bg04PBS40Q2Ef0O2f1O3S41O2Q1KQ41Q2=O2O2f1Q2gQ1bQ25Q1bg04Q^Q3kg03fPS42f0O2g04R<Q1bg03<gQ1bg03Y\S43p,2g0Q12Q13Q13Q1EQ13Q1EQ1UO1O1O1S44O1O1O1S45Q2WQ12Q1EQ13Q1EQ1EQ1EQ1EQ16O1O1O1O1O1O1O1S46O4S47Q1Lg03[;S48Q1LO5S49Q42O3O2S4:g03gnQ12Q14O1O1S4;Q3~Q1bQ49f0O3n0100000020000Q1bQ10Q2NQ1Kf0Q2=O2O2S4<pB012=Q4:Q25Q25Q10Q11Q1LQ25Q1bf0Q4;Q3~Q1bQ49f2O3n0100000020000S4=O2Q1KQ4=Q2=O2O2f0g04SRQ12Q14O1O1Q10Q11Q1LQ4;O2Q1KQ4;Q1>Q1?Q23O2O2O2Q1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1bQ1cQ1dO1Q1eQ1dO1Q1gQ1hQ1bO1Q1iQ1jQ1bO1Q1kQ1lQ1lQ1mQ1nQ1jQ1bO1Q1kQ1lQ1lQ1mQ2kQ1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ1wQ2bQ2cO4Q1xO7O7S4>Q1}Q1lO1Q4>O8Q24Q28pB2121pB2122pB2123pB0124Q1bQ4<Q10Q2mQ1Kf1Q2=O2O2pB1000pB1124f0Q4;f7O2pB2125pB2126pB2127pB2128pB2129pB212:pB212;i2F1WpB212Fg04TmS4?Q47Q1LQ48f1Q1bg04VfS4@p,2g0Q45Q2WQ46f0O5pB012<O5i2G1bn0112G01020101pB212GQ3~Q1bg03>>Q1bQ49Q42Q4;O4f0O3g04X^Q1bQ49Q42f0Q4;O5O6Q10Q11Q1LQ3~Q1bQ40Q2Eg04Z8S4AO2f0O3S4BO2Q1KQ4BQ2=O2O2eQ4?Q43p,2g0Q12Q13Q13Q13Q1EQ13Q13Q1EQ1EQ1yO1O1S4CO1O1O1O1S4DO1O1O1S4EQ2WQ12Q1EQ13Q2?O1O1O1S4FO4Q1Lg03\Wf0Q1bQ4@p,2g0Q4EQ2WQ4Ff0O5pB012<O5Q10Q11Q1LQ3~Q1bQ40Q2Eg04[VS4GO2f0O3S4HO2Q1KQ4HQ2=O2O2eQ4?Q43p,2g0Q12Q13Q13Q1EQ1EQ1EQ1EQ13Q1EQ3:O1O1O1O1O1O1S4IO1O1O1S4JQ2WQ12Q4CO1S4KO4Q1Lg03^3f0Q1bQ4@p,2g0Q4JQ2WQ4Kf0O5pB012<O5Q10Q11Q1LQ3~Q1bQ40Q2Eg04]4S4LO2f0O3S4MO2Q1KQ4MQ2=O2O2ei2H1tn0112H0003010101i2I1ipB012IpB012HQ3}Q1bQ10Q11Q1LQ3~Q1bQ40Q2Ef1O2f0O3S4NO2Q1KQ4NQ2=O2O2pB112IpB112HS4OeQ4OeQ3}Q1bQ3}Q10Q11Q1LQ3~Q1bg04^RS4PQ2Ef0O2f1O3S4QO2Q1KQ4QQ2=O2O2f1Q4@p,2g0Q12Q13Q1EQ44O1O1O1Q2WQ46f0O5Q10Q11Q1LQ3~Q1bQ4PQ2EQ4AO2f0O3S4RO2Q1KQ4RQ2=O2O2eQ4@p,2g0Q12Q13Q1EQ4DO1O1O1Q2WQ4Ff0O5Q10Q11Q1LQ3~Q1bQ4PQ2EQ4GO2f0O3S4SO2Q1KQ4SQ2=O2O2eQ4@p,2g0Q12Q13Q1EQ4IO1O1O1Q2WQ4Kf0O5Q10Q11Q1LQ3~Q1bQ4PQ2EQ4LO2f0O3S4TO2Q1KQ4TQ2=O2O2en0112H0003010101pB012IpB012HQ3}Q1bQ10Q11Q1LQ3~Q1bQ4PQ2Ef1O2f0O3S4UO2Q1KQ4UQ2=O2O2pB112IpB112HS4VeQ4VeQ1bQ2gQ1bg03e:p,2g0Q1DQ12Q13Q13Q1EQ1EQ1EQ1EQ3;O1O1O1O1O1O1O1S4WQ2JQ12Q14O1f0O2O2S4XQ1LO3S4YQ1bQ10Q2NQ1Kf0Q2<O2O2pB012=g03ncp,2g0Q4XQ1LO3Q3~Q1bg03R^Q1bQ46Q1bQ4YpB012IS4ZO3f0O3g040UQ1bQ46Q4Zf0O4O6Q10Q11Q1LQ3~Q1bg03`op,2g0Q4WQ12Q14O1Q46O4f0O3S4[O2Q1KQ4[Q2<O2O2S4\epB012IQ1bQ4\pB112IeQ1bQ10Q11Q1LQ3~Q1bg02NGQ2EO1f0O3S4]O2Q1KQ4]Q2<O2O2pB112IeQ1bQ10Q2NQ1Kf0Q23O2O2S4^Q4@p,2g0Q12Q13Q13Q13Q13Q13Q1EQ13Q1EQ3[O1O1O1O1O1O1O1O1O1S4_Q1?Q23f1O5i2J2HipB012JpB012IQ1bQ4^Q10Q11Q1LQ3~Q1bQ43p,2g0Q4_Q1?Q23O4f1O3S4`O2Q1KQ4`Q2=O2O2pB1000pB112IeQ1bQ4^Q10Q11Q1LQ3~Q1bg02HKQ2EO1f1O3S4aO2Q1KQ4aQ2=O2O2pB1000pB112IeQ3vg04_nQ2EQ2wQ1LQ12Q14O1O2S4bQ4bg038AQ1bQ10Q2NQ1Kf0g00BhQ2EO1O2O2Q27Q1bQ3~Q1bg01EFQ2EO1f1O3Q1LO3pB1000i2K1hpB112KeO4i2L2_HpB012LQ3vg04aZS4cQ2EQ4bQ4bO3pB1000eQ3vQ4cQ2EQ2wQ3`Q2EO1Q12Q14O1O2S4dQ4dO3pB1000eQ34Q3SpB0000Q34Q34pB1000eQ27Q1bg01_7Q2EO1Q1LO3Q27Q1bg01]TQ2EO1Q1LO3pB1000eQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1aQ1cQ1dO1Q1eQ1dO1Q2_Q1bO1Q1hQ1bO1Q1oQ1jQ1bO1Q1kQ1lQ1lQ1mQ1pQ1bQ2`Q1uQ21O4Q1xO7Q24Q28pB2121pB2122pB2123Q11Q1LQ1GO2S4ef0pB2125pB2126pB2127pB2128pB2129pB212:pB212;Q4eeQ11g01`VQ2EO1Q1GO2eONi2M2HmpB212Mi2N2QnpB012Ni2O2Q4pB012Oi2P2Q3pB012Pf1f0O2n2001000000121000000pB012Ai2Q2Q2pB012Qf1f0O2n2001000000121000000pB012Ai2R2Q1pB012Rf1f0O2n2001000000121000000pB012Af1f0O2n2001000000121000000i2S1apB212Si2T2R3pB212Ti2U2R2pB212Ui2V2R1pB212Vo").
Qed.

  Lemma dFg_DD : DD dFg.
  Proof. split; [exact dFg_dwf | exact dFg_DX]. Qed.
End InitState.





Definition ohd (chs : DCH) : option (blk * (Z -> Z)) := match chs with [] => None | c :: _ => c end.
Definition otl (chs : DCH) : DCH := match chs with [] => [] | _ :: t => t end.

Lemma dhooks_zalloc : forall a b chs, zalloc dhooks a b chs = MRet (ohd chs, otl chs).
Proof. intros a b [|c t]; reflexivity. Qed.

Definition dend_rc (s : deflate_state) : Z := if ds_status s =? BUSY_STATE then Z_DATA_ERROR else Z_OK.
Lemma dhooks_end : forall s chs, deflateEnd_core dhooks s chs = MRet (dend_rc s, chs).
Proof.
  intros s chs. unfold deflateEnd_core, try_free.
  destruct (ds_pending_buf_blk s), (ds_head_blk s), (ds_prev_blk s), (ds_window_blk s); reflexivity.
Qed.

Lemma dpure_sbind' : forall A B (m : SM DCH A) (f : A -> SM DCH B) chs a chs',
  m chs = MRet (a, chs') -> dpure (sbind m f) chs = dpure (f a) chs'.
Proof. intros A B m f chs a chs' H. unfold dpure, sbind. rewrite H. reflexivity. Qed.


Ltac dpeel' name :=
  lazymatch goal with
  | |- dpure (let x := ?v in @?b x) ?c = ?r => set (name := v); change (dpure (b name) c = r); cbv beta
  end.


Definition S5og (b0 : blk) (g0 : Z -> Z) (cs : cstrm) (wrap wb9 meml : Z) (rw rp rh rb : option (blk * (Z -> Z))) : deflate_state :=
  s_pb (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 cs wrap wb9 meml) rw) rp) rh) meml) rb.

Lemma S5og_proj : forall b0 g0 cs wrap wb9 meml rw rp rh rb,
  let s := S5og b0 g0 cs wrap wb9 meml rw rp rh rb in
  ds_window_blk s = option_map fst rw /\ ds_prev_blk s = option_map fst rp /\ ds_head_blk s = option_map fst rh
  /\ ds_pending_buf_blk s = option_map fst rb.
Proof.
  intros. subst s. unfold S5og.
  split; [apply s5_window_blk|]. split; [apply s5_prev_blk|]. split; [apply s5_head_blk | apply s5_pending_buf_blk].
Qed.

Lemma some_pair_fst : forall {A B} (a : A * B) (x : A) (y : B), Some a = Some (x, y) -> fst a = x.
Proof. intros A B a x y H. injection H as H'. subst a. reflexivity. Qed.
Lemma some_pair_inj1 : forall {A B} (x1 x2 : A) (y1 y2 : B), Some (x1, y1) = Some (x2, y2) -> x1 = x2.
Proof. intros A B x1 x2 y1 y2 H. injection H as H1 H2. exact H1. Qed.

Section Run.
  Variable zc : ZCall.
Variable level : Z.
Variable method : Z.
Variable wb : Z.
Variable meml : Z.
Variable strategy : Z.
  Hypothesis HML5 : 5 <= meml.

  
  
  Definition dinit_body (s5 : deflate_state) : option deflate_state * ZRet :=
    if all_some s5
    then (Some (fst (deflateReset (s_fin s5 (di_level level) strategy method))),
          zret_of_cs (ds_strm (fst (deflateReset (s_fin s5 (di_level level) strategy method))))
                     (snd (deflateReset (s_fin s5 (di_level level) strategy method))))
    else (None, zret_of_cs (ds_strm (s_fail s5)) Z_MEM_ERROR).

  Lemma dinit_run_bad : forall chs, di_bad level method wb meml strategy = true ->
    dpure (deflateInit2_m dhooks zc level method wb meml strategy) chs = Some (None, zret_of_cs (cs_init zc) Z_STREAM_ERROR).
  Proof.
    intros chs Hbad. unfold di_bad in Hbad.
    cbv delta [deflateInit2_m]. cbv beta.
    dpeel' csX. dpeel' lvX. rewrite di_triple. cbv beta iota.
    lazymatch goal with |- dpure (if _ then _ else if ?c then _ else _) _ = _ => replace c with (di_chk level method wb meml strategy) by reflexivity end.
    apply Bool.orb_true_iff in Hbad. destruct ((wb <? 0) && (wb <? -15)) eqn:Hb0.
    - cbv beta iota delta [dpure sret fst]. subst csX. reflexivity.
    - destruct Hbad as [Hbad|Hbad]; [discriminate Hbad|]. rewrite Hbad. cbv beta iota delta [dpure sret fst]. subst csX. reflexivity.
  Qed.

  Lemma dinit_run : forall chs, di_bad level method wb meml strategy = false ->
    dpure (deflateInit2_m dhooks zc level method wb meml strategy) chs =
    Some (match ohd chs with
          | None => (None, zret_of_cs (cs_init zc) Z_MEM_ERROR)
          | Some (b0, g0) =>
            dinit_body (S5og b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml
                          (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs))))))
          end).
  Proof.
    intros chs Hbad. unfold di_bad in Hbad. apply Bool.orb_false_iff in Hbad as [Hb0 Hchk].
    cbv delta [deflateInit2_m]. cbv beta.
    dpeel' csX. dpeel' lvX. rewrite di_triple. cbv beta iota. rewrite Hb0.
    lazymatch goal with |- dpure (if ?c then _ else _) _ = _ => replace c with (di_chk level method wb meml strategy) by reflexivity end.
    rewrite Hchk. dpeel' wb9X.
    
    erewrite dpure_sbind' by apply dhooks_zalloc.
    destruct (ohd chs) as [[b0 g0]|].
    2: { cbv beta iota delta [dpure sret fst]. subst csX. reflexivity. }
    cbv beta iota.
    
    dpeel' s0'. dpeel' s1'. dpeel' s2'. dpeel' s3'. dpeel' s4'. dpeel' s5'. dpeel' s6'. dpeel' s7'. dpeel' s8'. dpeel' s9'. dpeel' s10'.
    replace s10' with (s_setup g0 b0 csX (di_wrap wb) wb9X meml) by reflexivity. clear s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0'.
    
    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s11'.
    replace s11' with (s_win (s_setup g0 b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) by reflexivity. clear s11'.
    
    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s12'.
    replace s12' with (s_prv (s_win (s_setup g0 b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) (ohd (otl (otl chs)))) by reflexivity. clear s12'.
    
    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s13'. dpeel' s14'. dpeel' s15'.
    replace s15' with (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) (ohd (otl (otl chs)))) (ohd (otl (otl (otl chs))))) meml) by reflexivity.
    clear s15' s14' s13'.
    
    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s16'. dpeel' s17'.
    replace s17' with (S5og b0 g0 csX (di_wrap wb) wb9X meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) by reflexivity.
    clear s17' s16'.
    subst csX lvX wb9X. change (cset_msg (cstrm_of_call zc) MSG_NULL) with (cs_init zc).
    change (if level =? Z_DEFAULT_COMPRESSION then 6 else level) with (di_level level).
    change (if di_wb wb =? 8 then 9 else di_wb wb) with (di_wb9 wb).
    
    remember (S5og b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as S5 eqn:ES5.
    pose proof (S5og_proj b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as PJ.
    cbv zeta in PJ. rewrite <- ES5 in PJ. destruct PJ as (Ew & Ep & Eh & Eb).
    unfold dinit_body, all_some. rewrite Ew, Ep, Eh, Eb.
    destruct (ohd (otl chs)) as [[bw gw]|]; [destruct (ohd (otl (otl chs))) as [[bp gp]|]; [destruct (ohd (otl (otl (otl chs)))) as [[bh gh]|];
      [destruct (ohd (otl (otl (otl (otl chs))))) as [[bb gb]|]|]|]|]; cbv beta iota delta [option_map].
    1: { change (set_method (set_strategy (set_level (set_sym_end S5 ((ds_lit_bufsize S5 - 1) * 3)) (di_level level)) strategy) (wrap8 method))
           with (s_fin S5 (di_level level) strategy method).
         destruct (deflateReset (s_fin S5 (di_level level) strategy method)) as [s' rc'].
         cbv beta iota delta [dpure sret fst snd]. reflexivity. }
    all: change (set_strm (set_status S5 FINISH_STATE) (cset_msg (ds_strm (set_status S5 FINISH_STATE)) (MSG_ERR Z_MEM_ERROR))) with (s_fail S5);
         erewrite dpure_sbind' by apply dhooks_end; cbv beta iota delta [dpure sret fst]; reflexivity.
  Qed.

  
  Lemma dinit_some : forall chs s zr,
    dpure (deflateInit2_m dhooks zc level method wb meml strategy) chs = Some (Some s, zr) ->
    di_bad level method wb meml strategy = false
    /\ exists b0 g0 bw gw bp gp bh gh bb gb,
         s = fst (deflateReset (s_fin (S5g b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml) (di_level level) strategy method)).
  Proof.
    intros chs s zr H.
    destruct (di_bad level method wb meml strategy) eqn:Hbad.
    { rewrite (dinit_run_bad chs Hbad) in H. exfalso. apply some_pair_fst in H. cbn [fst] in H. discriminate H. }
    split; [reflexivity|].
    rewrite (dinit_run chs Hbad) in H.
    destruct (ohd chs) as [[b0 g0]|]; [| exfalso; apply some_pair_fst in H; cbn [fst] in H; discriminate H].
    cbv beta iota in H.
    remember (S5og b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as S5 eqn:ES5.
    pose proof (S5og_proj b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as PJ.
    cbv zeta in PJ. rewrite <- ES5 in PJ. destruct PJ as (Ew & Ep & Eh & Eb).
    unfold dinit_body, all_some in H. rewrite Ew, Ep, Eh, Eb in H.
    destruct (ohd (otl chs)) as [[bw gw]|]; [destruct (ohd (otl (otl chs))) as [[bp gp]|]; [destruct (ohd (otl (otl (otl chs)))) as [[bh gh]|];
      [destruct (ohd (otl (otl (otl (otl chs))))) as [[bb gb]|]|]|]|]; cbv beta iota delta [option_map] in H.
    1: { apply some_pair_inj1 in H. injection H as H1.
         exists b0, g0, bw, gw, bp, gp, bh, gh, bb, gb.
         change (S5g b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml)
           with (S5og b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (Some (bw, gw)) (Some (bp, gp)) (Some (bh, gh)) (Some (bb, gb))).
         rewrite <- ES5. symmetry. exact H1. }
    all: exfalso; apply some_pair_inj1 in H; discriminate H.
  Qed.

  
  Theorem dinit_DD : forall chs s zr,
    dpure (deflateInit2_m dhooks zc level method wb meml strategy) chs = Some (Some s, zr) -> DD s.
  Proof.
    intros chs s zr H. destruct (dinit_some chs s zr H) as [Hbad (b0 & g0 & bw & gw & bp & gp & bh & gh & bb & gb & Es)].
    
    unfold di_bad in Hbad. apply Bool.orb_false_iff in Hbad as [Hb0 Hc].
    unfold di_chk, MAX_MEM_LEVEL, Z_DEFLATED, Z_FIXED in Hc.
    apply Bool.orb_false_iff in Hc as [Hc C10].
    apply Bool.orb_false_iff in Hc as [Hc C9]. apply Z.ltb_ge in C9.
    apply Bool.orb_false_iff in Hc as [Hc C8]. apply Z.ltb_ge in C8.
    apply Bool.orb_false_iff in Hc as [Hc C7]. apply Z.ltb_ge in C7.
    apply Bool.orb_false_iff in Hc as [Hc C6]. apply Z.ltb_ge in C6.
    apply Bool.orb_false_iff in Hc as [Hc C5]. apply Z.ltb_ge in C5.
    apply Bool.orb_false_iff in Hc as [Hc C4]. apply Z.ltb_ge in C4.
    apply Bool.orb_false_iff in Hc as [Hc C3]. apply Bool.negb_false_iff in C3. apply Z.eqb_eq in C3.
    apply Bool.orb_false_iff in Hc as [C1 C2]. apply Z.ltb_ge in C1. apply Z.ltb_ge in C2.
    pose proof (di_wrap_range wb) as Hwr.
    assert (H9 : 9 <= di_wb9 wb <= 15).
    { unfold di_wb9. destruct (Z.eqb_spec (di_wb wb) 8) as [E8|N8]; lia. }
    rewrite (reset_S5g b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (di_level level) strategy method (proj1 Hwr)) in Es.
    cbn [fst] in Es. subst s.
    apply dFg_DD; try assumption; lia.
  Qed.
End Run.
End RefDeflSafeI5b.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeL2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL2.RefDeflSafeL0.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeL5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL5.RefDeflSafeL3.

Module RefDeflSafeL4.



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require SendModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.SendModel.RefDeflSafeL1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFastM.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFastM.RefDeflSafeW.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeF.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeFBT.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeL2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL2.RefDeflSafeLM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeLF.RefDeflSafeI4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeLW.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeLF.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeL5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeL5.RefDeflSafeL3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).






Lemma rle_cmpk_range : forall k w prev scan,
  let r := rle_cmpk k w prev scan in
  scan <= fst r <= scan + Z.of_nat k /\ (snd r = true -> fst r = scan + Z.of_nat k).
Proof.
  induction k as [|k IH]; intros w prev scan r; subst r.
  - cbn [rle_cmpk fst snd]. lia.
  - cbn [rle_cmpk]. destruct (prev =? arr_get w (scan + 1)).
    + specialize (IH w prev (scan + 1)). cbv zeta in IH. destruct (rle_cmpk k w prev (scan + 1)) as [sc ok]. cbn [fst snd] in *.
      rewrite Nat2Z.inj_succ. split; [lia|]. intros Hok. rewrite (proj2 IH Hok). lia.
    + cbn [fst snd]. rewrite Nat2Z.inj_succ. split; [lia|]. intros HH; discriminate HH.
Qed.

Lemma rle_cmp_loop_range : forall f w prev scan strend,
  scan < strend -> (exists q, strend - scan = 8 * q) ->
  scan <= rle_cmp_loop f w prev scan strend <= strend.
Proof.
  induction f as [|f IH]; intros w prev scan strend Hlt [q Hq].
  - cbn [rle_cmp_loop]. lia.
  - cbn [rle_cmp_loop]. pose proof (rle_cmpk_range 8 w prev scan) as R. cbv zeta in R.
    destruct (rle_cmpk 8 w prev scan) as [sc ok]. cbn [fst snd] in R. destruct R as [R1 R2]. change (Z.of_nat 8) with 8 in R1, R2.
    destruct ok; cbn [andb].
    + specialize (R2 eq_refl). destruct (Z.ltb_spec sc strend) as [L|L].
      * pose proof (IH w prev sc strend L ltac:(exists (q - 1); lia)). lia.
      * lia.
    + lia.
Qed.


Lemma rl_run_facts : forall s, 0 <= ds_lookahead s ->
  exists v, rl_run s = set_match_length s v /\ 0 <= v <= ds_lookahead s /\ v <= MAX_MATCH.
Proof.
  intros s Hl. unfold rl_run.
  change (ds_lookahead (set_match_length s 0)) with (ds_lookahead s).
  change (ds_strstart (set_match_length s 0)) with (ds_strstart s).
  change (ds_window (set_match_length s 0)) with (ds_window s).
  destruct ((MIN_MATCH <=? ds_lookahead s) && (0 <? ds_strstart s)) eqn:C.
  - pose proof (rle_cmpk_range 3 (ds_window s) (arr_get (ds_window s) (ds_strstart s - 1)) (ds_strstart s - 1)) as R. cbv zeta in R.
    destruct (rle_cmpk 3 _ _ _) as [sc ok]. cbn [fst snd] in R. destruct R as [R1 R2]. change (Z.of_nat 3) with 3 in R1, R2.
    destruct ok.
    + specialize (R2 eq_refl).
      pose proof (rle_cmp_loop_range 33 (ds_window s) (arr_get (ds_window s) (ds_strstart s - 1)) sc (ds_strstart s + MAX_MATCH)
                    ltac:(unfold MAX_MATCH; lia) ltac:(exists 32; unfold MAX_MATCH; lia)) as L.
      set (sc' := rle_cmp_loop 33 _ _ _ _) in *. clearbody sc'.
      cbv zeta. change (ds_lookahead (set_match_length (set_match_length s 0) ?v)) with (ds_lookahead s).
      change (ds_match_length (set_match_length (set_match_length s 0) ?v)) with v.
      destruct (Z.ltb_spec (ds_lookahead s) (MAX_MATCH - (ds_strstart s + MAX_MATCH - sc'))).
      * exists (ds_lookahead s). split; [destruct s; reflexivity|]. unfold MAX_MATCH in *. lia.
      * exists (MAX_MATCH - (ds_strstart s + MAX_MATCH - sc')). split; [destruct s; reflexivity|]. unfold MAX_MATCH in *. lia.
    + exists 0. split; [reflexivity|]. unfold MAX_MATCH. lia.
  - exists 0. split; [reflexivity|]. unfold MAX_MATCH. lia.
Qed.





Section Rle.
  Variable c0 : cstrm.
Variable s0 : deflate_state.
Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis HFB : FB_CALL.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Definition RTI (s : deflate_state) : Prop :=
    DC c0 s /\ KV s = KV s0 /\ ds_pending s = 0 /\ dmode s = 2 /\ ds_status s <> FINISH_STATE /\ OUTLE s0 s.

  Lemma RTI_facts : forall s, RTI s ->
    dwf s /\ DX s /\ SV c0 s
    /\ 512 <= ds_w_size s <= 32768 /\ 256 <= ds_hash_size s <= 65536 /\ 2048 <= ds_lit_bufsize s <= 32768
    /\ ds_match_available s = 0
    /\ 0 <= nsym s <= ds_lit_bufsize s - 2 /\ ds_sym_next s = 3 * nsym s /\ ds_sym_end s = (ds_lit_bufsize s - 1) * 3
    /\ 0 <= ds_strstart s /\ 0 <= ds_lookahead s /\ ds_strstart s + ds_lookahead s <= 2 * ds_w_size s
    /\ 0 <= ds_strstart s - ds_block_start s <= 258 * nsym s.
  Proof.
    intros s (HDC & HK & Hp & Hm & Hst & Ho). pose proof HDC as [[D X] V]. pose proof (dwf_sizes s D) as (Sw & Sh & Sl & _).
    pose proof (dx_notslow _ X ltac:(rewrite Hm; lia)) as Hma.
    pose proof (dx_nsym _ X). pose proof (dx_sn _ X). pose proof (df_symend _ D). pose proof (df_strstart _ D). pose proof (df_look _ D). pose proof (df_sl _ D).
    pose proof (dx_ext _ X ltac:(rewrite Hm; lia)) as He. rewrite Hma in He.
    repeat (split; [assumption|]). lia.
  Qed.

  
  Lemma rfill_stage : forall s, RTI s ->
    let r := rl_fill s flush in
    RTI (fst r) /\ lz_meas (fst r) = lz_meas s
    /\ (ds_lookahead s <= MAX_MATCH -> fw_wf (ds_w_size s) (ds_hash_size s) s /\ DOK (fill_window s) /\ lz_keeps s (fill_window s))
    /\ ds_w_size (fst r) = ds_w_size s
    /\ (snd r = None -> 1 <= ds_lookahead (fst r))
    /\ (snd r = Some LBreak -> ds_lookahead (fst r) = 0)
    /\ (forall bs, snd r = Some (LRet bs) -> bs = need_more)
    /\ snd r <> Some LCont
    /\ ds_strstart (fst r) + MAX_MATCH < 2 * ds_w_size s.
  Proof.
    intros s HF r. subst r. pose proof HF as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (RTI_facts s HF) as (D & X & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
    assert (Hwr : 0 <= ds_wrap s) by (pose proof (dx_wrapneg _ X); pose proof (df_wrap _ D); destruct (Z_lt_le_dec (ds_wrap s) 0); [exfalso; apply Hst; auto | lia]).
    assert (HW : fw_wf (ds_w_size s) (ds_hash_size s) s).
    { apply (dwf_fw_wf s D Hwr (sv_nin _ _ V) (sv_ain _ _ V) ltac:(rewrite (sv_input _ _ V); pose proof (sv_inlen _ _ V); lia)
             (sv_tin _ _ V) (sv_adler _ _ V) (sv_ib _ _ V)). }
    unfold rl_fill.
    destruct (Z.leb_spec (ds_lookahead s) MAX_MATCH) as [Hl0|Hl0].
    - destruct (DC_fill_window c0 s HC0w HDC ltac:(rewrite Hm; lia) Hst ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia))
        as (HDC' & HK' & Ho' & R' & Eext & HL' & HX' & HW' & SS').
      pose proof (fw_rest_fields _ _ R') as ((Est & _ & _ & _ & Epd & _) & (_ & _ & Elv & Esy & _) & _).
      pose proof (fill_window_keep s) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ksum).
      assert (HF' : RTI (fill_window s)).
      { split; [exact HDC'|]. split; [rewrite HK'; exact HK|]. split; [rewrite Epd; exact Hp|].
        split; [unfold dmode; rewrite Elv, Esy; exact Hm|]. split; [rewrite Est; exact Hst | exact (OUTLE_trans _ _ _ Ho Ho')]. }
      pose proof (wf_ws _ _ _ HW') as Ews'.
      assert (HFW : ds_lookahead s <= MAX_MATCH -> fw_wf (ds_w_size s) (ds_hash_size s) s /\ DOK (fill_window s) /\ lz_keeps s (fill_window s)).
      { intros _. split; [exact HW|]. split; [exact (DC_DOK c0 _ HC0w HDC')|].
        pose proof HDC as [[_ _] V0]. pose proof HDC' as [[D' _] V'].
        exact (lz_keeps_intro c0 s (fill_window s) D D' V0 V' HK' Ho'). }
      assert (SS : ds_strstart (fill_window s) + MAX_MATCH < 2 * ds_w_size s) by (unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; clear - SS'; lia).
      destruct ((ds_lookahead (fill_window s) <=? MAX_MATCH) && (flush =? Z_NO_FLUSH)) eqn:E1.
      + cbn [fst snd]. split; [exact HF'|]. split; [unfold lz_meas; exact Ksum|]. split; [exact HFW|]. split; [exact Ews'|].
        split; [intros HH; discriminate HH|]. split; [intros HH; discriminate HH|].
        split; [intros bs Hbs; injection Hbs as <-; reflexivity|]. split; [intros HH; discriminate HH | exact SS].
      + destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; cbn [fst snd].
        * split; [exact HF'|]. split; [unfold lz_meas; exact Ksum|]. split; [exact HFW|]. split; [exact Ews'|].
          split; [intros HH; discriminate HH|]. split; [intros _; exact E0|].
          split; [intros bs Hbs; discriminate Hbs|]. split; [intros HH; discriminate HH | exact SS].
        * split; [exact HF'|]. split; [unfold lz_meas; exact Ksum|]. split; [exact HFW|]. split; [exact Ews'|].
          split; [intros _; lia|]. split; [intros HH; discriminate HH|].
          split; [intros bs Hbs; discriminate Hbs|]. split; [intros HH; discriminate HH | exact SS].
    - cbn [fst snd]. split; [exact HF|]. split; [reflexivity|]. split; [intros HH; exfalso; lia|]. split; [reflexivity|].
      split; [intros _; unfold MAX_MATCH in Hl0; lia|]. split; [intros HH; discriminate HH|].
      split; [intros bs Hbs; discriminate Hbs|]. split; [intros HH; discriminate HH | clear - Hl0 Hsl; lia].
  Qed.

  
  Lemma rtally_lit : forall s1 v, RTI s1 ->
    let s3 := set_match_length s1 v in
    let r := tr_tally_lit s3 (arr_get (ds_window s3) (ds_strstart s3)) in
    TALLYF s3 (fst r) /\ snd r = (ds_sym_next s1 + 3 =? ds_sym_end s1).
  Proof.
    intros s1 v HF s3 r. subst r.
    pose proof (RTI_facts s1 HF) as (D & X & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
    pose proof (tally_lit_facts s3 (arr_get (ds_window s3) (ds_strstart s3))) as (TK & Esn & Ebf & Edt & Ebt & Elt & Rl & Rp). cbv zeta in *.
    assert (BQ3 : BQ s3) by (apply (BQ_same s1); try reflexivity; exact (DX_BQ s1 X)).
    assert (N3 : nsym s3 = nsym s1) by reflexivity.
    pose proof (df_tl _ D) as TL. unfold tree_lens in TL. destruct TL as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9).
    destruct (BQ_tally_lit s3 BQ3 ltac:(change (ds_lit_bufsize s1 + ds_sym_next s1 + 3 <= arr_len (ds_pending_buf s1)); rewrite (df_bl _ D); lia)
                ltac:(change (0 <= ds_lit_bufsize s1); lia) ltac:(rewrite N3; lia) ltac:(change (L_CODES <= arr_len (ds_dyn_ltree_fc s1)); rewrite L1; unfold L_CODES; lia)
                (arr_get (ds_window s3) (ds_strstart s3))) as (BQ4 & N4 & _).
    cbv zeta in BQ4, N4.
    split; [| rewrite Ebf; reflexivity].
    eapply tally_common.
    - change (forall j, 0 <= j < ds_lit_bufsize s1 * 4 -> 0 <= arr_get (ds_pending_buf s1) j < 256). exact (df_bb _ D).
    - change (forall i, 0 <= arr_get (ds_dyn_ltree_fc s1) i < 65536). exact (dx_tfc _ X DeflateState.TL).
    - change (forall i, 0 <= arr_get (ds_dyn_dtree_fc s1) i < 65536). exact (dx_tfc _ X DeflateState.TD).
    - exact TK.
    - exact Esn.
    - exact Rp.
    - eexists. eexists. exact Elt.
    - left. exact Edt.
    - exact Ebt.
    - unfold tr_tally_lit, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_lit, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_lit, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_lit, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_lit, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_lit, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_lit, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - destruct TK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ehmk & _). exact Ehmk.
    - unfold tr_tally_lit, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_lit, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_lit, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - exact BQ4.
    - exact N4.
  Qed.

  Lemma rtally_dist : forall s1 v, RTI s1 ->
    let s3 := set_match_length s1 v in
    let r := tr_tally_dist s3 1 (v - MIN_MATCH) in
    TALLYF s3 (fst r) /\ snd r = (ds_sym_next s1 + 3 =? ds_sym_end s1).
  Proof.
    intros s1 v HF s3 r. subst r.
    pose proof (RTI_facts s1 HF) as (D & X & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
    set (len := v - MIN_MATCH).
    pose proof (tally_dist_facts s3 1 len) as (TK & Esn & Ebf & Ebt & Rl & Rd & Rp). cbv zeta in *.
    assert (BQ3 : BQ s3) by (apply (BQ_same s1); try reflexivity; exact (DX_BQ s1 X)).
    assert (N3 : nsym s3 = nsym s1) by reflexivity.
    pose proof (df_tl _ D) as TL. unfold tree_lens in TL. destruct TL as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9).
    destruct (BQ_tally_dist s3 BQ3 ltac:(change (ds_lit_bufsize s1 + ds_sym_next s1 + 3 <= arr_len (ds_pending_buf s1)); rewrite (df_bl _ D); lia)
                ltac:(change (0 <= ds_lit_bufsize s1); lia) ltac:(rewrite N3; lia) ltac:(change (L_CODES <= arr_len (ds_dyn_ltree_fc s1)); rewrite L1; unfold L_CODES; lia)
                ltac:(change (D_CODES <= arr_len (ds_dyn_dtree_fc s1)); rewrite L3; unfold D_CODES; lia)
                1 len ltac:(lia)) as (BQ4 & N4 & _).
    cbv zeta in BQ4, N4.
    pose proof (tally_dist_fields s3 1 len) as (_ & _ & _ & Elt & Edt & _). cbv zeta in Elt, Edt.
    split; [| rewrite Ebf; reflexivity].
    eapply tally_common.
    - change (forall j, 0 <= j < ds_lit_bufsize s1 * 4 -> 0 <= arr_get (ds_pending_buf s1) j < 256). exact (df_bb _ D).
    - change (forall i, 0 <= arr_get (ds_dyn_ltree_fc s1) i < 65536). exact (dx_tfc _ X DeflateState.TL).
    - change (forall i, 0 <= arr_get (ds_dyn_dtree_fc s1) i < 65536). exact (dx_tfc _ X DeflateState.TD).
    - exact TK.
    - exact Esn.
    - exact Rp.
    - eexists. eexists. exact Elt.
    - right. eexists. eexists. exact Edt.
    - exact Ebt.
    - unfold tr_tally_dist, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_dist, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_dist, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_dist, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_dist, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_dist, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_dist, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - destruct TK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ehmk & _). exact Ehmk.
    - unfold tr_tally_dist, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_dist, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - unfold tr_tally_dist, set_Freq, sym_buf_set; cbn [fst tree_fc set_tree_fc]; dsred; reflexivity.
    - exact BQ4.
    - exact N4.
  Qed.

  
  Definition RTREL (s1 s7 : deflate_state) (adv : Z) : Prop :=
    TF s7 = TF s1 /\ ds_strstart s7 = ds_strstart s1 + adv /\ ds_lookahead s7 = ds_lookahead s1 - adv
    /\ 0 <= ds_match_length s7 < MIN_MATCH /\ ds_match_start s7 = ds_match_start s1
    /\ ds_head s7 = ds_head s1 /\ ds_prev s7 = ds_prev s1 /\ ds_ins_h s7 = ds_ins_h s1
    /\ arr_len (ds_pending_buf s7) = arr_len (ds_pending_buf s1)
    /\ (forall i, 0 <= i < ds_lit_bufsize s1 * 4 -> 0 <= arr_get (ds_pending_buf s7) i < 256)
    /\ arr_len (ds_dyn_ltree_fc s7) = arr_len (ds_dyn_ltree_fc s1) /\ arr_len (ds_dyn_dtree_fc s7) = arr_len (ds_dyn_dtree_fc s1)
    /\ (forall i, 0 <= arr_get (ds_dyn_ltree_fc s7) i < 65536) /\ (forall i, 0 <= arr_get (ds_dyn_dtree_fc s7) i < 65536)
    /\ BQ s7 /\ nsym s7 = nsym s1 + 1 /\ ds_sym_next s7 = ds_sym_next s1 + 3.

  Lemma rtally_stage : forall s1, RTI s1 -> 1 <= ds_lookahead s1 ->
    let r := rl_tally (rl_run s1) in
    (exists adv, RTREL s1 (fst r) adv /\ 1 <= adv <= ds_lookahead s1 /\ adv <= 258)
    /\ snd r = (ds_sym_next s1 + 3 =? ds_sym_end s1)
    /\ 0 <= ds_match_length (rl_run s1) <= ds_lookahead s1 /\ ds_match_length (rl_run s1) <= MAX_MATCH
    /\ (exists v, rl_run s1 = set_match_length s1 v).
  Proof.
    intros s1 HF Hl1 r. subst r.
    pose proof (RTI_facts s1 HF) as (D & X & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
    destruct (rl_run_facts s1 ltac:(lia)) as (v & Erun & Hv & Hv2). rewrite Erun.
    split; [| split; [| split; [dsred; exact Hv | split; [dsred; exact Hv2 | exists v; reflexivity]]]].
    all: unfold rl_tally; change (ds_match_length (set_match_length s1 v)) with v.
    all: destruct (Z.leb_spec MIN_MATCH v) as [H3|H3].
    - 
      destruct (rtally_dist s1 v HF) as [TY Ebf]. cbv zeta in TY, Ebf.
      destruct (tr_tally_dist (set_match_length s1 v) 1 (v - MIN_MATCH)) as [s4 bf]. cbn [fst snd] in TY, Ebf |- *.
      destruct TY as (T4 & Estr4 & Elook4 & Eml4 & Ems4 & Ehd4 & Epv4 & Eih4 & Lpb4 & Bpb4 & Llt4 & Ldt4 & Blt4 & Bdt4 & BQ4 & N4 & Esn4).
      change (ds_match_length (set_match_length s1 v)) with v in Eml4.
      exists v. split; [| unfold MAX_MATCH, MIN_MATCH in Hv2, H3; lia].
      unfold RTREL. dsred. rewrite Estr4, Elook4, Eml4, Ems4, Ehd4, Epv4, Eih4. dsred.
      split; [etransitivity; [| exact T4]; reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [unfold MIN_MATCH; lia|]. repeat (split; [reflexivity|]).
      split; [exact Lpb4|]. split; [exact Bpb4|]. split; [exact Llt4|]. split; [exact Ldt4|]. split; [exact Blt4|]. split; [exact Bdt4|].
      split; [apply (BQ_same s4); dsred; try reflexivity; exact BQ4|].
      split; [unfold nsym in *; dsred; exact N4 | exact Esn4].
    - 
      destruct (rtally_lit s1 v HF) as [TY Ebf]. cbv zeta in TY, Ebf.
      destruct (tr_tally_lit (set_match_length s1 v) _) as [s4 bf]. cbn [fst snd] in TY, Ebf |- *.
      destruct TY as (T4 & Estr4 & Elook4 & Eml4 & Ems4 & Ehd4 & Epv4 & Eih4 & Lpb4 & Bpb4 & Llt4 & Ldt4 & Blt4 & Bdt4 & BQ4 & N4 & Esn4).
      change (ds_match_length (set_match_length s1 v)) with v in Eml4.
      exists 1. split; [| lia].
      unfold RTREL. dsred. rewrite Estr4, Elook4, Eml4, Ems4, Ehd4, Epv4, Eih4. dsred.
      split; [etransitivity; [| exact T4]; reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. repeat (split; [reflexivity|]).
      split; [exact Lpb4|]. split; [exact Bpb4|]. split; [exact Llt4|]. split; [exact Ldt4|]. split; [exact Blt4|]. split; [exact Bdt4|].
      split; [apply (BQ_same s4); dsred; try reflexivity; exact BQ4|].
      split; [unfold nsym in *; dsred; exact N4 | exact Esn4].
    - destruct (rtally_dist s1 v HF) as [_ Ebf]. cbv zeta in Ebf.
      destruct (tr_tally_dist (set_match_length s1 v) 1 (v - MIN_MATCH)) as [s4 bf]. cbn [fst snd] in Ebf |- *. exact Ebf.
    - destruct (rtally_lit s1 v HF) as [_ Ebf]. cbv zeta in Ebf.
      destruct (tr_tally_lit (set_match_length s1 v) _) as [s4 bf]. cbn [fst snd] in Ebf |- *. exact Ebf.
  Qed.

  
  Lemma rtrip_end : forall s1 s7 adv, RTI s1 -> 1 <= ds_lookahead s1 -> RTREL s1 s7 adv -> 1 <= adv <= ds_lookahead s1 -> adv <= 258 ->
    dwf s7 /\ SV c0 s7 /\ KV s7 = KV s0 /\ ds_pending s7 = 0 /\ dmode s7 = 2 /\ ds_status s7 <> FINISH_STATE /\ OUTLE s0 s7
    /\ ds_strm s7 = ds_strm s1 /\ lz_meas s7 < lz_meas s1 /\ 0 <= ds_lookahead s7 <= 2 * ds_w_size s1
    /\ nsym s7 = nsym s1 + 1 /\ ds_sym_next s7 = ds_sym_next s1 + 3 /\ ds_sym_end s7 = ds_sym_end s1 /\ ds_lit_bufsize s7 = ds_lit_bufsize s1
    /\ (nsym s7 <= ds_lit_bufsize s7 - 2 -> DX s7)
    /\ fb_entry s7 0
    /\ DXX s7 /\ BND s7.
  Proof.
    intros s1 s7 adv HF Hl1 TR Hadv Hadv2.
    pose proof HF as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (RTI_facts s1 HF) as (D & X & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
    destruct TR as (T7 & Estr7 & Elook7 & Hml7 & Ems7 & Ehd7 & Epv7 & Eih7 & Lpb7 & Bpb7 & Llt7 & Ldt7 & Blt7 & Bdt7 & BQ7 & N7 & Esn7).
    pose proof (TF_fields _ _ T7) as ((Egm & Elz & Enm & Emc & Elv & Esy) & (Eins & Ews & Epl & Ema & Epm & Emt & Ehw & Ewsz) & (Ebs & Ewr & Est & Elbs & Ebl & Eldl & Eddl & Ebdl)
                                        & (Edep & Eblc & Eol & Esl & Ehs & Ewm & Ehm & Ehsh) & (Estrm & Epd & Epo & Ebv & Ebb & Elf & Ewin & EKV & Ese) & (Ewb & Ehb & Epbs & Egz & Eme & Ehp)).
    assert (Em7 : dmode s7 = 2) by (unfold dmode; rewrite Elv, Esy; exact Hm).
    pose proof (dx_tfc _ X) as Xtfc. pose proof (dx_tdl _ X) as Xtdl. pose proof (dx_depth _ X) as Xdepth. pose proof (dx_blc _ X) as Xblc.
    assert (Htfc7 : forall t i, 0 <= arr_get (tree_fc s7 t) i < 65536).
    { intros t i. destruct t; cbn [tree_fc]; [apply Blt7 | apply Bdt7 | rewrite Ebl; apply (Xtfc DeflateState.TB i)]. }
    assert (Htdl7 : forall t i, 0 <= arr_get (tree_dl s7 t) i < 65536).
    { intros t i. destruct t; cbn [tree_dl]; rewrite ?Eldl, ?Eddl, ?Ebdl; [apply (Xtdl DeflateState.TL i) | apply (Xtdl DeflateState.TD i) | apply (Xtdl DeflateState.TB i)]. }
    assert (HC7 : CHAIN s7 (ds_strstart s7 - 1) (ds_strstart s7 - 1)).
    { apply (CHAIN_same s1); [exact Ehd7 | exact Epv7 | exact Ehs | exact Ews | exact Ewm |].
      rewrite Estr7. eapply CHAIN_mono; [| | exact (dx_chain _ X ltac:(rewrite Hm; lia))]; clear - Hadv; lia. }
    assert (D7 : dwf s7).
    { apply (dwf_TF_transfer s1 s7 D T7); rewrite ?Estr7, ?Elook7, ?Ems7, ?Eih7, ?Ehd7, ?Epv7; try reflexivity; try assumption.
      - clear - Hstr Hadv. lia.
      - clear - Hadv. lia.
      - clear - Hsl. lia.
      - pose proof (df_ins _ D). clear - H Hadv. lia.
      - exact (df_ms _ D).
      - pose proof (dx_insh _ X). clear - H. lia.
      - exact (df_hb _ D).
      - exact (df_pb _ D). }
    assert (XX7 : DXX s7).
    { apply (DXX_TF_transfer s1 s7 X T7); rewrite ?Eih7, ?Hm; try assumption.
      - exact (dx_insh _ X).
      - unfold MAX_MATCH, MIN_MATCH in *. clear - Hml7. lia.
      - intros HH. discriminate HH.
      - intros HH. discriminate HH.
      - clear. lia. }
    assert (V7 : SV c0 s7) by (apply (SV_strm c0 s1); [exact Estrm | exact V]).
    assert (Hl7 : ds_level s7 <> 0) by (intros E0; unfold dmode in Em7; rewrite E0 in Em7; discriminate Em7).
    assert (X7 : nsym s7 <= ds_lit_bufsize s7 - 2 -> DX s7).
    { intros Hn7. destruct BQ7 as (Q1 & Q2 & Q3 & Q4).
      apply (DXX_DX s7 XX7 (SLOW3_mode s7 ltac:(rewrite Em7; lia))); rewrite ?Em7, ?Emt, ?N7, ?Eol, ?Esl, ?Epd, ?Epo, ?Ebv, ?Ebs, ?Ema; try assumption.
      - pose proof (RefDeflSafeI1.dx_matches _ X) as HM. clear - HM. lia.
      - rewrite <- N7. exact Q1.
      - revert Hn7. rewrite N7, Elbs. clear - Hn. intros Hn7. lia.
      - rewrite <- N7. exact Q3.
      - exact (dx_opt _ X).
      - exact (dx_stat _ X).
      - intros _. rewrite Estr7, Hma. clear - Hext Hn Hadv Hadv2. lia.
      - intros _. exact (dx_pout0 _ X Hp).
      - exact (dx_biv _ X).
      - intros _. exact HC7. }
    assert (FE7 : fb_entry s7 0).
    { apply (fb_entry_intro c0 s7 0 HC0w D7 V7); rewrite ?Epd, ?Epo, ?Ebv, ?Eol, ?Esl, ?Edep, ?Eblc, ?Elv, ?Estr7, ?Ebs, ?N7, ?Elbs; try assumption.
      - exact (dx_pout0 _ X Hp).
      - exact (dx_biv _ X).
      - clear - Hn. lia.
      - exact (dx_opt _ X).
      - exact (dx_stat _ X).
      - intros E0. apply Hl7. rewrite Elv. exact E0.
      - clear - Hext Hn Hadv Hadv2. lia.
      - clear. lia. }
    split; [exact D7|]. split; [exact V7|]. split; [rewrite EKV; exact HK|]. split; [rewrite Epd; exact Hp|]. split; [exact Em7|].
    split; [rewrite Est; exact Hst|]. split; [apply (OUTLE_trans _ s1); [exact Ho | apply OUTLE_strm; exact Estrm]|].
    split; [exact Estrm|]. split; [unfold lz_meas; rewrite Estrm, Elook7; clear - Hadv; lia|]. split; [rewrite Elook7; clear - Hadv Hlook Hsl Hstr; lia|].
    split; [exact N7|]. split; [exact Esn7|]. split; [exact Ese|]. split; [exact Elbs|]. split; [exact X7|]. split; [exact FE7|].
    split; [exact XX7 | exact (conj (fun _ => HC7) (SLOW3_mode s7 ltac:(rewrite Em7; lia)))].
  Qed.

  
  Definition RRET (s' : deflate_state) (bs : block_state) : Prop :=
    DC c0 s' /\ KV s' = KV s0 /\ OUTLE s0 s' /\ bs = need_more.

  
  Lemma rflush : forall s last, dwf s -> SV c0 s -> DXX s -> fb_entry s last -> ds_status s <> FINISH_STATE -> dmode s = 2 -> BND s ->
    KV s = KV s0 -> OUTLE s0 s ->
    let s' := flush_block_only s last in
    fblk_ok fb_safe s last
    /\ DC c0 s' /\ KV s' = KV s0 /\ OUTLE s0 s' /\ dmode s' = 2 /\ ds_status s' <> FINISH_STATE
    /\ ds_lookahead s' = ds_lookahead s /\ (ds_pending s' = 0 \/ cs_avail_out (ds_strm s') = 0)
    /\ cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s) /\ ds_match_available s' = ds_match_available s.
  Proof.
    intros s last D V XX FE Hst Hm B HK Ho s'.
    pose proof (flush_block_only_facts c0 s last HFB HC0w D V XX FE Hst ltac:(rewrite Hm; lia) B) as FB. cbv zeta in FB.
    destruct FB as (FO & DC' & HK' & Ho' & EPF & Estr' & Elook' & Ebs' & Eml' & Ewin' & Esn' & Hpa & Eain & Enin).
    subst s'. pose proof DC' as [[D' X'] V'].
    pose proof (PF_fields _ _ EPF) as (_ & (_ & _ & _ & Ema' & _) & (Est' & _) & _).
    split; [apply (fblk_ok_intro s last FO (SV_aout c0 _ HC0w V') (lz_keeps_intro c0 _ _ D D' V V' HK' Ho'))|].
    split; [exact DC'|]. split; [rewrite HK'; exact HK|]. split; [exact (OUTLE_trans _ _ _ Ho Ho')|].
    split; [rewrite (dmode_PF _ _ EPF); exact Hm|]. split; [rewrite Est'; exact Hst|].
    split; [exact Elook'|]. split; [exact Hpa|]. split; [exact Eain | exact Ema'].
  Qed.

  Lemma rle_outcome : forall s s1 s7 adv (bf : bool),
    RTI s1 -> lz_meas s1 = lz_meas s -> 1 <= ds_lookahead s1 -> RTREL s1 s7 adv -> 1 <= adv <= ds_lookahead s1 -> adv <= 258 ->
    bf = (ds_sym_next s1 + 3 =? ds_sym_end s1) ->
    (bf = true -> fblk_ok fb_safe s7 0)
    /\ match snd (st_bflush0 s7 bf) with
       | LCont => RTI (fst (st_bflush0 s7 bf)) /\ lz_meas (fst (st_bflush0 s7 bf)) < lz_meas s
       | LBreak => RTI (fst (st_bflush0 s7 bf)) /\ ds_lookahead (fst (st_bflush0 s7 bf)) = 0
       | LRet bs => RRET (fst (st_bflush0 s7 bf)) bs
       end.
  Proof.
    intros s s1 s7 adv bf HF1 Emeas Hl1 TR Hadv Hadv2 Ebf.
    pose proof (RTI_facts s1 HF1) as (D1 & X1 & V1 & Sw1 & Sh1 & Sl1 & Hma1 & Hn1 & Hsn1 & Hse1 & Hstr1 & Hlook1 & Hsl1 & Hext1).
    pose proof (rtrip_end s1 s7 adv HF1 Hl1 TR Hadv Hadv2) as TE.
    destruct TE as (D7 & V7 & HK7 & Hp7 & Hm7 & Hst7 & Ho7 & Estrm7 & Hmeas7 & Hl7 & N7 & Esn7 & Ese7 & Elbs7 & X7 & FE7 & XX7 & B7).
    split; [intros _; exact (proj1 (rflush s7 0 D7 V7 XX7 FE7 Hst7 Hm7 B7 HK7 Ho7))|].
    unfold st_bflush0. destruct bf.
    - rewrite flush_block_eq'.
      pose proof (rflush s7 0 D7 V7 XX7 FE7 Hst7 Hm7 B7 HK7 Ho7) as FB. cbv zeta in FB.
      destruct FB as (_ & DC' & HK' & Ho' & Hm' & Hst' & Elook' & Hpa & Eain & _).
      set (s' := flush_block_only s7 0) in *. clearbody s'.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s')) 0) as [A0|A0]; cbn [Z.eqb negb fst snd].
      + split; [exact DC'|]. split; [exact HK'|]. split; [exact Ho'|]. reflexivity.
      + split.
        * split; [exact DC'|]. split; [exact HK'|]. split; [destruct Hpa as [P0|A00]; [exact P0 | exfalso; exact (A0 A00)]|].
          split; [exact Hm'|]. split; [exact Hst'|]. exact Ho'.
        * unfold lz_meas. rewrite Elook', Eain. unfold lz_meas in Hmeas7, Emeas. rewrite <- Emeas. exact Hmeas7.
    - cbn [fst snd].
      assert (Hn7 : nsym s7 <= ds_lit_bufsize s7 - 2).
      { symmetry in Ebf. apply Z.eqb_neq in Ebf. rewrite (df_symend _ D1) in Ebf. rewrite Elbs7, N7. clear - Ebf Hsn1 Hn1. lia. }
      split.
      + split; [split; [split; [exact D7 | exact (X7 Hn7)] | exact V7]|]. split; [exact HK7|]. split; [exact Hp7|].
        split; [exact Hm7|]. split; [exact Hst7|]. exact Ho7.
      + rewrite <- Emeas. exact Hmeas7.
  Qed.

  Lemma rl_body_eq2 : forall s,
    rl_body s flush = match snd (rl_fill s flush) with
                      | Some o => (fst (rl_fill s flush), o)
                      | None => st_bflush0 (fst (rl_tally (rl_run (fst (rl_fill s flush))))) (snd (rl_tally (rl_run (fst (rl_fill s flush)))))
                      end.
  Proof.
    intros s. unfold rl_body. destruct (rl_fill s flush) as [s1 e]. cbn [fst snd]. destruct e; [reflexivity|]. destruct (rl_tally (rl_run s1)); reflexivity.
  Qed.

  
  Lemma rle_step : forall s, RTI s ->
    rl_trip_ok fb_safe s flush
    /\ match snd (rl_body s flush) with
       | LCont => RTI (fst (rl_body s flush)) /\ lz_meas (fst (rl_body s flush)) < lz_meas s
       | LBreak => RTI (fst (rl_body s flush)) /\ ds_lookahead (fst (rl_body s flush)) = 0
       | LRet bs => RRET (fst (rl_body s flush)) bs
       end.
  Proof.
    intros s HF.
    pose proof HF as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (rfill_stage s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & Emeas & Hfw & Ews1 & Hnone & Hbrk & Hret & Hnc & Hss1).
    rewrite rl_body_eq2.
    set (s1 := fst (rl_fill s flush)) in *.
    pose proof HF1 as (HDC1 & HK1 & Hp1 & Hm1 & Hst1 & Ho1).
    pose proof (RTI_facts s1 HF1) as (D1 & X1 & V1 & Sw1 & Sh1 & Sl1 & Hma1 & Hn1 & Hsn1 & Hse1 & Hstr1 & Hlook1 & Hsl1 & Hext1).
    destruct (snd (rl_fill s flush)) as [o|] eqn:Eo.
    - split.
      { split; [exact (DC_DOK c0 s HC0w HDC)|]. split; [exact Hfw|]. intros HH; rewrite Eo in HH; discriminate HH. }
      cbn [fst snd]. destruct o as [| |bs].
      + exfalso. exact (Hnc eq_refl).
      + split; [exact HF1 | exact (Hbrk eq_refl)].
      + rewrite (Hret bs eq_refl). split; [exact HDC1|]. split; [exact HK1|]. split; [exact Ho1 | reflexivity].
    - pose proof (Hnone eq_refl) as Hl1.
      pose proof (rtally_stage s1 HF1 Hl1) as TS. cbv zeta in TS. destruct TS as ((adv & TR & Hadv & Hadv2) & Ebf & Hml2 & Hml2' & (v & Erun)).
      pose proof (rle_outcome s s1 (fst (rl_tally (rl_run s1))) adv (snd (rl_tally (rl_run s1))) HF1 Emeas Hl1 TR Hadv Hadv2 Ebf) as [FOK OUT].
      split; [| exact OUT].
      split; [exact (DC_DOK c0 s HC0w HDC)|]. split; [exact Hfw|]. intros _.
      change ((DOK s1 /\ 1 <= ds_lookahead s1 /\ ds_strstart s1 + ds_lookahead s1 <= 2 * ds_w_size s1
               /\ (MIN_MATCH <= ds_lookahead s1 -> 0 < ds_strstart s1 -> ds_strstart s1 + MAX_MATCH < 2 * ds_w_size s1)
               /\ (forall j, 0 <= j < 2 * ds_w_size s1 -> 0 <= arr_get (ds_window s1) j < 256))
              /\ (DOK (rl_run s1) /\ 1 <= ds_lookahead (rl_run s1) /\ ds_strstart (rl_run s1) + ds_lookahead (rl_run s1) <= 2 * ds_w_size (rl_run s1)
                  /\ 0 <= ds_match_length (rl_run s1) <= ds_lookahead (rl_run s1) /\ ds_match_length (rl_run s1) <= MAX_MATCH
                  /\ 0 <= ds_sym_next (rl_run s1) /\ ds_sym_next (rl_run s1) + 3 <= 3 * ds_lit_bufsize (rl_run s1) /\ 0 <= ds_sym_end (rl_run s1) < 2 ^ 32
                  /\ (forall j, 0 <= j < 2 * ds_w_size (rl_run s1) -> 0 <= arr_get (ds_window (rl_run s1)) j < 256)
                  /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc (rl_run s1)) i < 65536)
                  /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc (rl_run s1)) i < 65536)
                  /\ (snd (rl_tally (rl_run s1)) = true -> fblk_ok fb_safe (fst (rl_tally (rl_run s1))) 0))).
      split.
      + split; [exact (DC_DOK c0 s1 HC0w HDC1)|]. split; [exact Hl1|]. split; [exact Hsl1|].
        split; [intros _ _; rewrite Ews1; exact Hss1|]. exact (df_wb _ D1).
      + rewrite Erun in Hml2, Hml2' |- *. revert Hml2 Hml2' FOK. rewrite Erun. dsred. intros Hml2 Hml2' FOK.
        destruct (DD_set_insert s1 (ds_insert s1) D1 X1 (df_ins _ D1) (dx_ins _ X1)) as [_ _].
        split.
        { pose proof (DC_DOK c0 s1 HC0w HDC1) as OK1. destruct OK1; constructor; dsred; assumption. }
        split; [exact Hl1|]. split; [exact Hsl1|]. split; [exact Hml2|]. split; [exact Hml2'|].
        split; [clear - Hsn1 Hn1; lia|]. split; [clear - Hsn1 Hn1; lia|]. split; [rewrite Hse1; clear - Sl1; lia|].
        split; [exact (df_wb _ D1)|]. split; [intros i _; exact (dx_tfc _ X1 DeflateState.TL i)|].
        split; [intros i _; exact (dx_tfc _ X1 DeflateState.TD i) | exact FOK].
  Qed.

  
  Lemma rle_loop : forall fuel s, RTI s -> lz_meas s < Z.of_nat fuel ->
    rl_loop_ok fb_safe fuel s flush
    /\ match snd (deflate_rle_loop fuel s flush) with
       | None => RTI (fst (deflate_rle_loop fuel s flush)) /\ ds_lookahead (fst (deflate_rle_loop fuel s flush)) = 0
       | Some bs => RRET (fst (deflate_rle_loop fuel s flush)) bs
       end.
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz.
    { exfalso. pose proof (RTI_facts s HI) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D). unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite rl_loop_ok_S, rloop_step. destruct (rle_step s HI) as [HT HC].
    destruct (snd (rl_body s flush)) eqn:E.
    - destruct HC as [HI' Hm'].
      destruct (IH (fst (rl_body s flush)) HI' ltac:(lia)) as [HL HF].
      split; [exact (conj HT HL) | exact HF].
    - cbn [fst snd]. split; [exact (conj HT I) | exact HC].
    - cbn [fst snd]. split; [exact (conj HT I) | exact HC].
  Qed.

  
  Lemma rle_tail : forall s, RTI s -> ds_lookahead s = 0 ->
    tail0_ok fb_safe s flush
    /\ BFPOST c0 s0 flush (tail0 s flush).
  Proof.
    intros s HF Hl0.
    pose proof HF as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (RTI_facts s HF) as (D & X & V & Sw & Sh & Sl & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
    set (st := set_insert s 0).
    destruct (DD_set_insert s 0 D X ltac:(clear - Hstr; lia) ltac:(clear - Sw; lia)) as [Dst Xst]. fold st in Dst, Xst.
    assert (Vst : SV c0 st) by (apply (SV_strm c0 s st eq_refl V)).
    assert (DCst : DC c0 st) by (exact (conj (conj Dst Xst) Vst)).
    assert (Hpst : ds_pending st = 0) by (exact Hp).
    assert (Hmst : dmode st = 2) by (exact Hm).
    assert (Hstst : ds_status st <> FINISH_STATE) by (exact Hst).
    assert (HKst : KV st = KV s0) by (exact HK).
    assert (Hlst : ds_lookahead st = 0) by (exact Hl0).
    assert (Host : OUTLE s0 st) by (exact Ho).
    assert (Hmast : ds_match_available st = 0) by (exact Hma).
    assert (FB : forall last, 0 <= last <= 1 ->
      let s' := flush_block_only st last in
      fblk_ok fb_safe st last /\ DC c0 s' /\ KV s' = KV s0 /\ OUTLE s0 s' /\ ds_lookahead s' = 0 /\ (ds_pending s' = 0 \/ cs_avail_out (ds_strm s') = 0)
      /\ ds_match_available s' = 0).
    { intros last Hlast.
      pose proof (rflush st last Dst Vst (DX_DXX _ Xst) (DC_fb_entry c0 st last HC0w DCst Hpst ltac:(rewrite Hmst; lia) Hlast) Hstst Hmst (DX_BND st Xst) HKst Host) as FB. cbv zeta in FB.
      destruct FB as (FO & DC' & HK' & Ho' & _ & _ & Elook' & Hpa & _ & Ema').
      cbv zeta. split; [exact FO|]. split; [exact DC'|]. split; [exact HK'|]. split; [exact Ho'|].
      split; [rewrite Elook'; exact Hlst|]. split; [exact Hpa | rewrite Ema'; exact Hmast]. }
    split.
    - unfold tail0_ok. cbv zeta. fold st.
      split; [exact (DC_DOK c0 st HC0w DCst)|].
      split; [intros _; exact (proj1 (FB 1 ltac:(lia))) | intros _ _; exact (proj1 (FB 0 ltac:(lia)))].
    - unfold tail0. fold st. unfold deflate_tail. destruct (Z.eqb_spec flush Z_FINISH) as [F4|F4].
      + rewrite flush_block_eq'. destruct (FB 1 ltac:(lia)) as (_ & DC' & HK' & Ho' & Hl' & Hpa & Hma').
        set (s' := flush_block_only st 1) in *. clearbody s'.
        destruct (Z.eqb_spec (cs_avail_out (ds_strm s')) 0) as [A0|A0]; cbn [negb Z.eqb]; unfold BFPOST; cbn [fst snd].
        * split; [exact DC'|]. split; [exact HK'|]. split; [exact Ho'|]. split; [intros HH; discriminate HH|].
          split; [intros _; exact Hl'|]. intros HH; discriminate HH.
        * split; [exact DC'|]. split; [exact HK'|]. split; [exact Ho'|]. split; [intros HH; discriminate HH|].
          split; [intros _; exact Hl'|]. intros _. destruct Hpa as [P0|A00]; [exact P0 | exfalso; exact (A0 A00)].
      + destruct (Z.eqb_spec (ds_sym_next st) 0) as [N0|N0]; cbn [negb].
        * unfold BFPOST; cbn [fst snd].
          split; [exact DCst|]. split; [exact HKst|]. split; [exact Host|]. split; [intros _; split; [exact Hpst | split; [exact F4 | exact Hmast]]|].
          split; [intros [HH|HH]; discriminate HH|]. intros HH; discriminate HH.
        * rewrite flush_block_eq'. destruct (FB 0 ltac:(lia)) as (_ & DC' & HK' & Ho' & Hl' & Hpa & Hma').
          set (s' := flush_block_only st 0) in *. clearbody s'.
          destruct (Z.eqb_spec (cs_avail_out (ds_strm s')) 0) as [A0|A0]; cbn [negb Z.eqb]; unfold BFPOST; cbn [fst snd].
          -- split; [exact DC'|]. split; [exact HK'|]. split; [exact Ho'|]. split; [intros HH; discriminate HH|].
             split; [intros [HH|HH]; discriminate HH|]. intros HH; discriminate HH.
          -- split; [exact DC'|]. split; [exact HK'|]. split; [exact Ho'|].
             split; [intros _; split; [destruct Hpa as [P0|A00]; [exact P0 | exfalso; exact (A0 A00)] | split; [exact F4 | exact Hma']]|].
             split; [intros [HH|HH]; discriminate HH|]. intros HH; discriminate HH.
  Qed.

End Rle.





Theorem rle_bf_spec : FB_CALL -> BF_SPEC 2 (rle_ok fb_safe) deflate_rle.
Proof.
  intros HFB c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm.
  assert (HF : RTI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  destruct (rle_loop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [HL HR].
  assert (POST : BFPOST c0 s flush (deflate_rle s flush)).
  { unfold deflate_rle.
    destruct (deflate_rle_loop (lz_fuel s) s flush) as [s' r] eqn:E. cbn [fst snd] in HR.
    destruct r as [bs|].
    + destruct HR as (DC' & HK' & Ho' & ->). unfold BFPOST; cbn [fst snd].
      split; [exact DC'|]. split; [exact HK'|]. split; [exact Ho'|]. split; [intros HH; discriminate HH|].
      split; [intros [HH|HH]; discriminate HH|]. intros HH; discriminate HH.
    + destruct HR as [HF' Hl']. exact (proj2 (rle_tail c0 s flush HC0 HFB _ HF' Hl')). }
  split; [| exact POST].
  unfold rle_ok. split; [exact HL|]. split.
  - destruct (snd (deflate_rle_loop (lz_fuel s) s flush)); [exact I|].
    destruct HR as [HF' Hl']. exact (proj1 (rle_tail c0 s flush HC0 HFB _ HF' Hl')).
  - destruct POST as (DC' & HK' & Ho' & _). pose proof DC' as [[D' X'] V'].
    split; [exact (lz_keeps_intro c0 _ _ D D' V V' HK' Ho') | exact (DC_DOK c0 _ (c0'_ok _ HC0) DC')].
Qed.
End RefDeflSafeL4.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflSafeL4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL5.

Module RefDeflFast5.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFast6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFast6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSlow4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSlow4.RefDeflFast4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation SP := (sp - 96).

Local Ltac nf := cbn [dfF].
Lemma sx32_cases : forall a, 0 <= a < 2 ^ 32 ->
  (a < 2 ^ 31 /\ szwrap 32 a mod 2 ^ 64 = a) \/ (2 ^ 31 <= a /\ szwrap 32 a mod 2 ^ 64 = a + 2 ^ 64 - 2 ^ 32).
Proof.
  intros a Ha. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296 in *.
  change (2 ^ 31) with 2147483648. change (2 ^ 64) with 18446744073709551616.
  destruct (Z_lt_le_dec a 2147483648).
  - left. split; [lia|]. rewrite (Z.mod_small (a + 2147483648)) by lia. rewrite Z.mod_small by lia. lia.
  - right. split; [lia|]. replace ((a + 2147483648) mod 4294967296) with (a + 2147483648 - 4294967296) by (Z.to_euclidean_division_equations; lia).
    Z.to_euclidean_division_equations; lia.
Qed.
Lemma sx32_u64_ge : forall a q, 0 <= a < 2 ^ 32 -> 0 <= q < 2 ^ 31 -> q <= a -> q <= szwrap 32 a mod 2 ^ 64.
Proof. intros a q Ha Hp Hle. destruct (sx32_cases a Ha) as [[? E]|[? E]]; rewrite E; lia. Qed.
Lemma sx32_u64_nz : forall a, 0 < a < 2 ^ 32 -> szwrap 32 a mod 2 ^ 64 <> 0.
Proof. intros a Ha. destruct (sx32_cases a ltac:(lia)) as [[? E]|[? E]]; rewrite E; lia. Qed.
Lemma snez_sx32 : forall a, 0 <= a < 2 ^ 32 -> (if 0 <? szwrap 32 a mod 2 ^ 64 then 1 else 0) = (if 0 <? a then 1 else 0).
Proof.
  intros a Ha. destruct (sx32_cases a Ha) as [[? E]|[? E]]; rewrite E; [reflexivity|].
  destruct (Z.ltb_spec 0 (a + 2 ^ 64 - 2 ^ 32)); destruct (Z.ltb_spec 0 a); first [reflexivity | lia].
Qed.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  let P19 := fresh "P19" in let P18 := fresh "P18" in let P22 := fresh "P22" in let P21 := fresh "P21" in
  pose proof HRG as (P8 & P2 & P9 & P20 & P19 & P18 & P22 & P21).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].


Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.


Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
Local Ltac open_hregs0 HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  let P19 := fresh "P19" in let P22 := fresh "P22" in let P21 := fresh "P21" in
  pose proof HRG as (P8 & P2 & P9 & P20 & P19 & P22 & P21).







Definition fb_bufp (X : deflate_state) : Z :=
  if ds_block_start X <? 0 then 0 else W + wrap32 (ds_block_start X).
Definition fb_len (X : deflate_state) : Z := wrap64 (ds_strstart X - ds_block_start X).

Lemma bs_facts : forall bs, - 2 ^ 63 <= bs < 2 ^ 63 ->
  szwrap 64 (bs mod 2 ^ 64) = bs /\ (bs mod 2 ^ 64) mod 2 ^ 32 = wrap32 bs /\ 0 <= bs mod 2 ^ 64 < 2 ^ 64.
Proof.
  intros bs Hbs. split; [rewrite szwrap_mod by lia; apply szwrap_small; lia|].
  split; [rewrite wrap32_mod; apply mod_pow2_mod_pow2; lia|]. apply Z.mod_pos_bound. lia.
Qed.

Lemma fp_len_eq : forall X, 0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) ->
  fp_len X = (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
  /\ 0 <= fp_len X <= ds_pending X /\ fp_len X <= cs_avail_out (ds_strm X).
Proof.
  intros X Hp Ha. unfold fp_len. rewrite wrap32_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia.
Qed.

Definition break_st (X : deflate_state) : deflate_state :=
  set_insert X (if ds_strstart X <? 2 then ds_strstart X else 2).

End Walk.
End RefDeflFast5.

Module RefDeflFast7.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require SendModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.SendModel.RefLmatch_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFillWin4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefSendTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTrFlushBits_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFast6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFast6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSlow4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSlow4.RefDeflFast4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflFast5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation SP := (sp - 96).






Definition ILI (X : deflate_state) : Prop :=
  0 <= ds_strstart X /\ 0 <= ds_ins_h X < 2 ^ 31 /\ ds_hash_mask X = hs - 1 /\ ds_w_mask X = ws - 1 /\ 0 <= ds_hash_shift X < 32
  /\ 0 <= ds_sym_next X < 2 ^ 32 /\ 0 <= ds_sym_end X < 2 ^ 32 /\ 0 <= ds_lookahead X <= 2 * ws
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256)
  /\ (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head X) j < 65536)
  /\ arr_len (ds_head X) = hs.


Lemma tdist1_view : forall X,
  (ds_match_length (tdist1 X), ds_lookahead (tdist1 X), ds_max_lazy_match (tdist1 X), ds_strstart (tdist1 X), ds_hash_shift (tdist1 X),
   ds_hash_mask (tdist1 X), ds_sym_next (tdist1 X), ds_sym_end (tdist1 X), ds_dyn_dtree_fc (tdist1 X), ds_ins_h (tdist1 X), ds_w_mask (tdist1 X),
   ds_window (tdist1 X), ds_head (tdist1 X), ds_w_size (tdist1 X))
  = (ds_match_length X, ds_lookahead X, ds_max_lazy_match X, ds_strstart X, ds_hash_shift X,
     ds_hash_mask X, ds_sym_next X + 3, ds_sym_end X, ds_dyn_dtree_fc X, ds_ins_h X, ds_w_mask X, ds_window X, ds_head X, ds_w_size X).
Proof. intros X. unfold tdist1. dsred. reflexivity. Qed.

Lemma tdist2_view : forall X dc,
  (ds_match_length (tdist2 X dc), ds_lookahead (tdist2 X dc), ds_max_lazy_match (tdist2 X dc), ds_strstart (tdist2 X dc), ds_hash_shift (tdist2 X dc),
   ds_hash_mask (tdist2 X dc), ds_sym_next (tdist2 X dc), ds_sym_end (tdist2 X dc), ds_ins_h (tdist2 X dc), ds_w_mask (tdist2 X dc),
   ds_window (tdist2 X dc), ds_head (tdist2 X dc), ds_w_size (tdist2 X dc))
  = (ds_match_length X, ds_lookahead X - ds_match_length X, ds_max_lazy_match X, ds_strstart X, ds_hash_shift X,
     ds_hash_mask X, ds_sym_next X, ds_sym_end X, ds_ins_h X, ds_w_mask X, ds_window X, ds_head X, ds_w_size X).
Proof. intros X dc. unfold tdist2. dsred. reflexivity. Qed.

Lemma tlit1_view : forall X,
  (ds_lookahead (tlit1 X), ds_strstart (tlit1 X)) = (ds_lookahead X - 1, ds_strstart X + 1).
Proof. intros X. unfold tlit1. dsred. reflexivity. Qed.

Lemma noins_view : forall X,
  (ds_lookahead (noins_st X), ds_strstart (noins_st X), ds_sym_next (noins_st X), ds_sym_end (noins_st X))
  = (ds_lookahead X, ds_strstart X + ds_match_length X, ds_sym_next X, ds_sym_end X).
Proof. intros X. unfold noins_st. dsred. reflexivity. Qed.






Lemma flush_block_snd : forall s last,
  snd (flush_block s last)
  = (if cs_avail_out (ds_strm (fst (flush_block s last))) =? 0
     then Some (if negb (last =? 0) then finish_started else need_more) else None).
Proof.
  intros s last. unfold flush_block. cbv zeta.
  destruct (cs_avail_out (ds_strm (flush_block_only s last)) =? 0) eqn:E; cbn [fst snd]; rewrite E; reflexivity.
Qed.

End Walk.
End RefDeflFast7.

Module RefDeflSlow7.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require SendModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.SendModel.RefLmatch_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFillWin4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefSendTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTrFlushBits_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFast6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFast3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSlow1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSlow6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSlow2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSlow6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSlow3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSlow4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSlow6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSlow5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSlow6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation SP := (sp - 112).


Lemma fpx_view : forall s len,
  (ds_strstart (fp_tail s len), ds_lookahead (fp_tail s len)) = (ds_strstart s, ds_lookahead s).
Proof. intros s len. unfold fp_tail. destruct (_ =? 0); dsred; reflexivity. Qed.

Lemma flush_block_snd : forall s last,
  snd (flush_block s last)
  = (if cs_avail_out (ds_strm (fst (flush_block s last))) =? 0
     then Some (if negb (last =? 0) then finish_started else need_more) else None).
Proof.
  intros s last. unfold flush_block. cbv zeta.
  destruct (cs_avail_out (ds_strm (flush_block_only s last)) =? 0) eqn:E; cbn [fst snd]; rewrite E; reflexivity.
Qed.





Lemma flush_block_fst : forall s last, fst (flush_block s last) = flush_block_only s last.
Proof. intros s last. unfold flush_block. destruct (_ =? 0); reflexivity. Qed.





Definition ILIS (X : deflate_state) : Prop :=
  0 <= ds_strstart X /\ 0 <= ds_ins_h X < 2 ^ 31 /\ ds_hash_mask X = hs - 1 /\ ds_w_mask X = ws - 1 /\ 0 <= ds_hash_shift X < 32
  /\ 0 <= ds_sym_next X < 2 ^ 18 /\ 0 <= ds_sym_end X < 2 ^ 18 /\ 0 <= ds_lookahead X <= 2 * ws
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256)
  /\ (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head X) j < 65536)
  /\ arr_len (ds_head X) = hs.





Lemma ltail_avail : forall X, cs_avail_out (ds_strm (ltail_st X)) = cs_avail_out (ds_strm X).
Proof. intros X. unfold ltail_st. dsred. reflexivity. Qed.

End Walk.
End RefDeflSlow7.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored9.
Module RefDeflStored9 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored9.

Module RefDeflate1.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Lemma szwrap32_hi : forall a, 2 ^ 31 <= a < 2 ^ 32 -> szwrap 32 a = a - 2 ^ 32.
Proof.
  intros a Ha. unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31).
  rewrite <- (Z.mod_add _ (-1)) by lia. rewrite Z.mod_small by lia. lia.
Qed.


Lemma mod64_nz : forall v, - 2 ^ 64 < v < 2 ^ 64 -> v <> 0 -> v mod 2 ^ 64 <> 0.
Proof.
  intros v Hv Hnz. destruct (Z_lt_le_dec v 0).
  - rewrite <- (Z.mod_add v 1) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
Lemma mod64_z : forall v, v = 0 -> v mod 2 ^ 64 = 0.
Proof. intros v ->. reflexivity. Qed.


Lemma szwrap32_cases : forall a, 0 <= a < 2 ^ 32 ->
  (a < 2 ^ 31 /\ szwrap 32 a = a) \/ (2 ^ 31 <= a /\ szwrap 32 a = a - 2 ^ 32).
Proof.
  intros a Ha. destruct (Z_lt_le_dec a (2 ^ 31)).
  - left. split; [lia|]. apply szwrap_small; lia.
  - right. split; [lia|]. apply szwrap32_hi; lia.
Qed.






Definition ERRMSG2 : Z := 0x2dd08.
Definition ERRMSG5 : Z := 0x2dd40.


Definition cfg_func (lv : Z) : Z := if lv =? 0 then 0x136b0 else if lv <=? 3 then 0x141a8 else 0x148a8.


Definition deVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 16); (35%nat, 2 ^ 63)].

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 96).

Local Ltac nf := cbn [dfF].

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].


Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.






Definition st4 (st : Z) : Prop := st = 42 \/ st = 57 \/ st = 113 \/ st = 666.





Definition rank_bad (old : Z) : bool := Z.leb (RANK flush) (RANK old) && negb (flush =? 4).

Local Ltac rb_tac old :=
  unfold rank_bad, RANK;
  destruct (Z.ltb_spec 4 flush); destruct (Z.ltb_spec 4 old); destruct (Z.eqb_spec flush 4);
  match goal with |- context [?a <=? ?b] => destruct (Z.leb_spec a b) end; cbn [andb negb]; first [reflexivity | exfalso; lia].
Definition st42_st (X : deflate_state) : deflate_state :=
  if (ds_status X =? 42) && (ds_wrap X =? 0) then set_status X BUSY_STATE else X.

End Walk.
End RefDeflate1.

Module RefDeflate2.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 96).
Local Notation CST := (RefDeflateK.CST ds).

Local Ltac nf := cbn [dfF].

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].


Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.







Definition zp_msgc (v : Z) : zs_ptrs :=
  ZSP (zp_in zp) (zp_out zp) (zp_zalloc zp) (zp_zfree zp) (zp_opaque zp) (zp_reserved zp) (fun _ => v).

Lemma zsl_vals_msgc : forall st, zsl_vals (zp_msgc (zp_msg zp (cs_msg st))) S st = zsl_vals zp S st.
Proof. intros st. reflexivity. Qed.

Lemma zsl_vals_msg_upd : forall st v e, list_upd (zsl_vals zp S st) 6 v = zsl_vals (zp_msgc v) S (cset_msg st e).
Proof. intros st v e. destruct st; reflexivity. Qed.
Definition XVB : bounds := [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64)].

End Walk.
End RefDeflate2.

Module RefDeflate3.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateG.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 96).
Local Notation CST := (RefDeflateK.CST ds).

Local Ltac nf := cbn [dfF].

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].


Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Lemma fp_len_eq : forall X, 0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) ->
  fp_len X = (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
  /\ 0 <= fp_len X <= ds_pending X /\ fp_len X <= cs_avail_out (ds_strm X).
Proof.
  intros X Hp Ha. unfold fp_len. rewrite wrap32_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia.
Qed.


Lemma aout_hi_facts : forall a, 2 ^ 31 <= a < 2 ^ 32 ->
  szwrap 32 a = a - 2 ^ 32 /\ (szwrap 32 a) mod 2 ^ 64 = a - 2 ^ 32 + 2 ^ 64.
Proof.
  intros a Ha. pose proof (szwrap32_hi a Ha) as E. split; [exact E|]. rewrite E.
  rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small by lia. lia.
Qed.


Definition FPOK (X : deflate_state) : Prop :=
  BINV PBL X
  /\ (let X1 := tr_flush_bits X in
      0 <= ds_pending X1 < 2 ^ 31 /\ ds_pending X1 <= PBL /\ 0 <= ds_pending_out X1 /\ ds_pending_out X1 + fp_len X1 <= PBL
      /\ 0 <= cs_total_out (ds_strm X1) < 2 ^ 64).


Definition FPst (X : deflate_state) : deflate_state :=
  let X1 := tr_flush_bits X in if fp_len X1 =? 0 then X1 else fp_tail X1 (fp_len X1).

Lemma FPst_eq : forall X, flush_pending X = FPst X.
Proof. intros X. rewrite flush_pending_eq. reflexivity. Qed.

Lemma fp_tail_strm : forall X1 len,
  cs_avail_out (ds_strm (fp_tail X1 len)) = cs_avail_out (ds_strm X1) - len
  /\ ds_pending (fp_tail X1 len) = ds_pending X1 - len.
Proof.
  intros X1 len. unfold fp_tail. destruct (ds_pending X1 - len =? 0); dsred; destruct (ds_strm X1); cbn; split; reflexivity.
Qed.

Local Ltac via Hfr := rewrite (Hfr _ eq_refl).
Local Ltac open_hregs0 HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in
  pose proof HRG as (P8 & P2 & P9).

End Walk.
End RefDeflate3.

Module RefDeflate4.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateSafe.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateSafe.RefDeflateM.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 96).
Local Notation CST := (RefDeflateK.CST ds).

Local Ltac nf := cbn [dfF].

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].


Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.




Local Ltac open_hregs0 HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in
  pose proof HRG as (P8 & P2 & P9).


Definition zh2_st (X : deflate_state) : deflate_state :=
  set_status (set_strm X (cset_adler (ds_strm X) adler32_init)) BUSY_STATE.

End Walk.
End RefDeflate4.

Module RefDeflate5.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 96).
Local Notation CST := (RefDeflateK.CST ds).

Local Ltac nf := cbn [dfF].

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].


Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.




Local Ltac open_hregs0 HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in
  pose proof HRG as (P8 & P2 & P9).





Definition bks_cond (X : deflate_state) : bool :=
  negb (cs_avail_in (ds_strm X) =? 0) || negb (ds_lookahead X =? 0) || (negb (flush =? 0) && negb (ds_status X =? 666)).






Definition bs_st (X : deflate_state) (b : block_state) : deflate_state :=
  if block_state_eqb b finish_started || block_state_eqb b finish_done then set_status X FINISH_STATE else X.





Definition tt_st (X : deflate_state) : deflate_state := if 0 <? ds_wrap X then set_wrap X (- ds_wrap X) else X.
Definition tt_rc (X : deflate_state) : Z := if negb (ds_pending X =? 0) then Z_OK else Z_STREAM_END.

End Walk.
End RefDeflate5.

Module RefDeflate6.




From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemFill.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 96).
Local Notation CST := (RefDeflateK.CST ds).

Local Ltac nf := cbn [dfF].

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].


Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.




Local Ltac open_hregs0 HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in
  pose proof HRG as (P8 & P2 & P9).
Definition bdt_st (X : deflate_state) : deflate_state :=
  if flush =? 3 then set_head X (arr_set (ds_head X) (hs - 1) 0) else X.





Definition bdm_st (X : deflate_state) : deflate_state :=
  if ds_lookahead X =? 0 then set_insert (set_block_start (set_strstart X 0) 0) 0 else X.

End Walk.
End RefDeflate6.

Module RefDeflate7.




From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateSafe.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateSafe.RefDeflateM.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 96).
Local Notation CST := (RefDeflateK.CST ds).

Local Ltac nf := cbn [dfF].

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].


Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.




Local Ltac open_hregs0 HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in
  pose proof HRG as (P8 & P2 & P9).
Definition abw_st (X : deflate_state) : deflate_state := if ds_wrap X <=? 0 then X else trailer_st X.


Definition tr2_stM (X : deflate_state) : deflate_state :=
  let p := ds_pending X in
  let ad := cs_adler (ds_strm X) in
  let t := cs_total_in (ds_strm X) in
  mput2 (mput2 (mput2 (mput2 (mput2 (mput2 (mput2 (mput2 X
    p ad (p + 1)) (p + 1) (ad / 2 ^ 8) (p + 2)) (p + 2) (ad / 2 ^ 16) (p + 3)) (p + 3) (ad / 2 ^ 24) (p + 4))
    (p + 4) t (p + 5)) (p + 5) (t / 2 ^ 8) (p + 6)) (p + 6) (t / 2 ^ 16) (p + 7)) (p + 7) (t / 2 ^ 24) (p + 8).

Lemma w8_land : forall a, wrap8 a = wrap8 (Z.land a 255).
Proof. intros a. rewrite !wrap8_mod'. symmetry. apply b8_land255. Qed.
Lemma w8_shr_land : forall a k, 0 <= k -> wrap8 (a / 2 ^ k) = wrap8 (Z.land (Z.shiftr a k) 255).
Proof. intros a k Hk. rewrite Z.shiftr_div_pow2 by exact Hk. apply w8_land. Qed.

Lemma tr2_stM_eq : forall X, ds_wrap X = 2 -> tr2_stM X = trailer_st X.
Proof.
  intros X W2. unfold tr2_stM, trailer_st. rewrite (proj2 (Z.eqb_eq _ _) W2). cbv zeta.
  set (pn := ds_pending X). set (ad := cs_adler (ds_strm X)). set (t := cs_total_in (ds_strm X)).
  change (mputl2 X [(pn, ad, pn + 1); (pn + 1, ad / 2 ^ 8, pn + 2); (pn + 2, ad / 2 ^ 16, pn + 3); (pn + 3, ad / 2 ^ 24, pn + 4);
                    (pn + 4, t, pn + 5); (pn + 5, t / 2 ^ 8, pn + 6); (pn + 6, t / 2 ^ 16, pn + 7); (pn + 7, t / 2 ^ 24, pn + 8)]
          = putl X [Z.land ad 255; Z.land (Z.shiftr ad 8) 255; Z.land (Z.shiftr ad 16) 255; Z.land (Z.shiftr ad 24) 255;
                    Z.land t 255; Z.land (Z.shiftr t 8) 255; Z.land (Z.shiftr t 16) 255; Z.land (Z.shiftr t 24) 255]).
  apply mputl2_putl. subst pn. cbn [MOK].
  repeat split; first [lia | apply w8_land | apply w8_shr_land; lia].
Qed.


Definition tr1_stM (X : deflate_state) : deflate_state :=
  let p := ds_pending X in
  let ad := cs_adler (ds_strm X) in
  mput2 (mput2 (mput2 (mput2 X
    p ((ad / 2 ^ 16) mod 2 ^ 32 / 2 ^ 8) (p + 1)) (p + 1) (ad / 2 ^ 16) (p + 2))
    (p + 2) (ad mod 2 ^ 32 / 2 ^ 8) (p + 3)) (p + 3) ad (p + 4).

Lemma tr1_stM_eq : forall X, ds_wrap X <> 2 -> 0 <= cs_adler (ds_strm X) -> tr1_stM X = trailer_st X.
Proof.
  intros X W2 Had. unfold tr1_stM, trailer_st, putShortMSB. rewrite (proj2 (Z.eqb_neq _ _) W2). cbv zeta.
  set (pn := ds_pending X). revert Had. generalize (cs_adler (ds_strm X)) as ad. intros ad Had.
  change (mputl2 X [(pn, (ad / 2 ^ 16) mod 2 ^ 32 / 2 ^ 8, pn + 1); (pn + 1, ad / 2 ^ 16, pn + 2); (pn + 2, ad mod 2 ^ 32 / 2 ^ 8, pn + 3); (pn + 3, ad, pn + 4)]
          = putl X [Z.shiftr (wrap32 (Z.shiftr ad 16)) 8; Z.land (wrap32 (Z.shiftr ad 16)) 255;
                    Z.shiftr (Z.land ad 65535) 8; Z.land (Z.land ad 65535) 255]).
  apply mputl2_putl. subst pn. cbn [MOK].
  repeat split; try lia.
  - rewrite !wrap8_mod', !Z.shiftr_div_pow2, wrap32_mod by lia. reflexivity.
  - rewrite !wrap8_mod', !Z.shiftr_div_pow2, wrap32_mod by lia. rewrite b8_land255, b8_mod32. reflexivity.
  - rewrite !wrap8_mod', !Z.shiftr_div_pow2 by lia. apply b8_hi32. exact Had.
  - rewrite !wrap8_mod'. apply b8_lo. exact Had.
Qed.

End Walk.
End RefDeflate7.

Module RefDeflateW1.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateG.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate7.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateSafe.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateSafe.RefDeflateM.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Lemma pending_set_wrap : forall s v, ds_pending (set_wrap s v) = ds_pending s.
Proof. intros; reflexivity. Qed.
Lemma wrap_set_wrap : forall s v, ds_wrap (set_wrap s v) = v.
Proof. intros; reflexivity. Qed.
Lemma strm_set_last_flush : forall s v, ds_strm (set_last_flush s v) = ds_strm s.
Proof. intros; reflexivity. Qed.
Lemma strm_set_status : forall s v, ds_strm (set_status s v) = ds_strm s.
Proof. intros; reflexivity. Qed.


Definition RES_fin (flush : Z) (X : deflate_state) : deflate_state * Z :=
  if negb (flush =? Z_FINISH) then (X, Z_OK)
  else if ds_wrap X <=? 0 then (X, Z_STREAM_END)
  else deflate_trailer X.


Definition RES_bde (flush : Z) (X : deflate_state) : deflate_state * Z :=
  if cs_avail_out (ds_strm X) =? 0 then (set_last_flush X (-1), Z_OK) else RES_fin flush X.

Definition oka_st (X : deflate_state) : deflate_state :=
  if cs_avail_out (ds_strm X) =? 0 then set_last_flush X (-1) else X.


Definition bs_st2 (X1 : deflate_state) (b : block_state) : deflate_state :=
  if block_state_eqb b finish_started || block_state_eqb b finish_done then set_status X1 FINISH_STATE else X1.


Definition RES_bs (flush : Z) (X2 : deflate_state) (b : block_state) : deflate_state * Z :=
  match b with
  | need_more | finish_started => (oka_st X2, Z_OK)
  | block_done => RES_bde flush (flush_pending (bdone_st X2 flush))
  | finish_done => RES_fin flush X2
  end.


Definition RES_bks (flush : Z) (X : deflate_state) : deflate_state * Z :=
  match deflate_blocks X flush with
  | (s, Some rc) => (s, rc)
  | (s, None) => RES_fin flush s
  end.

Lemma bks_cond_eq : forall flush X,
  negb (cs_avail_in (ds_strm X) =? 0) || negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE))
  = bks_cond flush X.
Proof. intros; reflexivity. Qed.

Lemma deflate_blocks_nc : forall flush X, bks_cond flush X = false -> deflate_blocks X flush = (X, None).
Proof. intros flush X Hc. unfold deflate_blocks. rewrite bks_cond_eq, Hc. reflexivity. Qed.

Lemma RES_bks_nc : forall flush X, bks_cond flush X = false -> RES_bks flush X = RES_fin flush X.
Proof. intros flush X Hc. unfold RES_bks. rewrite (deflate_blocks_nc flush X Hc). reflexivity. Qed.

Lemma deflate_blocks_c : forall flush X X1 b, bks_cond flush X = true -> run_compress_func X flush = (X1, b) ->
  deflate_blocks X flush
  = match b with
    | need_more | finish_started => (oka_st (bs_st2 X1 b), Some Z_OK)
    | block_done => let s := flush_pending (bdone_st (bs_st2 X1 b) flush) in
                    if cs_avail_out (ds_strm s) =? 0 then (set_last_flush s (-1), Some Z_OK) else (s, None)
    | finish_done => (bs_st2 X1 b, None)
    end.
Proof.
  intros flush X X1 b Hc E. unfold deflate_blocks. rewrite bks_cond_eq, Hc, E. unfold bs_st2, oka_st, bdone_st.
  destruct b; cbn [block_state_eqb orb andb negb]; reflexivity.
Qed.

Lemma RES_bks_c : forall flush X X1 b, bks_cond flush X = true -> run_compress_func X flush = (X1, b) ->
  RES_bks flush X = RES_bs flush (bs_st2 X1 b) b.
Proof.
  intros flush X X1 b Hc E. unfold RES_bks. rewrite (deflate_blocks_c flush X X1 b Hc E). unfold RES_bs, RES_bde.
  destruct b; try reflexivity. cbv zeta. destruct (cs_avail_out _ =? 0); reflexivity.
Qed.

Lemma RES_fin_nf : forall flush X, flush <> Z_FINISH -> RES_fin flush X = (X, Z_OK).
Proof. intros flush X H. unfold RES_fin. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma bks_cond_false : forall flush X, bks_cond flush X = false -> flush <> 0 -> ds_status X = 666.
Proof.
  intros flush X Hc Hf. unfold bks_cond in Hc.
  destruct (cs_avail_in (ds_strm X) =? 0); [|discriminate]. destruct (ds_lookahead X =? 0); [|discriminate].
  rewrite (proj2 (Z.eqb_neq _ _) Hf) in Hc. cbn in Hc. destruct (Z.eqb_spec (ds_status X) 666); [assumption | discriminate].
Qed.

Lemma gzhdr_st_eq : forall X, gzhdr_st X = gz_st X.
Proof.
  intros X. unfold gzhdr_st, gz_st, gz_xfl. gs.
  lazymatch goal with |- ?a = ?b => constr_eq a b; exact (@eq_refl deflate_state a) end.
Qed.

Lemma zhdr_st_eq : forall X, zhdr_st X = zh2_st (zh_st X).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflSafeI6 ()) [] "p%1p%2p%3p'2g0055S10Q10g00?QS11g02moS12Q11g00UgS13f1O1O2i202c'pB0120i212s'pB0121Q10Q11g00e[S14Q11Q13g04c?S15f1f0O2S16O1Q13f1O1O3pB1120pB1121g00?3S17Q11Q13Q15f1g04d\S18g00UJS19g00f5S1:Q11g03AHS1;g03@kS1<Q13f1O1g00XhS1=O2O1g04e<S1>Q1>g03:9S1?Q19g01L\S1@Q1?g00YFS1Ag0122S1Bf1O1g00>US1Cg00;oS1DQ1DQ1Dg00<TS1EO1O1S1FO1S1GO1S1HO2Q1CQ1FO1S1IO2O2Q1HO2Q1?Q1:Q11g03AfS1Jg04eYS1Kg04f6S1Lg01ORS1Mf1O1O2g04gSS1Ng01N5S1Of1O1Q1CQ1DQ1EO1O1S1PO2O2Q1=Q1:Q11Q1NQ1Of1O1Q1CQ1Dg011MS1QQ1EO1O1O1S1RO2Q1CQ1EO1Q1:Q11Q1<Q1Of1O1Q1RO2Q1PQ1CQ1QQ1EO1O1S1Sn0100000020000n0100000020000n0100000020000Q1RO2O2S1Tg04h0S1UO2Q1Tn0100000020101S1VQ1AQ1CQ1QQ1QQ1QQ1QQ1EO1O1O1O1S1WO1S1Xg04iPS1YQ1VQ1XO2O2O2S1ZQ1HO2S1[O2S1\O1S1]Q11Q14Q10g04j0S1^g00I6S1_Q1:Q10Q1;Q1<f0Q1=O2O1Q15Q15Q15Q15Q15Q15f2Q18Q19Q1:Q11Q1;Q1<Q13f2O1Q1=O2S1`O1S1aQ1>Q1>Q1?Q19Q1@Q1?Q1AQ1Bf2O1Q1HO2Q1IO2O2Q1HO2Q1?Q1:Q11Q1JQ1KQ1LQ1Mf2O1O2Q1NQ1Of2O1Q1PO2O2Q1=Q1:Q11Q1NQ1Of2O1Q1RO2Q1CQ1EO1Q1:Q11Q1<Q1Of2O1Q1RO2Q1PQ1Sn0100000020000n0100000020000n0100000020000Q1RO2O2S1bQ1UO2S1cQ1bn0100000020101S1dQ1AQ1XQ1YQ1dQ1XO2O2O2S1eQ1HO2S1fO2S1gg04kOS1hQ1eQ1CQ1QQ1QQ1QQ1WO1O1O1S1iO1S1jO2S1kO2S1lQ18g04KmS1mQ18g01fPS1ng00_cS1oQ1lO1S1pO1S1qQ1CQ1DQ1GO1O1S1rO2O1S1sQ1HO2O2Q1hQ1sQ1jO2O2Q18Q1hQ1qQ1CQ1QQ1QQ1QQ1QQ1QQ1QQ1QQ1QQ1iO1O1O1O1O1O1O1O1O1S1tO2S1uQ1HO2O2Q1hQ1uQ1jO2O2Q1ln0100000020101S1vg04kmS1wQ1oQ1vO1g04mLS1xO2O2g03KAS1yO2Q1^Q1_Q1:Q10Q1aQ15Q15Q15Q15Q15Q15f2Q18Q19Q1:Q11Q1`Q1bQ1cn0100000020101S1zQ1AQ1XQ1YQ1zQ1XO2O2O2S1{Q1HO2S1|O2S1}Q1hQ1{Q1jO2S1~O2S20Q18Q1mQ18Q1nQ1oQ20O1S21O1S22Q1rO2O1S23Q1HO2O2Q1hQ23Q1jO2O2Q18Q1hQ22Q1tO2S24Q1HO2O2Q1hQ24Q1jO2O2Q20n0100000020101S25Q1wQ1oQ25O1Q1xO2O2Q1yO2O3i221zpB0122S26Q17Q11Q13f1O1Q26Q10Q11Q12g04njS27Q1of1O1O2pB0120pB0121Q10Q11Q14Q27Q1oQ16O1Q1of1O1O3pB1120pB1121Q17Q27Q1oQ1gO1S28Q27Q14Q10Q1^Q1_Q1:Q10Q1;Q1<Q13f3O1Q1=O2S29O1S2:Q15Q15Q15Q15Q15Q15f3Q18Q19Q1:Q11Q2:Q1>Q1>Q1?Q19Q1@Q1?Q1AQ1Bf3O1Q1HO2Q1IO2O2Q1HO2Q1?Q1:Q11Q1JQ1KQ1LQ1Mf3O1O2Q1NQ1Of3O1Q1PO2O2Q1=Q1:Q11Q1NQ1Of3O1Q1RO2Q1CQ1EO1Q1:Q11Q1<Q1Of3O1Q1RO2Q1PQ1Sn0100000020000n0100000020000n0100000020000Q1RO2O2S2;Q1UO2S2<Q2;n0100000020101S2=Q1AQ1XQ1YQ2=Q1XO2O2O2S2>Q1HO2O2Q1hQ2>Q1jO2O2S2?Q18Q1mQ18Q1nf0O1Q1rO2O1S2@Q1HO2S2AO2Q1hQ2@Q1jO2S2BO2Q18Q1hQ1nf0O1Q1tO2S2CQ1HO2S2DO2Q1hQ2CQ1jO2S2EO2Q2?n0100000020101S2FQ1wQ1oQ2FO1Q1xO2O2Q1yO2Q1^Q1_Q1:Q10Q2:Q15Q15Q15Q15Q15Q15f3Q18Q19Q1:Q11Q29Q2;Q2<n0100000020101S2GQ1AQ1XQ1YQ2GQ1XO2O2O2S2HQ1HO2O2Q1hQ2HQ1jO2O2S2IQ18Q1mQ18Q1nQ1oQ2IO1O1S2JQ1rO2O1S2KQ1HO2O2Q1hQ2KQ1jO2O2Q18Q1hQ2JQ1tO2S2LQ1HO2O2Q1hQ2LQ1jO2O2Q2In0100000020101S2MQ1wQ1oQ2MO1Q1xO2O2Q1yO2O3i231cpB0123S2NQ17Q27Q1of2O1Q2NQ17Q27Q1oQ1}O1S2OQ27Q14Q10Q1^Q1_Q1:Q10Q2:Q15Q15Q15Q15Q2?Q18Q1mQ18Q1nQ1of3O1O1S2PQ1rO2O1S2QQ1HO2S2RO2Q1hQ2QQ1jO2S2SO2Q18Q1hQ2PQ1tO2S2TQ1HO2S2UO2Q1hQ2TQ1jO2S2VO2Q2?n0100000020101S2WQ1wQ1oQ2WO1Q1xO2O2Q1yO2Q1^Q1_Q1:Q10Q2:Q15Q15Q15Q15Q2IQ2AO2Q2BO2Q2DO2Q2EO2Q2In0100000020101S2XQ1wQ1oQ2XO1Q1xO2O2Q1yO2O3pB0123S2YQ17Q27Q1of2O1Q2YQ1`Q1:Q1:Q14Q10Q1^Q1_Q1:Q10Q1;f0O1Q15Q15Q15Q15Q15Q15f4Q18Q19Q1:Q11Q1;f0O1Q1>Q1>Q1?Q19Q1@Q1?Q1AQ1Bf4O1Q1HO2Q1IO2O2Q1HO2Q1?Q1:Q11Q1JQ1KQ1LQ1Mf4O1O2Q1NQ1Of4O1Q1PO2O2Q1=Q1:Q11Q1NQ1Of4O1Q1RO2Q1CQ1EO1Q1:Q11Q1<Q1Of4O1Q1RO2Q1PQ1Sn0100000020000n0100000020000n0100000020000Q1RO2O2S2ZQ1UO2S2[Q2Zn0100000020101S2\Q1AQ1XQ1YQ2\Q1XO2O2O2S2]Q1HO2O2Q1hQ2]Q1jO2O2S2^Q18Q1mQ18Q1nQ1of4O1O1S2_Q1rO2O1S2`Q1HO2S2aO2Q1hQ2`Q1jO2S2bO2Q18Q1hQ2_Q1tO2S2cQ1HO2S2dO2Q1hQ2cQ1jO2S2eO2Q2^n0100000020101S2fQ1wQ1oQ2fO1Q1xO2O2Q1yO2Q1^Q1_Q1:Q10Q1;f0O1Q15Q15Q15Q15Q15Q15f4Q18Q19Q1:Q11f0Q2ZQ2[n0100000020101S2gQ1AQ1XQ1YQ2gQ1XO2O2O2S2hQ1HO2O2Q1hQ2hQ1jO2O2S2iQ2aO2Q2bO2Q2dO2Q2eO2Q2in0100000020101S2jQ1wQ1oQ2jO1Q1xO2O2Q1yO2O3f0Q12Q10Q1^Q1_Q15Q15f3Q18Q19Q2;Q1AQ1XQ1YQ2;Q1XO2O2O2S2kQ1HO2O2Q1hQ2kQ1jO2O2S2lQ1wQ1oQ2lO1Q1xO2O2Q1yO2O2Q14Q10Q1^Q1_Q1:Q10Q1;g02nIS2mO1Q15Q15Q15Q15Q15Q15f3Q18Q19Q1:Q11Q1;Q2mO1Q2<Q2;n0100000020101S2nQ1AQ1XQ1YQ2nQ1XO2O2O2S2oQ1HO2O2Q1hQ2oQ1jO2O2S2pQ2RO2Q2SO2Q2UO2Q2VO2Q2pn0100000020101S2qQ1wQ1oQ2qO1Q1xO2O2Q1yO2Q1^Q1_Q1:Q10Q1;Q2mO1Q15Q15Q15Q15Q2lQ2RO2Q2SO2Q2UO2Q2VO2Q2ln0100000020101S2rQ1wQ1oQ2rO1Q1xO2O2Q1yO2O3eQ12Q10Q1^Q1_Q15Q15Q15Q15Q15Q15f3Q18Q19Q2<Q1AQ1XQ1YQ2<Q1XO2O2O2S2sQ1HO2O2Q1hQ2sQ1jO2O2S2tQ2RO2Q2SO2Q2UO2Q2VO2S2uQ1wQ1oQ2uO1Q1xO2O2Q1yO2O2Q14Q10Q1^Q1_Q1:Q10Q1;g00h6S2vO1Q15Q15Q15Q15Q15Q15f3Q18Q19Q1:Q11Q1;Q2vO1Q2<Q2;n0100000020101S2wQ1AQ1XQ1YQ2wQ1XO2O2O2S2xQ1HO2O2Q1hQ2xQ1jO2O2S2yQ2RO2Q2SO2Q2UO2Q2VO2Q2yn0100000020101S2zQ1wQ1oQ2zO1Q1xO2O2Q1yO2Q1^Q1_Q1:Q10Q1;Q2vO1Q2uQ2tn0100000020101S2{Q1wQ1oQ2{O1Q1xO2O2Q1yO2O3ei241bn0112401020101pB2124Q2Of0f2Q1|O2O6Q21f0Q1}Q1~O2O6Q28f0f2Q1fO2O6Q1pf0Q1gQ1kO2O6i253GSEpB2125Q1]f0f1Q1[O2O6Q13Q15Q1\Q1hQ1ZQ1jO2S2|O2O1f0Q1\Q2|O2O6pB2125Q14Q10Q1^Q1_Q1:Q10Q1;Q1<Q13g050FS2}f0Q19Q1:Q11Q1;Q1<Q13f0O1Q1=O2S2~O1S30Q1>Q1>Q1?Q19Q1@Q1?Q1AQ1Bf0O1Q1HO2Q1IO2O2Q1HO2Q1?Q1:Q11Q1JQ1KQ1LQ1Mf0O1O2Q1NQ1Of0O1Q1PO2O2Q1=Q1:Q11Q1NQ1Of0O1Q1RO2Q1CQ1EO1Q1:Q11Q1<Q1Of0O1Q1RO2Q1PQ1Sn0100000020000n0100000020000n0100000020000Q1RO2O2S31Q1UO2S32Q31n0100000020101S33Q1AQ1XQ1YQ33Q1XO2O2O2O2S34O1Q1=O2O1Q2}Q2}Q34Q1mQ18Q1nQ1oQ34O1O1S35Q1rO2O1O2Q1hQ35Q1tO2O2Q34n0100000020101S36Q1wQ1oQ36O1Q1xO2O2Q1yO2Q1^Q1_Q1:Q10Q30Q2}Q2}Q2}f0Q19Q1:Q11Q2~Q31Q32n0100000020101S37Q1AQ1XQ1YQ37Q1XO2O2O2O2S38Q1mQ18Q1nQ1oQ38O1O1S39Q1rO2O1O2Q1hQ39Q1tO2O2Q38n0100000020101S3:Q1wQ1oQ3:O1Q1xO2O2Q1yO2O3S3;eQ3;eQ14Q10g051cf0O1g053>g054ff0O1O1O3ei261XpB0126o").
Qed.

Lemma keeps_status : keeps ds_status true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma status_tr_flush_bits : forall s, ds_status (tr_flush_bits s) = ds_status s.
Proof. intros s. unfold tr_flush_bits. apply (k_bi_flush ds_status true true keeps_status eq_refl). Qed.

Lemma status_fp_tail : forall s len, ds_status (fp_tail s len) = ds_status s.
Proof. intros s len. unfold fp_tail. destruct (_ =? 0); gs; reflexivity. Qed.

Lemma status_flush_pending : forall s, ds_status (flush_pending s) = ds_status s.
Proof.
  intros s. rewrite flush_pending_eq. cbv zeta.
  destruct (fp_len (tr_flush_bits s) =? 0); rewrite ?status_fp_tail; apply status_tr_flush_bits.
Qed.

Lemma status_set_status : forall s v, ds_status (set_status s v) = v.
Proof. intros; reflexivity. Qed.
Lemma status_set_last_flush : forall s v, ds_status (set_last_flush s v) = ds_status s.
Proof. intros; reflexivity. Qed.
Lemma pending_set_last_flush : forall s v, ds_pending (set_last_flush s v) = ds_pending s.
Proof. intros; reflexivity. Qed.
Lemma strm_zh2 : forall X, ds_strm (zh2_st X) = cset_adler (ds_strm X) adler32_init.
Proof. intros; reflexivity. Qed.
Lemma status_zh2 : forall X, ds_status (zh2_st X) = BUSY_STATE.
Proof. intros; reflexivity. Qed.
Lemma status_zhdr : forall X, ds_status (zhdr_st X) = BUSY_STATE.
Proof. intros X. rewrite zhdr_st_eq. apply status_zh2. Qed.
Lemma ain_cset_adler : forall c v, cs_avail_in (cset_adler c v) = cs_avail_in c.
Proof. intros [] v; reflexivity. Qed.


Definition RES_gzh (flush : Z) (X : deflate_state) : deflate_state * Z :=
  let s2 := flush_pending (gz_st X) in
  if negb (ds_pending s2 =? 0) then (set_last_flush s2 (-1), Z_OK) else RES_bks flush s2.
Definition RES_dsp (flush : Z) (X : deflate_state) : deflate_state * Z :=
  if ds_status X =? GZIP_STATE then RES_gzh flush X else RES_bks flush X.
Definition RES_zh (flush : Z) (X : deflate_state) : deflate_state * Z :=
  let s2 := flush_pending (zhdr_st X) in
  if negb (ds_pending s2 =? 0) then (set_last_flush s2 (-1), Z_OK) else RES_dsp flush s2.
Definition RES_42 (flush : Z) (X : deflate_state) : deflate_state * Z :=
  if ds_status X =? INIT_STATE then (if ds_wrap X =? 0 then RES_bks flush (set_status X BUSY_STATE) else RES_zh flush X)
  else RES_dsp flush X.

Definition RES_996 (flush : Z) (X : deflate_state) : deflate_state * Z :=
  if (ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0) then err_return X Z_BUF_ERROR else RES_42 flush X.
Definition RES_974 (flush : Z) (X : deflate_state) : deflate_state * Z :=
  let old := ds_last_flush X in
  let s1 := set_last_flush X flush in
  if negb (ds_pending s1 =? 0) then
    (let s2 := flush_pending s1 in
     if cs_avail_out (ds_strm s2) =? 0 then (set_last_flush s2 (-1), Z_OK) else RES_996 flush s2)
  else if (cs_avail_in (ds_strm s1) =? 0) && (RANK flush <=? RANK old) && negb (flush =? Z_FINISH)
       then err_return s1 Z_BUF_ERROR
       else RES_996 flush s1.
Definition RES_entry (flush : Z) (X : deflate_state) : deflate_state * Z :=
  if Z_BLOCK <? flush then (X, Z_STREAM_ERROR)
  else if (ds_status X =? FINISH_STATE) && negb (flush =? Z_FINISH) then err_return X Z_STREAM_ERROR
  else if cs_avail_out (ds_strm X) =? 0 then err_return X Z_BUF_ERROR
  else RES_974 flush X.


Lemma core_996_eq : forall flush s,
  (if (ds_status s =? FINISH_STATE) && negb (cs_avail_in (ds_strm s) =? 0) then err_return s Z_BUF_ERROR
   else
    let s0 := if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then set_status s BUSY_STATE else s in
    let '(s1, r) := if ds_status s0 =? INIT_STATE then deflate_zlib_header s0 else (s0, None) in
    match r with
    | Some rc => (s1, rc)
    | None =>
        let '(s2, r0) := if ds_status s1 =? GZIP_STATE then deflate_gzip_header s1 else (s1, None) in
        match r0 with
        | Some rc => (s2, rc)
        | None =>
            let '(s3, r1) := deflate_blocks s2 flush in
            match r1 with
            | Some rc => (s3, rc)
            | None => if negb (flush =? Z_FINISH) then (s3, Z_OK) else if ds_wrap s3 <=? 0 then (s3, Z_STREAM_END) else deflate_trailer s3
            end
        end
    end) = RES_996 flush s.
Proof.
  intros flush s. unfold RES_996. destruct (_ && negb _); [reflexivity|].
  assert (ED : forall s5,
    (let '(s2, r0) := (if ds_status s5 =? GZIP_STATE then deflate_gzip_header s5 else (s5, None)) in
     match r0 with
     | Some rc => (s2, rc)
     | None => let '(s3, r1) := deflate_blocks s2 flush in
               match r1 with Some rc => (s3, rc)
               | None => if negb (flush =? Z_FINISH) then (s3, Z_OK) else if ds_wrap s3 <=? 0 then (s3, Z_STREAM_END) else deflate_trailer s3 end
     end) = RES_dsp flush s5).
  { intros s5. unfold RES_dsp, RES_gzh, RES_bks, RES_fin. destruct (ds_status s5 =? GZIP_STATE).
    - rewrite deflate_gzip_header_eq, gzhdr_st_eq. cbv zeta. destruct (negb (ds_pending _ =? 0)); [reflexivity|].
      destruct (deflate_blocks _ flush) as [s3 [rc|]]; reflexivity.
    - destruct (deflate_blocks _ flush) as [s3 [rc|]]; reflexivity. }
  unfold RES_42. unfold INIT_STATE, BUSY_STATE in *.
  destruct (Z.eqb_spec (ds_status s) 42) as [S42|S42]; [destruct (Z.eqb_spec (ds_wrap s) 0) as [W0|W0]|]; cbn [andb]; cbv zeta.
  - replace (ds_status (set_status s 113) =? 42) with false by reflexivity.
    transitivity (RES_dsp flush (set_status s 113)); [exact (ED (set_status s 113))|].
    unfold RES_dsp. replace (ds_status (set_status s 113) =? GZIP_STATE) with false by reflexivity. reflexivity.
  - rewrite (proj2 (Z.eqb_eq _ _) S42). unfold RES_zh. rewrite deflate_zlib_header_eq. cbv zeta.
    destruct (negb (ds_pending _ =? 0)); [reflexivity|]. apply ED.
  - rewrite (proj2 (Z.eqb_neq _ _) S42). apply ED.
Qed.

Lemma deflate_core_RES : forall flush X, deflateStateCheck X = false -> 0 <= flush ->
  deflate_core X flush = RES_entry flush X.
Proof.
  intros flush X Hchk Hf0. unfold deflate_core, RES_entry. rewrite Hchk.
  replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
  destruct (Z_BLOCK <? flush); [reflexivity|].
  destruct (_ && negb (flush =? Z_FINISH)); [reflexivity|].
  destruct (cs_avail_out (ds_strm X) =? 0); [reflexivity|].
  unfold RES_974. cbv zeta.
  destruct (negb (ds_pending (set_last_flush X flush) =? 0)).
  - destruct (cs_avail_out _ =? 0); [reflexivity|]. apply core_996_eq.
  - destruct (_ && _ && _); [reflexivity|]. apply core_996_eq.
Qed.





Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation SP := (sp - 96).
Local Notation FPOK := (RefDeflate3.FPOK ds).

Variable SAFEs : deflate_state -> Z -> Prop.
Variable SAFEf : deflate_state -> Z -> Prop.
Variable SAFEw : deflate_state -> Z -> Prop.
Variable FB : deflate_state -> option Z -> Z -> Z -> Prop.
Variable WF : deflate_state -> Prop.
Variable s0 : deflate_state.


Definition RES_abw (X : deflate_state) : deflate_state * Z :=
  if ds_wrap X <=? 0 then (X, Z_STREAM_END) else deflate_trailer X.


Lemma clear_hash_eq : forall X1, ds_hash_size X1 = hs ->
  set_head (set_head X1 (arr_set (ds_head X1) (hs - 1) 0))
           (arr_fill (ds_head (set_head X1 (arr_set (ds_head X1) (hs - 1) 0))) 0 (hs - 1) 0)
  = clear_hash X1.
Proof. intros X1 E. unfold clear_hash, NIL. gs. rewrite E. reflexivity. Qed.

Lemma lookahead_clear_hash : forall s, ds_lookahead (clear_hash s) = ds_lookahead s.
Proof. intros; reflexivity. Qed.
Lemma keeps_lookahead : keeps ds_lookahead true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma lookahead_tsb : forall s buf len last, ds_lookahead (tr_stored_block s buf len last) = ds_lookahead s.
Proof. intros. apply (k_tr_stored_block ds_lookahead true true keeps_lookahead eq_refl). Qed.
Lemma hash_size_tsb : forall s buf len last, ds_hash_size (tr_stored_block s buf len last) = ds_hash_size s.
Proof. intros. apply (k_tr_stored_block ds_hash_size true true keeps_hash_size eq_refl). Qed.





Definition BS_OK (X2 : deflate_state) (b : block_state) : Prop :=
  DOK X2
  /\ (b = block_done -> bdone_ok X2 flush
        /\ (cs_avail_out (ds_strm (flush_pending (bdone_st X2 flush))) <> 0 -> finish_ok WF s0 (flush_pending (bdone_st X2 flush)) flush))
  /\ (b = finish_done -> finish_ok WF s0 X2 flush).






Definition GZ_OK (s5 : deflate_state) : Prop :=
  (ds_status s5 = GZIP_STATE -> hdr_ok WF s0 s5 (gzhdr_st s5) 10)
  /\ let s6 := if Z.eqb (ds_status s5) GZIP_STATE then flush_pending (gzhdr_st s5) else s5 in
     ((ds_status s5 = GZIP_STATE -> ds_pending s6 = 0) ->
      blocks_ok SAFEs SAFEf SAFEw FB WF s0 s6 flush
      /\ (snd (deflate_blocks s6 flush) = None -> finish_ok WF s0 (fst (deflate_blocks s6 flush)) flush)).


Definition ZH_OK (s4 : deflate_state) : Prop :=
  DOK s4
  /\ (ds_status s4 = INIT_STATE -> hdr_ok WF s0 s4 (zhdr_st s4) 6)
  /\ let s5 := if Z.eqb (ds_status s4) INIT_STATE then flush_pending (zhdr_st s4) else s4 in
     ((ds_status s4 = INIT_STATE -> ds_pending s5 = 0) -> GZ_OK s5).





Lemma body_ok_split : forall X,
  body_ok SAFEs SAFEf SAFEw FB WF s0 X flush ->
  DOK X /\ (~ (ds_status X = FINISH_STATE /\ cs_avail_in (ds_strm X) <> 0) -> ZH_OK (st42_st X)).
Proof. intros X (H1 & _ & H3). split; [exact H1 | exact H3]. Qed.


Definition PEND_OK (X : deflate_state) : Prop :=
  let s1 := set_last_flush X flush in
  DOK s1
  /\ (ds_pending s1 <> 0 ->
      fp_ok s1
      /\ let s2 := flush_pending s1 in
         DOK s2
         /\ (cs_avail_out (ds_strm s2) = 0 -> dpost_ok WF s0 (set_last_flush s2 (-1)) Z_OK)
         /\ (cs_avail_out (ds_strm s2) <> 0 -> body_ok SAFEs SAFEf SAFEw FB WF s0 s2 flush))
  /\ (ds_pending s1 = 0 ->
      (rank_err s0 flush -> dpost_ok WF s0 (fst (err_return s1 Z_BUF_ERROR)) Z_BUF_ERROR)
      /\ (~ rank_err s0 flush -> body_ok SAFEs SAFEf SAFEw FB WF s0 s1 flush)).

Lemma st4_lt : forall st, st4 st -> 0 <= st < 2 ^ 31.
Proof. intros st Hs. unfold st4 in Hs. lia. Qed.

End Walk.





Lemma st4_of : forall st, DeflateSafe.st4 st -> RefDeflate1.st4 st.
Proof. intros st H. exact H. Qed.
End RefDeflateW1.

Module RefDeflate8.




From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflFast5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 96).
Local Notation CST := (RefDeflateK.CST ds).

Local Ltac nf := cbn [dfF].

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].


Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.




Local Ltac open_hregs0 HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in
  pose proof HRG as (P8 & P2 & P9).
Local Ltac open_hregs6 HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in let P22 := fresh "P22" in
  pose proof HRG as ((P8 & P2 & P9 & P18) & P22).





Lemma ne_szwrap_mod : forall a s, 0 <= s < 2 ^ 32 -> 0 <= a < 2 ^ 31 -> a <> s -> a <> szwrap 32 s mod 2 ^ 64.
Proof.
  intros a s Hs Ha Hne. destruct (szwrap32_cases s Hs) as [[H1 E]|[H1 E]]; rewrite E.
  - rewrite Z.mod_small by lia. exact Hne.
  - Z.to_euclidean_division_equations; lia.
Qed.


Definition htl (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let c := arr_get (ds_window X) (ds_strstart X) in
  let X0 := set_match_length X 0 in
  let X1 := set_sym_next X0 (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 0)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 (wrap8 c))) in
  let X7 := set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))) in
  set_strstart (set_lookahead X7 (ds_lookahead X - 1)) (ds_strstart X + 1).






Definition hfb_bufp (X : deflate_state) : Z :=
  if ds_block_start X <? 0 then 0 else W + wrap32 (ds_block_start X).
Definition hfb_len (X : deflate_state) : Z := wrap64 (ds_strstart X - ds_block_start X).
Definition h28_st (X : deflate_state) : deflate_state := if flush =? 0 then X else set_insert X 0.





Local Ltac aout_prep X Hao :=
  let SZ := fresh "SZ" in pose proof (szwrap32_cases (cs_avail_out (ds_strm X)) Hao) as SZ.

End Walk.
End RefDeflate8.

Module RefDeflate8F.




From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateG.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 96).
Local Notation CST := (RefDeflateK.CST ds).

Local Ltac nf := cbn [dfF].

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].


Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.




Local Ltac open_hregs0 HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in
  pose proof HRG as (P8 & P2 & P9).

Local Notation FPOK := (RefDeflate3.FPOK ds).


End Walk.
End RefDeflate8F.

Module RefDeflate8W.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateSafe.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateSafe.RefDeflateM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateG.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate8.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate8F.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflateW1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Lemma hf_tally_eq : forall X, hf_tally X = (htl X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  intros X. unfold hf_tally, tr_tally_lit. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc].
  unfold htl. cbv zeta. dsred.
  match goal with |- (?a, ?b) = (?c, ?d) => assert (E1 : a = c); [symmetry; mpeel | rewrite E1; f_equal; f_equal; lia] end.
Qed.

Lemma huff_loop_step : forall n X flush,
  deflate_huff_loop (S n) X flush
  = match snd (hf_body X flush) with
    | LCont => deflate_huff_loop n (fst (hf_body X flush)) flush
    | LBreak => (fst (hf_body X flush), None)
    | LRet bs => (fst (hf_body X flush), Some bs)
    end.
Proof. intros n X flush. cbn [deflate_huff_loop]. rewrite hf_body_eq. destruct (hf_body X flush); reflexivity. Qed.

Lemma flush_block_only_eq : forall s last,
  flush_block_only s last
  = flush_pending (set_block_start (tr_flush_block s (if 0 <=? ds_block_start s then Some (wrap32 (ds_block_start s)) else None)
                                                    (wrap64 (ds_strstart s - ds_block_start s)) last)
                                    (ds_strstart (tr_flush_block s (if 0 <=? ds_block_start s then Some (wrap32 (ds_block_start s)) else None)
                                                    (wrap64 (ds_strstart s - ds_block_start s)) last))).
Proof. intros; reflexivity. Qed.

Lemma flush_block_snd' : forall s last,
  flush_block s last = (flush_block_only s last,
                        if cs_avail_out (ds_strm (flush_block_only s last)) =? 0
                        then Some (if negb (last =? 0) then finish_started else need_more) else None).
Proof. intros s last. unfold flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma strstart_tfb : forall s buf len last, ds_strstart (tr_flush_block s buf len last) = ds_strstart s.
Proof. intros. pose proof (tfb_lz_view s buf len last) as E. unfold lz_view in E. congruence. Qed.
Lemma lookahead_tfb : forall s buf len last, ds_lookahead (tr_flush_block s buf len last) = ds_lookahead s.
Proof. intros. pose proof (tfb_lz_view s buf len last) as E. unfold lz_view in E. congruence. Qed.

Lemma lz_view_flush_pending : forall s,
  (ds_strstart (flush_pending s), ds_lookahead (flush_pending s)) = (ds_strstart s, ds_lookahead s).
Proof.
  intros s. rewrite flush_pending_eq. cbv zeta.
  pose proof (bits_lz_view s) as E1. unfold lz_view in E1.
  destruct (fp_len (tr_flush_bits s) =? 0).
  - congruence.
  - pose proof (fp_tail_view (tr_flush_bits s) (fp_len (tr_flush_bits s))) as E2. congruence.
Qed.
Lemma lookahead_fbo : forall s last, ds_lookahead (flush_block_only s last) = ds_lookahead s.
Proof.
  intros s last. rewrite flush_block_only_eq.
  pose proof (lz_view_flush_pending (set_block_start (tr_flush_block s (if 0 <=? ds_block_start s then Some (wrap32 (ds_block_start s)) else None) (wrap64 (ds_strstart s - ds_block_start s)) last)
                 (ds_strstart (tr_flush_block s (if 0 <=? ds_block_start s then Some (wrap32 (ds_block_start s)) else None) (wrap64 (ds_strstart s - ds_block_start s)) last)))) as E.
  pose proof (lookahead_tfb s (if 0 <=? ds_block_start s then Some (wrap32 (ds_block_start s)) else None) (wrap64 (ds_strstart s - ds_block_start s)) last) as E2.
  assert (E3 : forall t v, ds_lookahead (set_block_start t v) = ds_lookahead t) by (intros; reflexivity).
  rewrite E3, E2 in E. congruence.
Qed.
Lemma strstart_fbo : forall s last, ds_strstart (flush_block_only s last) = ds_strstart s.
Proof.
  intros s last. rewrite flush_block_only_eq.
  pose proof (lz_view_flush_pending (set_block_start (tr_flush_block s (if 0 <=? ds_block_start s then Some (wrap32 (ds_block_start s)) else None) (wrap64 (ds_strstart s - ds_block_start s)) last)
                 (ds_strstart (tr_flush_block s (if 0 <=? ds_block_start s then Some (wrap32 (ds_block_start s)) else None) (wrap64 (ds_strstart s - ds_block_start s)) last)))) as E.
  pose proof (strstart_tfb s (if 0 <=? ds_block_start s then Some (wrap32 (ds_block_start s)) else None) (wrap64 (ds_strstart s - ds_block_start s)) last) as E2.
  assert (E3 : forall t v, ds_strstart (set_block_start t v) = ds_strstart t) by (intros; reflexivity).
  rewrite E3, E2 in E. congruence.
Qed.

Lemma hf_fill_eq : forall s flush,
  hf_fill s flush = if ds_lookahead s =? 0
                    then (if ds_lookahead (fill_window s) =? 0
                          then (if flush =? Z_NO_FLUSH then (fill_window s, Some (LRet need_more)) else (fill_window s, Some LBreak))
                          else (fill_window s, None))
                    else (s, None).
Proof. intros; reflexivity. Qed.





Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation SP := (sp - 96).
Local Notation FPOK := (RefDeflate3.FPOK ds).





Lemma sym_next_set_insert : forall s v, ds_sym_next (set_insert s v) = ds_sym_next s. Proof. intros; reflexivity. Qed.
Lemma strstart_set_insert : forall s v, ds_strstart (set_insert s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma block_start_set_insert : forall s v, ds_block_start (set_insert s v) = ds_block_start s. Proof. intros; reflexivity. Qed.
Lemma hfb_bufp_set_insert : forall X v, hfb_bufp p (set_insert X v) = hfb_bufp p X. Proof. intros; reflexivity. Qed.
Lemma hfb_len_set_insert : forall X v, hfb_len (set_insert X v) = hfb_len X. Proof. intros; reflexivity. Qed.

Lemma deflate_tail_eq : forall s fl,
  deflate_tail s fl
  = if fl =? Z_FINISH then
      (flush_block_only s 1, if cs_avail_out (ds_strm (flush_block_only s 1)) =? 0 then finish_started else finish_done)
    else if negb (ds_sym_next s =? 0) then
      (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then need_more else block_done)
    else (s, block_done).
Proof.
  intros s fl. unfold deflate_tail. rewrite !flush_block_snd'.
  destruct (fl =? Z_FINISH); [destruct (_ =? 0); reflexivity|].
  destruct (negb (ds_sym_next s =? 0)); [destruct (_ =? 0); reflexivity | reflexivity].
Qed.

End Walk.
End RefDeflate8W.

Module RefDeflateP.


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateSafe.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateSafe.RefDeflateM.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflateW1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma snd_err_return : forall s rc, snd (err_return s rc) = rc.
Proof. intros; reflexivity. Qed.

Lemma avail_in_set_last_flush : forall s v, cs_avail_in (ds_strm (set_last_flush s v)) = cs_avail_in (ds_strm s).
Proof. intros; reflexivity. Qed.

Lemma last_flush_set_strm : forall s st, ds_last_flush (set_strm s st) = ds_last_flush s.
Proof. intros; reflexivity. Qed.

Lemma wrap_set_status : forall s v, ds_wrap (set_status s v) = ds_wrap s.
Proof. intros; reflexivity. Qed.

Section Post.
  Variable SAFEs : deflate_state -> Z -> Prop.
Variable SAFEf : deflate_state -> Z -> Prop.
Variable SAFEw : deflate_state -> Z -> Prop.
  Variable FB : deflate_state -> option Z -> Z -> Z -> Prop.
  Variable WF : deflate_state -> Prop.
  Variable s0 : deflate_state.
Variable flush : Z.

  Definition DP (r : deflate_state * Z) : Prop := dpost_ok WF s0 (fst r) (snd r).

  Lemma DP_pair : forall s rc, dpost_ok WF s0 s rc -> DP (s, rc).
  Proof. intros s rc H. exact H. Qed.

  
  Lemma P_fin : forall X, finish_ok WF s0 X flush -> DP (RES_fin flush X).
  Proof.
    intros X (HOK & Hnf & Hend & Htr). unfold RES_fin.
    destruct (Z.eqb_spec flush Z_FINISH) as [F4|F4]; cbn [negb].
    - destruct (Z.leb_spec (ds_wrap X) 0) as [W0|W0].
      + apply DP_pair. exact (Hend F4 W0).
      + destruct (Htr F4 ltac:(lia)) as (_ & _ & _ & _ & _ & T). cbv zeta in T. destruct T as (_ & _ & Wp & Tp).
        rewrite deflate_trailer_eq. cbv zeta.
        generalize dependent Tp. generalize dependent Wp.
        generalize (flush_pending (trailer_st X)) as s2. intros s2 Wp Tp.
        replace (0 <? ds_wrap s2) with true by (symmetry; apply Z.ltb_lt; exact Wp).
        apply DP_pair. rewrite pending_set_wrap. exact Tp.
    - apply DP_pair. exact (Hnf F4).
  Qed.

  
  Lemma P_bks : forall Y,
    blocks_ok SAFEs SAFEf SAFEw FB WF s0 Y flush ->
    (snd (deflate_blocks Y flush) = None -> finish_ok WF s0 (fst (deflate_blocks Y flush)) flush) ->
    DP (RES_bks flush Y).
  Proof.
    intros Y (HOK & HB) HF.
    destruct (Sumbool.sumbool_of_bool (bks_cond flush Y)) as [C|C].
    - destruct (run_compress_func Y flush) as [X1 b] eqn:E.
      rewrite (RES_bks_c flush Y X1 b C E).
      rewrite (deflate_blocks_c flush Y X1 b C E) in HF.
      rewrite bks_cond_eq, C in HB. destruct (HB eq_refl) as (_ & HB2). clear HB.
      change (if block_state_eqb b finish_started || block_state_eqb b finish_done then set_status X1 FINISH_STATE else X1)
        with (bs_st2 X1 b) in HB2.
      generalize dependent HB2. generalize dependent HF. generalize (bs_st2 X1 b) as X2. intros X2 HF (HOK2 & Hnm & Hbd).
      destruct b.
      + apply DP_pair. exact (Hnm eq_refl).
      + destruct (Hbd eq_refl) as (_ & Hz). cbn [RES_bs]. unfold RES_bde.
        cbv zeta in HF.
        generalize dependent Hz. generalize dependent HF. generalize (flush_pending (bdone_st X2 flush)) as s. intros s HF Hz.
        destruct (cs_avail_out (ds_strm s) =? 0).
        * apply DP_pair. exact (Hz eq_refl).
        * apply P_fin. exact (HF eq_refl).
      + apply DP_pair. exact (Hnm eq_refl).
      + cbn [RES_bs]. apply P_fin. exact (HF eq_refl).
    - rewrite (RES_bks_nc flush Y C). apply P_fin.
      rewrite (deflate_blocks_nc flush Y C) in HF. exact (HF eq_refl).
  Qed.

  
  Lemma P_996 : forall X, body_ok SAFEs SAFEf SAFEw FB WF s0 X flush -> DP (RES_996 flush X).
  Proof.
    intros X (HOK & Herr & Hgo). unfold RES_996.
    destruct (Sumbool.sumbool_of_bool ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0))) as [C|C]; rewrite C.
    - apply DP_pair. apply Herr. apply andb_prop in C as [C1 C2]. apply Z.eqb_eq in C1.
      split; [exact C1|]. intros E. rewrite E in C2. discriminate C2.
    - assert (NC : ~ (ds_status X = FINISH_STATE /\ cs_avail_in (ds_strm X) <> 0)).
      { intros [E1 E2]. rewrite (proj2 (Z.eqb_eq _ _) E1) in C. cbn [andb] in C.
        destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0); [exact (E2 ltac:(assumption)) | discriminate C]. }
      specialize (Hgo NC). clear Herr NC C. cbv zeta in Hgo. destruct Hgo as (HOK4 & Hzh & Hrest).
      unfold RES_42.
      
      assert (DSP : forall Y,
        (ds_status Y = GZIP_STATE -> hdr_ok WF s0 Y (gzhdr_st Y) 10) /\
        (let s6 := if ds_status Y =? GZIP_STATE then flush_pending (gzhdr_st Y) else Y in
         (ds_status Y = GZIP_STATE -> ds_pending s6 = 0) ->
         blocks_ok SAFEs SAFEf SAFEw FB WF s0 s6 flush /\
         (snd (deflate_blocks s6 flush) = None -> finish_ok WF s0 (fst (deflate_blocks s6 flush)) flush)) ->
        DP (RES_dsp flush Y)).
      { intros Y (Hgz & Hrest2). unfold RES_dsp.
        destruct (Z.eqb_spec (ds_status Y) GZIP_STATE) as [S57|S57]; cbn [andb negb] in Hrest2 |- *.
        - pose proof (Hgz S57) as (_ & _ & _ & _ & Hh2). cbv zeta in Hh2. destruct Hh2 as (_ & _ & Hpend2).
          unfold RES_gzh. rewrite <- gzhdr_st_eq.
          generalize dependent Hrest2. generalize dependent Hpend2.
          generalize (flush_pending (gzhdr_st Y)) as s6. intros s6 Hpend2 Hrest2.
          destruct (Z.eqb_spec (ds_pending s6) 0) as [Q0|Q0]; cbn [negb].
          + destruct (Hrest2 (fun _ => Q0)) as (HB & HF). exact (P_bks _ HB HF).
          + apply DP_pair. exact (Hpend2 Q0).
        - destruct (Hrest2 ltac:(intros E; exfalso; exact (S57 E))) as (HB & HF). exact (P_bks _ HB HF). }
      destruct (Z.eqb_spec (ds_status X) INIT_STATE) as [S42|S42].
      + destruct (Z.eqb_spec (ds_wrap X) 0) as [W0|W0]; cbn [andb] in HOK4, Hzh, Hrest |- *.
        * 
          assert (S4 : ds_status (set_status X BUSY_STATE) =? INIT_STATE = false) by reflexivity.
          rewrite S4 in Hrest. cbn [andb] in Hrest.
          specialize (Hrest ltac:(intros E; discriminate E)).
          change (DP (RES_dsp flush (set_status X BUSY_STATE))). exact (DSP _ Hrest).
        * 
          rewrite (proj2 (Z.eqb_eq _ _) S42) in Hrest. cbn [andb] in Hrest.
          pose proof (Hzh S42) as (_ & _ & _ & _ & Hh). cbv zeta in Hh. destruct Hh as (_ & _ & Hpend).
          unfold RES_zh.
          generalize dependent Hrest. generalize dependent Hpend.
          generalize (flush_pending (zhdr_st X)) as s5. intros s5 Hpend Hrest.
          destruct (Z.eqb_spec (ds_pending s5) 0) as [P0|P0]; cbn [negb].
          -- exact (DSP _ (Hrest (fun _ => P0))).
          -- apply DP_pair. exact (Hpend P0).
      + 
        cbn [andb] in HOK4, Hzh, Hrest |- *.
        rewrite (proj2 (Z.eqb_neq _ _) S42) in Hrest. cbn [andb] in Hrest.
        exact (DSP _ (Hrest ltac:(intros E; exfalso; exact (S42 E)))).
  Qed.

  
  Lemma P_974 : PEND_OK flush SAFEs SAFEf SAFEw FB WF s0 s0 -> DP (RES_974 flush s0).
  Proof.
    intros (HOK1 & Hp & Hnp). unfold RES_974. cbv zeta.
    destruct (Z.eqb_spec (ds_pending (set_last_flush s0 flush)) 0) as [P0|P0]; cbn [negb].
    - destruct (Hnp P0) as (Hre & Hgo). rewrite avail_in_set_last_flush.
      destruct (Sumbool.sumbool_of_bool ((cs_avail_in (ds_strm s0) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH))) as [C|C]; rewrite C.
      + apply DP_pair. apply Hre.
        apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2].
        split; [apply Z.eqb_eq; exact C1|]. split; [apply Z.leb_le; exact C2|].
        intros E. rewrite E in C3. discriminate C3.
      + apply P_996. apply Hgo. intros (R1 & R2 & R3).
        rewrite (proj2 (Z.eqb_eq _ _) R1), (proj2 (Z.leb_le _ _) R2), (proj2 (Z.eqb_neq _ _) R3) in C. discriminate C.
    - destruct (Hp P0) as (_ & Hgo). cbv zeta in Hgo. destruct Hgo as (_ & Hz & Hnz).
      generalize dependent Hnz. generalize dependent Hz. generalize (flush_pending (set_last_flush s0 flush)) as s2. intros s2 Hz Hnz.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s2)) 0) as [A0|A0].
      + apply DP_pair. exact (Hz A0).
      + apply P_996. exact (Hnz A0).
  Qed.
End Post.


Theorem deflate_safe_post :
  forall SAFEs SAFEf SAFEw FB WF ds zc flush,
    0 <= flush ->
    deflate_safe SAFEs SAFEf SAFEw FB WF ds zc flush ->
    let s0 := set_strm ds (cstrm_of_call zc) in
    dpost_ok WF s0 (fst (deflate_core s0 flush)) (snd (deflate_core s0 flush)).
Proof.
  intros SAFEs SAFEf SAFEw FB WF ds zc flush Hf0 HS. cbv zeta.
  generalize dependent HS. unfold deflate_safe. generalize (set_strm ds (cstrm_of_call zc)) as s0.
  intros s0 (HOK & Hchk & Hlf & E1 & E2 & E3 & HP).
  change (DP WF s0 (deflate_core s0 flush)).
  rewrite (deflate_core_RES flush s0 Hchk Hf0). unfold RES_entry.
  destruct (Z.ltb_spec Z_BLOCK flush) as [F5|F5].
  - apply DP_pair. exact E1.
  - destruct (Sumbool.sumbool_of_bool ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH))) as [C|C]; rewrite C.
    + apply DP_pair. exact E2.
    + destruct (Z.eqb_spec (cs_avail_out (ds_strm s0)) 0) as [A0|A0].
      * apply DP_pair. exact E3.
      * apply (P_974 SAFEs SAFEf SAFEw FB). apply HP; [unfold Z_BLOCK in F5; lia | | exact A0].
        intros [S1 S2]. rewrite (proj2 (Z.eqb_eq _ _) S1), (proj2 (Z.eqb_neq _ _) S2) in C. discriminate C.
Qed.
End RefDeflateP.

Module RefDeflate_run.


From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemFill.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateDict_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflFast7.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSlow6.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflSlow7.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored9.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateInitLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateK.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateG.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflateW1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate8W.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflateP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma deflate_m_eq : forall ds zc flush Xf rc,
  deflate_core (set_strm ds (cstrm_of_call zc)) flush = (Xf, rc) ->
  deflate_m ds zc flush = (Xf, zret_of_cs (ds_strm Xf) rc).
Proof. intros ds zc flush Xf rc E. unfold deflate_m. cbv zeta. rewrite E. reflexivity. Qed.

Lemma zlength_cs_output : forall st, zlength (cs_output st) = Z.of_nat (length (cs_out_rev st)).
Proof. intros st. unfold zlength, cs_output. rewrite List.rev_append_rev, app_nil_r, length_rev. reflexivity. Qed.

Lemma znth_nth0 : forall (l : list Z) i, 0 <= i -> ZIface.znth 0 l i = nth (Z.to_nat i) l 0.
Proof. intros l i Hi. unfold ZIface.znth. replace (i <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. Qed.

Lemma length_nil_Z : Z.of_nat (@length Z []) = 0.
Proof. reflexivity. Qed.


Definition SAFE_SPEC : Prop :=
  forall ds zc flush, dreach ds -> dwf ds -> dcall_wf zc -> 0 <= flush < 16 ->
    deflate_safe stored_safe fast_safe slow_safe fb_safe dwf ds zc flush.

Section Proofs.
  Hypothesis HSAFE : SAFE_SPEC.

  Section Call.
  Variable sp : Z.
Variable strm : Z.
Variable pin : Z.
Variable pout : Z.
Variable S : Z.
Variable ds : deflate_state.
Variable zc : ZCall.
Variable flush : Z.
Variable ra : Z.
  Hypothesis Hzok : zstrm_ok (zc_strm zc).
  Hypothesis Haout : 0 <= zc_avail_out zc < 2 ^ 32.
  Hypothesis Hilen : zlength (zc_input zc) < 2 ^ 32.
  Hypothesis Hinok : bytes_ok (zc_input zc).
  Hypothesis Hio : pin + zlength (zc_input zc) <= pout \/ pout + zc_avail_out zc <= pin.
  Hypothesis Hsi : strm + ZS_SIZE <= pin \/ pin + zlength (zc_input zc) <= strm.
  Hypothesis Hso : strm + ZS_SIZE <= pout \/ pout + zc_avail_out zc <= strm.
  Hypothesis Hfl : 0 <= flush < 16.
  Local Notation ws := (ds_w_size ds).
  Local Notation hs := (ds_hash_size ds).
  Local Notation lbs := (ds_lit_bufsize ds).
  Local Notation ILEN := (zlength (zc_input zc)).
  Local Notation AOUT := (zc_avail_out zc).
  
  Definition dsw : deflate_state := set_strm ds (cstrm_of_call zc).

  
  Section WithMsg.
  Variable vmsg : Z.
Variable vres : Z.

  Definition zp : zs_ptrs := ZSP pin pout pc_zalloc pc_zfree 0 vres (fun _ => vmsg).

  End WithMsg.
  End Call.
End Proofs.





Section Api.
  Hypothesis HSAFE : SAFE_SPEC.
End Api.
End RefDeflate_run.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflate_run.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Lemma FB_CALL_ok : FB_CALL.
Proof. exact (FB_CALL_intro overlay_core_proof). Qed.


Theorem dreach_DD : forall s, dreach s -> DD s.
Proof.
  intros s Hr.
  induction Hr as [zc level method wb memlevel strategy chs s zr HML5 H | s zc flush s' zr Hr IH Hzc Hfl E | s zc dict s' zr Hr IH Hz Hb Hl E].
  - exact (dinit_DD zc level method wb memlevel strategy HML5 chs s zr H).
  - pose proof (deflate_m_DD _ _ _ _ stored_bf_spec (huff_bf_spec FB_CALL_ok) (rle_bf_spec FB_CALL_ok) (fast_bf_spec FB_CALL_ok) (slow_bf_spec FB_CALL_ok)
                  s zc flush IH Hzc Hfl) as D.
    rewrite E in D. exact D.
  - pose proof (setdict_DD s zc dict IH Hz Hb Hl) as D. rewrite E in D. exact D.
Qed.

Theorem deflate_safe_proof : SAFE_SPEC.
Proof.
  intros ds zc flush Hr Hw Hzc Hfl.
  apply (deflate_safe_DD _ _ _ _ stored_bf_spec (huff_bf_spec FB_CALL_ok) (rle_bf_spec FB_CALL_ok) (fast_bf_spec FB_CALL_ok) (slow_bf_spec FB_CALL_ok));
    [| exact Hzc | exact Hfl].
  exact (dreach_DD ds Hr).
Qed.
