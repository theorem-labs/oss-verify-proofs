(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflateDict_run.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefAdler_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefCrc32_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateInitLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateKZ.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateKZ.RefDeflateEnd1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateKZ.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateKZ.RefDeflateDict1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateKZ.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateKZ.RefDeflateDict2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateSafe.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateSafe.RefDeflateDictM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflateDict_run () := "I47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z3subK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7Deflate=setdict_innerC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1ZBRefDeflateDict_run?RefDeflateDict34Loop5il_s3C56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes4prod01I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflateRel3dwf00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM3SDKI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5fw_wf00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_sizeC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9MIN_MATCHI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z03K47Corelib7Numbers7BinNums8positive02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel6wf_wsrC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM5sdputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCset_match_availableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState@set_match_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_prev_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=set_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cset_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cset_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=cset_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7DeflateAdeflateStateCheckK47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic3notI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5ZProg3blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_window_blkK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_prev_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_head_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateBds_pending_buf_blkK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_bitsC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_hash_shiftC56Stdlib6ZArith6BinInt1Z3divC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCds_pending_buf_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9TreeModel9tree_lensC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_gzheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_methodC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface:Z_DEFLATEDC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7Z_FIXEDC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_ins_hC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_statusC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_last_flushC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_adlerK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflateRel3dwf01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_gzindexC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_match_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_prev_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateBds_match_availableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_prev_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCds_max_chain_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateAds_max_lazy_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_good_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_nice_matchC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_bl_tree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_l_max_codeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_d_max_codeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_bl_max_codeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bl_countC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_heap_maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_depthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_self_blkC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init9Datatypes3fstI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface4ZRet00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:zret_of_csC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface4Z_OKC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM6sd_fin".

Module RefDeflateDict3.



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemFill.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefFillWin4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefFillWin4.RefFillWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFillWin4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateKZ.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateKZ.RefDeflateDict2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateSafe.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateSafe.RefDeflateDictM.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Loop.
Variable S : Z.
Variable sp : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ws : Z.
Variable hs : Z.
Variable INP : arr.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation strm := (p_strm p).
Local Notation DIN := (zp_in zp).
Local Notation n := (arr_len INP).
Hypothesis Lsp : 176 <= sp /\ sp + 80 <= 2 ^ 63.
Hypothesis LS : 0 < S /\ S + 5952 <= 2 ^ 63.
Hypothesis LW : 0 < W /\ W + 2 * ws <= 2 ^ 63.
Hypothesis LPV : 0 < PV /\ PV + 2 * ws <= 2 ^ 63.
Hypothesis LHD : 0 < HD /\ HD + 2 * hs <= 2 ^ 63.
Hypothesis Lstrm : 0 < strm /\ strm + 112 <= 2 ^ 63.
Hypothesis LIN : 0 < DIN /\ DIN + n < 2 ^ 63.
Hypothesis Lws : 256 <= ws <= 32768.
Hypothesis Lhs : 256 <= hs <= 65536.
Hypothesis Ln : 0 <= n <= ws.
Hypothesis AP : apart_all [(sp - 176, 176); (S, 5952); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (strm, 112); (DIN, n)].


Definition FP : franges :=
  [(sp - 176, 176); (S, 212); (S + 5888, 64); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (strm, 24); (strm + 96, 8)].

Hypothesis FP_rod : forall x, in_franges FP x -> ~ (0x2f550 <= x < 0x2f9d0 + 4096).


Definition KC (t : deflate_state) : Prop :=
  ds_w_size t = ws /\ ds_hash_size t = hs /\ cs_input (ds_strm t) = INP /\ ds_wrap t = 0.


Local Ltac apart i j :=
  let H := fresh "AP" in
  pose proof (apart_get _ i j (0, 0) AP ltac:(lia) ltac:(cbn; lia)) as H;
  cbn [nth] in H; unfold apart in H; cbn [fst snd] in H.

Lemma in_LF_FP : forall t x, KC t -> in_franges (LF S sp p t) x -> in_franges FP x.
Proof.
  intros t x (Kws & Khs & _ & _) Hx. unfold LF in Hx. rewrite Kws, Khs in Hx. unfold FP. cbn [in_franges] in *. lia.
Qed.





Lemma update_hash_mod32 : forall s h h' c, 0 <= ds_hash_shift s ->
  h mod 2 ^ 32 = h' mod 2 ^ 32 -> update_hash s h c = update_hash s h' c.
Proof.
  intros s h h' c Hsh E. unfold update_hash. f_equal. f_equal.
  rewrite !wrap32_mod, !Z.shiftl_mul_pow2 by lia.
  rewrite <- (Z.mul_mod_idemp_l h), <- (Z.mul_mod_idemp_l h') by lia. rewrite E. reflexivity.
Qed.


Definition il_h (t : deflate_state) (str : Z) : Z :=
  update_hash t (ds_ins_h t) (arr_get (ds_window t) (str + (MIN_MATCH - 1))).
Definition il_s1 (t : deflate_state) (str : Z) : deflate_state := set_ins_h t (il_h t str).
Definition il_s2 (t : deflate_state) (str : Z) : deflate_state :=
  set_prev (il_s1 t str) (arr_set (ds_prev (il_s1 t str)) (Z.land str (ds_w_mask (il_s1 t str))) (arr_get (ds_head (il_s1 t str)) (il_h t str))).
Definition il_s3 (t : deflate_state) (str : Z) : deflate_state :=
  set_head (il_s2 t str) (arr_set (ds_head (il_s2 t str)) (il_h t str) (wrap16 str)).

Lemma setdict_inner_S : forall k t str m,
  setdict_inner (Datatypes.S k) t str m =
  (if negb (m - 1 =? 0) then setdict_inner k (il_s3 t str) (str + 1) (m - 1) else (il_s3 t str, str + 1)).
Proof. ltac2:(KReplay.run1 (kr_t_RefDeflateDict_run ()) [] "p%1p'2g0000g000OS10g0023S11Q11g002Qg002kQ10Q11O2S12g003KQ12g003kg004Ig004ff0g005CS13g005aS14O1O2S15g006FO2O1g006df3g008Af2f1O2S16g00:6f1Q13Q14O1O2S17Q15O4g00:SQ10Q11Q16Q17O4n0100000020000O2i201mpB0120i213strpB0121i221tpB0122i231kpB0123o").
Qed.


Definition fuel_ok (f : nat) (t : deflate_state) : Prop :=
  AI t + 1 + (if MIN_MATCH <=? ds_lookahead t then 1 else 0) <= Z.of_nat f.

Lemma sdput3_strm : forall t u, ds_strm (sdput3 t u) = ds_strm t.
Proof. intros. reflexivity. Qed.
Lemma sdput3_lookahead : forall t u, ds_lookahead (sdput3 t u) = ds_lookahead t.
Proof. intros. reflexivity. Qed.
Lemma sdput3_insert : forall t u, ds_insert (sdput3 t u) = ds_insert t.
Proof. intros. reflexivity. Qed.






Definition sd_fin7 (t : deflate_state) (wrap : Z) : deflate_state :=
  set_wrap (set_match_available (set_match_length (set_prev_length (set_lookahead (set_insert (set_block_start
    (set_strstart t (ds_strstart t + ds_lookahead t)) (ds_strstart t + ds_lookahead t)) (ds_lookahead t)) 0)
    (MIN_MATCH - 1)) (MIN_MATCH - 1)) 0) wrap.
End Loop.
End RefDeflateDict3.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflateDict_run.RefDeflateDict3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma znth_zskipn : forall (l : list Z) k i, 0 <= k -> 0 <= i -> ZIface.znth 0 (zskipn k l) i = ZIface.znth 0 l (i + k).
Proof.
  intros l k i Hk Hi. unfold ZIface.znth, zskipn.
  replace (i <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (i + k <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite nth_skipn. f_equal. lia.
Qed.

Lemma zlength_zskipn : forall (l : list Z) k, 0 <= k <= zlength l -> zlength (zskipn k l) = zlength l - k.
Proof. intros l k Hk. unfold zlength, zskipn in *. rewrite length_skipn. lia. Qed.

Lemma arr_get_of_list : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = ZIface.znth 0 l i.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb, arr_make. rewrite arr_len_init.
  replace ((0 <=? i) && (i <? 0 + zlength l) && ((0 <=? i) && (i <? zlength l))) with true
    by (symmetry; rewrite !andb_true_iff; rewrite !Z.leb_le, !Z.ltb_lt; lia).
  unfold ZIface.znth. rewrite (proj2 (Z.ltb_ge i 0)) by lia. rewrite Z.sub_0_r. reflexivity.
Qed.

Lemma bytes_ok_znth : forall l i, bytes_ok l -> 0 <= ZIface.znth 0 l i < 256.
Proof.
  intros l i H. unfold ZIface.znth. destruct (i <? 0); [lia|].
  unfold bytes_ok in H. rewrite Forall_forall in H.
  destruct (nth_in_or_default (Z.to_nat i) l 0) as [Hin| ->]; [exact (H _ Hin) | lia].
Qed.


Lemma dwf_set_strm : forall s st, dwf s -> dwf (set_strm s st).
Proof. intros s st H. destruct H; constructor; assumption. Qed.

Lemma dwf_fin : forall ds t wrap saved,
  dwf ds -> SDK ds t -> fw_wf (ds_w_size ds) (ds_hash_size ds) t -> ds_lookahead t < MIN_MATCH -> - 2 <= wrap <= 2 ->
  dwf (fst (sd_fin wrap saved t)).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflateDict_run ()) [] "p%1p%2p%3p%4p%5p'2p'3g000OS10Q10g0023S11g00;3g00<OS12f3O1g00=jf4f3O2g00?QS13g00@mS14f5O1g00BKS15f5O1f4O3g00ClS16g00DHS17f5O1g00EiS18O2g00GGS19g00GbS1:g00H>g00H\S1;g005aS1<O1O1S1=f5O2Q1:f5g005CS1>Q1;Q1<O1O1S1?O2S1@O2g00IAQ14f8O1Q15f8O1f7f2O4Q19Q1:Q1>Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1<O1O1S1AO1S1BO1S1CO1S1DO1S1EO1O1S1FO1S1GO1S1HQ14f8O1O2Q1:Q14f8O1Q1>Q1;Q1;Q1;Q1;Q1;Q1;Q1GO1O1O1O1O1O1S1IO1S1JO2O2g00J\Q10g00K:S1Kf9f8O2Q10Q12g00LcS1Lg00N@S1Mg00O]S1Ng00QES1Og00RjS1Pg00TNS1Qg00V0S1Rg00WOS1Sg00Y3S1Tf0g00:6S1Ug00ZTS1Vf0O1Q17f0O1O2O2S1WQ1VQ1WO1O2S1XQ17Q1XO1O2g006FS1YO2g004fS1ZQ18Q1>Q1<O1O2S1[O2Q1[O2Q1YO2S1\g00\4S1]g00]SS1^g00_4S1_g00`VS1`Q1\O1g00b2S1af7O1O2g00cRS1bf7O1O2g00e1S1cf7O1O2O2f8O2O1i201tpB0120Q12f9Q12Q1LQ1MQ1NQ1OQ1PQ1QQ1RQ1SQ1TQ1Kf:f9O2S1dQ1UQ1VQ1dO1Q17Q1dO1O2O2S1eQ1VQ1eO1O2S1fQ17Q1fO1O2Q1YO2Q1[O2Q1[O2Q1YO2S1gQ1]Q1^Q1_Q1`Q1gO1Q1af7O1O2Q1bf7O1O2Q1cf7O1O2O2f8O2O1f5g00fNS1hg003KS1ig00fhS1jfbO1g00hIS1kO3g00hiS1lQ1hg00iBS1mg00idS1nO1g00k5S1ofcO1g00lWS1pQ1nO1O3O1Q1lQ1hQ1mQ1nO1g00m9S1qfdO1Q1pQ1nO1O3O1Q1lQ1hQ1mQ1nO1g00nYS1rfeO1Q1pQ1nO1O3O1Q1lQ1hQ1mQ1nO1g0109S1sffO1Q1pQ1nO1O3O1Q19Q1:Q1>g011`S1tQ1AO1O1S1ug012ES1vfgO1O2Q1:Q1vfgO1Q1>Q1tQ1tQ1tQ1<O1O1S1wO1O1S1xO2O2Q1hQ11Q14fhO1g013cS1yQ1?Q1vfhO1O2O3Q1hQ11g014@S1zfiO1Q1ZQ14fiO1Q1>Q1<O1O2O3Q1hQ11g015^S1{fjO1g017AS1|Q1?Q14fjO1O2O3Q19Q1:Q1>Q1;Q1;Q1tQ1<O1O1O1S1}O1S1~g017^S20fkO1O2Q1:Q20fkO1Q1>Q1CO1S21O2O2Q1hQ11Q15flO1Q1yQ1?Q20flO1O2O3Q1hQ11g019?S22fmO1Q1ZQ15fmO1Q1>Q1<O1O2O3Q1hQ11g01:`S23fnO1g01<BS24Q1ZQ1UQ20fnO1Q18O2Q1>Q1<O1O2Q18O2O3Q1hQ11g01<_S25foO1Q1yQ1?Q1ZQ20foO1Q1>Q1<O1O2O2O3Q1hQ11g01>BS26fpO1Q1|Q25fpO1Q1>Q1AO1S27O2O3Q1hQ11g01?jS28fqO1Q1|Q1ZQ25fqO1Q1>Q1<O1O2Q1>Q1tQ1<O1O1S29O2O3Q1hQ11g01AIS2:Q11g01B_S2;frO1O2Q1|Q1?Q14frO1O2O3Q1hQ11Q2:Q11g01D=S2<fsO1O2Q14fsO1O3Q1hQ11Q2:Q11g01EYS2=ftO1O2Q15ftO1O3Q1hQ11Q2:Q11g01G5S2>fuO1O2Q1|Q25fuO1Q27O2O3g01HXS2?fvO1Q1hQ11g01J3S2@fwO1Q1YO3Q1hQ11g01KQS2AfxO1g01LoS2BO3Q19Q1:Q1Yg01NHS2CfyO1O2Q1:Q2CfyO1Q1uO2O2Q19Q1:Q1Yg01OeS2DfzO1O2Q1:Q2DfzO1g01QES2EO2O2Q19Q1:Q1=g01R[S2Ff{O1O2Q1:Q2Ff{O1Q1?O2O2Q19Q1:Q1YQ1Vf|O1O2Q16Q1Vf|O1Q1yQ1?Q1>Q1DO1S2GO2S2HO2O2Q19Q1:Q1Yg01T7S2If}O1O2Q1:Q2If}O1Q1Vf}O1O2O2Q1:Q1YQ17f~O1O2Q1:Q1UQ1Vp+01@O1Q17p+01@O1O2Q1|Q1?Q14p+01@O1O2O2Q19Q1:Q1Yg01UUS2Jp+01AO1O2Q16Q2Jp+01AO1Q2HO2O2Q19Q1:Q1Yg01W8S2Kp+01BO1O2Q16Q2Kp+01BO1Q2HO2O2Q19Q1:Q1Yg01XUS2Lp+01CO1O2Q16Q2Lp+01CO1Q1yQ1?Q1>Q1EO1S2MO2S2NO2O2Q11Q19Q1:Q1Yf0O2S2OQ16f0Q1|Q1?Q14p+01EO1O2O2O2Q19Q1:Q1Yg01Z7S2PQ11Q2;p+01FO1f1O3S2QO2Q16Q2QQ1>Q1FO1S2RO2O2pB1000i211ipB1121Q11Q19Q2OQ16f0Q14p+01FO1O2O2Q19Q1:Q1YQ2PQ11Q2<p+01GO1f1O3S2SO2Q16Q2SQ1>Q1;Q1IO1O1S2TO2O2pB1000pB1121Q11Q19Q2OQ16f0Q15p+01GO1O2O2Q19Q1:Q1YQ2PQ11Q2=p+01HO1f1O3S2UO2Q16Q2UQ2TO2O2pB1000pB1121Q11Q19Q2OQ16f0Q1|Q25p+01HO1Q27O2O2O2Q19Q1:Q1YQ2PQ11Q2>p+01IO1f1O3S2VO2Q16Q2VQ2RO2O2pB1000pB1121g01[MS2WQ1hQ11g01[gS2Xp+01HO1Q1>Q1;Q1tQ1;Q1tQ1;Q1<O1O1S2YO1S2ZO1O1O1S2[O3Q2WQ1hQ11Q2Xp+01HO1Q1>Q1tQ1;Q1;Q1wO1S2\O1S2]O1O1S2^O3Q2WQ1hQ11Q2Xp+01HO1Q1>Q1tQ1;Q2]O1O1O1S2_O3Q1hQ11Q2Xp+01HO1Q1>Q1;Q1tQ1;Q1tQ1tQ1;Q2ZO1O1O1O1O1O1O1S2`O3O2O2O2Q19Q1:Q1=g01]ES2ap+01IO1O2Q1:Q2ap+01IO1Q1>Q2YO1S2bO2O2Q19Q1:Q1Yg01^gS2cp+01JO1O2Q19Q1:Q1Yg01`JS2dp+01JO1O2Q1:Q1UQ2cp+01JO1Q2dp+01JO1O2Q1|Q25p+01JO1Q27O2O2O2O2Q19Q19Q1:Q1Yg01aiS2ep+01KO1O2Q1:Q2ep+01KO1Q21O2O2Q19Q1:Q1Yg01cIS2fp+01KO1O2Q16Q2fp+01KO1Q1yQ1?Q21O2S2gO2O2O2Q13Q14p+01LO1Q15p+01LO1p+01KQ12Q1LQ1MQ1NQ1OQ1PQ1QQ1RQ1SQ1TQ1Kp+01Mp+01LO2S2hQ1UQ1VQ2hO1Q17Q2hO1O2O2S2iQ1VQ2iO1O2S2jQ17Q2jO1O2Q1YO2Q1[O2Q1[O2Q1YO2S2kQ1]Q1^Q1_Q1`Q2kO1Q1ap+01JO1O2Q1bp+01JO1O2Q1cp+01JO1O2O2p+01KO2O1p+01FQ1hQ11Q14p+01gO1Q14p+01hO1O3Q19Q1:Q1HQ14p+01iO1O2Q1:Q14p+01iO1Q1JO2O2Q1hQ11Q2:Q11Q2;p+01iO1O2Q1|Q1?Q14p+01jO1O2O3Q1hQ11Q1{p+01jO1Q1|Q1?Q14p+01kO1O2O3Q1hQ11Q2:Q11Q2<p+01kO1O2Q14p+01lO1O3Q1hQ11Q1zp+01lO1Q1ZQ14p+01mO1Q1>Q1<O1O2O3Q1hQ11Q15p+01mO1Q15p+01nO1O3Q19Q1:Q1>Q1<O1Q15p+01oO1O2Q1:Q15p+01oO1Q2TO2O2Q1hQ11Q2:Q11Q2=p+01oO1O2Q15p+020O1O3Q1hQ11Q22p+020O1Q1ZQ15p+021O1Q1>Q1<O1O2O3Q19Q1:Q1YQ23p+021O1O2Q16Q23p+021O1Q2GO2O2Q19Q1:Q1YQ2Ip+022O1O2Q1:Q2Ip+022O1Q1Vp+022O1O2O2Q1:Q1YQ17p+023O1O2Q1:Q1UQ1Vp+024O1Q17p+024O1O2Q1|Q1?Q14p+025O1O2O2Q19Q1:Q1YQ2Jp+025O1O2Q16Q2Jp+025O1Q2HO2O2Q19Q1:Q1YQ2Kp+026O1O2Q16Q2Kp+026O1Q2HO2O2Q19Q1:Q1YQ2Lp+027O1O2Q16Q2Lp+027O1Q2NO2O2Q1:Q1YQ1bQ1`p+028O1O1O2Q19Q1:Q1YQ1aQ1`p+029O1O1S2lO2Q16Q2lQ2HO2O2Q1:Q1UQ1bQ1`p+02:O1O1Q1aQ1`p+02:O1O1O2Q2:Q11Q1cQ1`p+02:O1O1O2O2Q19Q1:Q1Yg01dgQ1`p+02;O1O1S2mO2Q16Q2mQ2NO2O2Q19Q1:Q1YQ2Fp+02<O1O2Q1:Q2Fp+02<O1Q1?O2O2Q1hQ11Q2Fp+02=O1Q1>Q1<O1O3Q19Q1:Q1Yg01fGS2nQ1`p+02>O1O1S2oO2Q16Q2oQ2NO2O2pB1000Q1hQ11Q2Fp+02>O1Q1?O3Q19Q1:Q1YQ2nQ1`p+02?O1O1S2pO2Q16Q2pQ2NO2O2pB1000Q11Q19Q2OQ16f0Q1|Q1?Q14p+02AO1O2O2O2Q19Q1:Q1YQ2PQ11Q2;p+02AO1f1O3S2qO2Q16Q2qQ2RO2O2pB1000pB1121Q11Q19Q2OQ16f0Q14p+02BO1O2O2Q19Q1:Q1YQ2PQ11Q2<p+02BO1f1O3S2rO2Q16Q2rQ2TO2O2pB1000pB1121Q11Q19Q2OQ16f0Q15p+02CO1O2O2Q19Q1:Q1YQ2PQ11Q2=p+02CO1f1O3S2sO2Q16Q2sQ2TO2O2pB1000pB1121Q11Q19Q2OQ16f0Q2:Q11Q1cQ1`p+02CO1O1O2O2O2Q19Q1:Q1YQ2PQ11Q1cQ1`p+02DO1O1f1O3S2tO2Q16Q2tQ2RO2O2pB1000pB1121g01gdQ1LQ1MQ1NQ1OQ1PQ1QQ1RQ1SQ1TQ1Kp+02Dp+02CO2S2uQ1UQ1VQ2uO1Q17Q2uO1O2O2S2vQ1VQ2vO1O2S2wQ17Q2wO1O2Q1YO2Q1[O2Q1[O2Q1YO2S2xQ1]Q1^Q1_Q1`Q2xO1Q1ap+02AO1O2Q1bp+02AO1O2Q1cp+02AO1O2O2p+02BO2S2yp+01QQ1hQ1iQ1jQ1LQ1MQ1NQ1OQ1PQ1QQ1RQ1SQ1Tg01i?S2zQ2Xp+02DO1Q2>p+02DO1Q26p+02DO1Q2cp+02DO1Q2dp+02DO1Q2Fp+02CO1Q2@p+02DO1g01jcS2{p+02DO1Q2Ap+02DO1Q2ap+02DO1Q14p+02DO1Q1vp+02DO1Q1zp+02DO1Q2;p+02CO1Q1{p+02DO1Q2<p+02CO1Q2=p+02CO1Q2Kp+02CO1Q15p+02DO1Q20p+02DO1Q22p+02DO1Q23p+02DO1g01lBS2|p+02CO1g01meS2}p+02CO1g01oIS2~p+02DO1g020kS30p+02CO1Q1Vp+02CO1Q2Jp+02CO1Q17p+02CO1g022RS31p+02CO1g0245S32p+02DO1g025]S33p+02DO1Q2Cp+02DO1Q2Dp+02DO1g027CS34p+02DO1g028eS35p+02DO1g02:GS36p+02DO1g02;kS37p+02DO1g02=OS38p+02DO1g02?3S39p+02DO1g02@WS3:p+02DO1g02B9S3;p+02DO1g02C[S3<p+02DO1g02E=S3=p+02DO1g02F_S3>p+02DO1g02HBS3?p+02DO1g02IbS3@p+02DO1g02K>S3Ap+02DO1g02L^S3Bp+02DO1g02N>S3Cp+02DO1Q25p+02DO1g02O[S3Dp+02DO1Q28p+02DO1g02Q;S3Ep+02DO1g02RZS3Fp+02DO1g02T<S3Gp+02DO1Q2Ip+02CO1Q2fp+02DO1Q2ep+02DO1Q2Lp+02CO1g02U[S3Hp+02DO1Q1op+02DO1Q1qp+02DO1Q1rp+02DO1Q1sp+02DO1Q1`p+02CO1OrS3IQ1UQ1VQ3IO1Q17Q3IO1O2O2S3JQ1VQ3JO1O2S3KQ17Q3KO1O2Q1YO2Q1[O2Q1[O2Q1YO2S3LQ1]Q1^Q1_Q1`Q3LO1Q1ap+02AO1O2Q1bp+02AO1O2Q1cp+02AO1O2O2p+02BO2S3MO1Q1kO3eQ1hQ1iQ1jQ2yO1Q1kO3ep+01PQ1lQ1hQ1mQ1nO1Q1oQ3MO1Q1pQ1nO1O3O1eQ1lQ1hQ1mQ1nO1Q1oQ2yO1Q1pQ1nO1O3O1ep+01OQ1lQ1hQ1mQ1nO1Q1qQ3MO1Q1pQ1nO1O3O1eQ1lQ1hQ1mQ1nO1Q1qQ2yO1Q1pQ1nO1O3O1ep+01NQ1lQ1hQ1mQ1nO1Q1rQ3MO1Q1pQ1nO1O3O1eQ1lQ1hQ1mQ1nO1Q1rQ2yO1Q1pQ1nO1O3O1ep+01MQ1lQ1hQ1mQ1nO1Q1sQ3MO1Q1pQ1nO1O3O1eQ1lQ1hQ1mQ1nO1Q1sQ2yO1Q1pQ1nO1O3O1ep+01LQ19Q1:Q1uQ1vQ3MO1S3NO2Q1:Q3NQ1xO2O2eQ19Q1:Q1uQ1vQ2yO1S3OO2Q1:Q3OQ1xO2O2ep+01KQ1hQ11Q14Q3MO1S3PQ1yQ1?Q3NO2O3eQ1hQ11Q14Q2yO1S3QQ1yQ1?Q3OO2O3ep+01JQ1hQ11Q1zQ3MO1Q1ZQ3PQ1>Q1<O1O2O3eQ1hQ11Q1zQ2yO1Q1ZQ3QQ1>Q1<O1O2O3ep+01IQ1hQ11Q1{Q3MO1Q1|Q1?Q3PO2S3RO3eQ1hQ11Q1{Q2yO1Q1|Q1?Q3QO2S3SO3ep+01HQ19Q1:Q1~Q20Q3MO1S3TO2Q1:Q3TQ21O2O2eQ19Q1:Q1~Q20Q2yO1S3UO2Q1:Q3UQ21O2O2ep+01GQ1hQ11Q15Q3MO1S3VQ1yQ1?Q3TO2O3eQ1hQ11Q15Q2yO1S3WQ1yQ1?Q3UO2O3ep+01FQ1hQ11Q22Q3MO1Q1ZQ3VQ1>Q1<O1O2O3eQ1hQ11Q22Q2yO1Q1ZQ3WQ1>Q1<O1O2O3ep+01EQ1hQ11Q23Q3MO1Q24Q1ZQ1UQ3TQ18O2Q1>Q1<O1O2Q18O2O3eQ1hQ11Q23Q2yO1Q24Q1ZQ1UQ3UQ18O2Q1>Q1<O1O2Q18O2O3ep+01DQ1hQ11Q25Q3MO1S3XQ1yQ1?Q1ZQ3TQ1>Q1<O1O2O2O3eQ1hQ11Q25Q2yO1S3YQ1yQ1?Q1ZQ3UQ1>Q1<O1O2O2O3ep+01CQ1hQ11Q26Q3MO1Q1|Q3XQ27O2S3ZO3eQ1hQ11Q26Q2yO1Q1|Q3YQ27O2S3[O3ep+01BQ1hQ11Q28Q3MO1Q1|Q1ZQ3XQ1>Q1<O1O2Q29O2O3eQ1hQ11Q28Q2yO1Q1|Q1ZQ3YQ1>Q1<O1O2Q29O2O3efIQ1hQ11Q2:Q11Q2;Q3MO1O2Q3RO3eQ1hQ11Q2:Q11Q2;Q2yO1O2Q3SO3efGQ1hQ11Q2:Q11Q2<Q3MO1O2Q3PO3eQ1hQ11Q2:Q11Q2<Q2yO1O2Q3QO3efCQ1hQ11Q2:Q11Q2=Q3MO1O2Q3VO3eQ1hQ11Q2:Q11Q2=Q2yO1O2Q3WO3ef}Q1hQ11Q2:Q11Q2>Q3MO1O2Q3ZO3eQ1hQ11Q2:Q11Q2>Q2yO1O2Q3[O3ef|Q2?Q3MO1eQ2?Q2yO1ef{Q1hQ11Q2@Q3MO1Q1YO3eQ1hQ11Q2@Q2yO1Q1YO3efzQ1hQ11Q2AQ3MO1Q2BO3eQ1hQ11Q2AQ2yO1Q2BO3efyQ19Q1:Q1YQ2CQ3MO1S3\O2Q1:Q3\Q1uO2O2eQ19Q1:Q1YQ2CQ2yO1S3]O2Q1:Q3]Q1uO2O2efxQ19Q1:Q1YQ2DQ3MO1S3^O2Q1:Q3^Q2EO2O2eQ19Q1:Q1YQ2DQ2yO1S3_O2Q1:Q3_Q2EO2O2ep+02<Q19Q1:Q1=Q2FQ3MO1S3`O2Q1:Q3`Q1?O2O2eQ19Q1:Q1=Q2FQ2yO1S3aO2Q1:Q3aQ1?O2O2eg02W;S3bQ1?Q1vp+02DO1O2S3cQ16Q1YQ1?O2S3dQ1:Q1YQ1vp+02EO1O2Q16Q1YQ1yQ1?Q1vp+02FO1O2O2pB1000pB1000S3eQ1:Q1YQ1?O2S3fg02WcS3gg02X?S3hQ1?Q1vp+02GO1f1O3pB0000i222HapB0122S3iQ3fQ3gQ1:Q1YQ1yQ1?Q1vp+02GO1O2O2pB1000pB1122S3jQ3bQ1?Q2GO2S3kQ3dQ1:Q1YQ2GO2Q16Q1YQ2HO2pB1000pB1000S3lQ3fQ3gQ3hQ1?Q2Gf1O3pB0000pB0122S3mQ3fQ3gQ1:Q1YQ2HO2pB1000pB1122S3ng02XcQ1ZQ1UQ20p+02HO1Q18O2Q1>Q1<O1O2S3oQ18O2S3pQ1:Q1YQ3oO2Q1:Q1YQ18O2Q1:Q1YQ24Q1ZQ1UQ20p+02JO1Q18O2Q1>Q1<O1O2Q18O2O2pB1000pB1000S3qQ3bQ1?Q2MO2S3rQ3dQ1:Q1YQ2MO2Q16Q1YQ2NO2pB1000pB1000S3sQ3fQ3gQ3hQ1?Q2Mf1O3pB0000pB0122S3tQ3fQ3gQ1:Q1YQ2NO2pB1000pB1122S3uQ3bQ1?Q21O2S3vQ3dQ1:Q1YQ21O2Q16Q1YQ2gO2pB1000pB1000S3wQ3fQ3gQ3hQ1?Q21f1O3pB0000pB0122S3xQ3fQ3gQ1:Q1YQ2gO2pB1000pB1122S3yQ3bQ1?Q1ZQ20p+02MO1Q1>Q1<O1O2O2S3zQ3dQ1:Q1YQ1ZQ20p+02NO1Q1>Q1<O1O2O2Q16Q1YQ1yQ1?Q1ZQ20p+02OO1Q1>Q1<O1O2O2O2pB1000pB1000S3{Q3fQ3gQ3hQ1?Q1ZQ20p+02PO1Q1>Q1<O1O2S3|f1O3pB0000pB0122S3}Q3fQ3gQ1:Q1YQ1yQ1?Q3|O2O2pB1000pB1122S3~Q3bQ1?Q20p+02OO1O2S40Q3dQ1:Q1YQ20p+02PO1O2Q16Q1YQ1yQ1?Q20p+02QO1O2O2pB1000pB1000S41Q3fQ3gQ3hQ1?Q20p+02RO1f1O3pB0000pB0122S42Q3fQ3gQ1:Q1YQ1yQ1?Q20p+02RO1O2O2pB1000pB1122S43p-0p-0p-0p-0Q11Q11Q11Q11Q11Q11Q11g02YTS44g02Z4S45g02Z`S46g02[LS47Q11g02\5Q11g02\^Q11Q1?O2g02]GS48Q11g02^0S49Q49Q49Q49Q49Q49Q49Q49g02^OS4:O1O1O1S4;O1S4<O1S4=O1S4>O1O1O2O3Q47Q11Q48Q11Q4>O2Q48Q11Q4:O2S4?O3O3g02^nS4@O2Q44Q45Q46Q47Q11Q48Q11Q4=O2Q47Q11Q48Q11Q4<O2Q47Q11Q48Q11Q4;O2Q4?O3O3S4AO3Q4@O2g02_ZS4BQ45O1O3O3g02`:S4CQ45O1g02`ZS4DQ11Q4DQ11Q4DQ11g02a8S4EQ11f5O2S4Ff4g02aVS4GQ11O1O4f2Q4DQ11Q4DQ11Q4DQ11Q4GQ11O1f7Q4EQ11f6O2S4HO4f7Q4DQ11Q4GQ11O1f7Q4EQ11f7O2O4O4f7Q4GQ11O1O4O4f1Q4EQ11f3O2S4IO4g02b4S4JQ11O1g02bRS4Kg02c6S4LQ11O1g02caS4Mg02d@S4NQ4Ng02d`S4Og02e@S4PQ4LQ11O1Q4MQ4NQ4NQ4Og02edS4QQ4LQ11O1Q4MQ4NQ4NQ4Of9O6S4Rg02fHS4SQ4LQ11O1Q4MQ4NQ4NQ4Og02flS4TQ11g02gWS4UQ11Q1AO2S4Vg02h:S4Wg02haS4XQ11Q1JO2O4g02iDS4YO7O7Q1pQ4NO1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4PQ4LQ11O1Q4MQ4NQ4NQ4OQ4QQ4LQ11O1Q4MQ4NQ4NQ4Of:O6S4ZQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4UQ11Q1;Q1tQ2\O1O1O2Q4WQ4XQ11Q1?O2S4[O4Q4YO7S4\O7Q1pQ4NO1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11g02idS4]Q11Q4UQ11Q1<O2S4^Q4UQ11Q1;Q1<O1O2S4_O3S4`Q4Wg02jGS4aQ11Q4[Q4VO3O4Q4YO7Q1pQ4NO1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4XQ11Q1YO2S4bQ4WQ4_O4Q4YO7Q1pQ4NO1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4PQ4LQ11O1Q4MQ4NQ4NQ4OQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4bQ4WQ4UQ11Q1;Q1tQ1}O1O1O2S4cO4Q4YO7S4dQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4cQ4WQ4^O4Q4YO7O7Q1pQ4NO1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4PQ4LQ11O1Q4MQ4NQ4NQ4OQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4XQ11Q1~O2Q4WQ4UQ11Q1BO2O4Q4YO7S4eQ4QQ4LQ11O1Q4MQ4NQ4NQ4Of;O6O7Q1pQ4NO1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4PQ4LQ11O1Q4MQ4NQ4NQ4OQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4XQ11Q1uO2Q4WQ4UQ11Q1tQ1<O1O2S4fO4Q4YO7S4gQ4QQ4LQ11O1Q4MQ4NQ4NQ4Of<O6O7Q1pQ4NO1Q4PQ4LQ11O1Q4MQ4NQ4NQ4OQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4bQ4WQ4`O4Q4YO7Q4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4`g02jjg02kQQ11Q4[g02l4Q1DO1O3O4Q4YO7O7O8O8O8O8O8O8O8g02lRQ4LQ11O1Q4OO2S4hg02m4f0f2g002QQ1ig02mfS4iO2Q1hQ1ig02nFf0f2O2Q4iO3dg02o2Q11Q1Yf1O3O4S4ji234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127i284__x3pB0128i294__x4pB0129i2:4__x5pB012:i2;4__x6pB012;i2<4__x7pB012<i2=4__p1pB012=i2>4__p2pB012>i2?4__p3pB012?i2@4__p4pB012@p-0p-0p-0p-0Q11Q11Q11Q11Q11Q11Q11Q19f7Q1:f3Q1JO2O2Q19f9Q1:f7Q1?O2O2Q1:Q1Uf2f3O2Q1|Q1?f5O2O2Q1:Q1Yf4O2Q19Q1:Q1Yf9O2Q1:f9f4O2O2Q19Q1:Q1~f9O2f>O2Q19Q1:Q1uf8O2f@O2Q19Q1:Q1YQ1Uf7f8O2S4kO2Q16Q4kQ2HO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB1129pB112:pB112;pB112<pB112=pB112>pB112?pB112@f0Q1:Q1vp+02RO1Q1xO2S4lQ1:Q20p+02RO1Q21O2S4mQ1:Q1YQ2Fp+02QO1O2S4nQ1:Q1HQ14p+02RO1O2Q2Fp+02QO1Q2Ip+02QO1Q20p+02RO1Q14p+02RO1Q1vp+02RO1Q17p+02QO1Q1Vp+02QO1p+02IfDfLfMfNp+01Vp+01ZOBi2A7__arithpB212Ai2B6__sat5pB212Bi2C6__sat6pB212Ci2D6__sat7pB212Di2E6__sat8pB212Ei2F6__sat9pB212Fi2G7__sat10pB212Gi2H7__sat11pB212Hi2I7__sat12pB212Ii2J7__sat13pB212Ji2K7__sat14pB212Ki2L7__sat15pB212Li2M7__sat16pB212Mi2N7__sat17pB212NQ19Q1:Q1YQ1UQ1Vp+02CO1Q17p+02CO1O2S4oO2Q16Q4oQ2HO2O2eQ19Q1:Q1YQ1VQ3MO1S4pO2Q16Q4pQ2HO2O2eQ19Q1:Q1YQ1VQ2yO1S4qO2Q16Q4qQ2HO2O2eQ3cQ3eQ3iQ3jQ3kQ3lQ3mQ3nQ3pQ3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q3}Q3~Q40Q41Q42Q43p-0p-0p-0Q11Q11Q11Q11Q11Q11Q44Q45Q46Q4AQ4@O2Q4BQ45O1O3Q4CQ45O1Q4DQ11Q4DQ11Q4DQ11Q4EQ11f4O2f6Q4GQ11O1O4f2Q4DQ11Q4DQ11Q4DQ11Q4GQ11O1f6Q4FO4f6Q4DQ11Q4GQ11O1f6Q4HO4O4f6Q4GQ11O1O4O4f1Q4IO4Q4JQ11O1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4PQ4LQ11O1Q4MQ4NQ4NQ4OQ4QQ4LQ11O1Q4MQ4NQ4NQ4Of8O6Q4\O7Q1pQ4NO1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4bQ4WQ4^O4Q4YO7S4rQ1pQ4NO1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4PQ4LQ11O1Q4MQ4NQ4NQ4OQ4dQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4cQ4WQ4_O4Q4YO7O7Q1pQ4NO1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4PQ4LQ11O1Q4MQ4NQ4NQ4OQ4eQ4RO7Q1pQ4NO1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4PQ4LQ11O1Q4MQ4NQ4NQ4OQ4gQ4ZO7Q1pQ4NO1Q4PQ4LQ11O1Q4MQ4NQ4NQ4OQ4rQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4^Q4WQ4]Q11Q4_Q4^O3O4Q4YO7O7O8O8O8O8O8Q4hQ4jpB2123pB2124pB2125pB0126pB0127pB0128pB0129pB012:pB012;pB012=pB012>pB012?p-0p-0p-0Q11Q11Q11Q11Q11Q11Q19f6Q1@O2Q1:Q1Yf1O2Q19Q1:Q1Yf6O2Q1:f6f3O2O2Q19Q1:Q1~f6O2f:O2Q19Q1:Q1uf6O2f<O2Q19Q1:Q1Yf5O2Q1:f5Q1Uf6f5O2O2O2pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB1129pB112:pB112;pB112=pB112>pB112?f0Q4lQ4mQ4nQ2Fp+02QO1Q2Ip+02QO1Q20p+02RO1Q1vp+02RO1Q1Vp+02QO1Q17p+02QO1fDfMfNp+01Vp+01ZO>pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NQ19Q1:Q1YQ17p+02CO1O2Q1:Q17p+02CO1Q4oO2O2eQ19Q1:Q1YQ2IQ3MO1S4sO2Q1:Q4sQ4pO2O2eQ19Q1:Q1YQ2IQ2yO1S4tO2Q1:Q4tQ4qO2O2eQ3cQ3eQ3iQ3jQ3kQ3lQ3mQ3nQ3pQ3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q3}Q3~Q40Q41Q42Q43Q4BQ45O1Q4CQ45O1Q4GQ11O1Q4JQ11O1Q4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4bQ4WQ4bO4Q4YO7Q4hQ4jpB2123pB2124pB2125Q1:Q1YQ1YO2S4uf0pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NQ4ueQ1:Q1YQ17Q3MO1S4vO2eQ1:Q1YQ17Q2yO1S4wO2eQ3cQ3eQ3iQ3jQ3kQ3lQ3mQ3nQ3pQ3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q3}Q3~Q40Q41Q42Q43Q11Q11Q11Q4BQ45O1Q4CQ45O1Q4DQ11Q4EQ11f2O2f1Q4IO4Q4JQ11O1Q4KQ4LQ11O1Q4MQ4NQ4NQ4OQ4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4`Q4WQ4aQ11Q4[Q4fO3S4xO4Q4YO7Q1pQ4NO1Q4SQ4LQ11O1Q4MQ4NQ4NQ4OQ4TQ11Q4]Q11Q4`Q4bO3Q4WQ4xO4Q4YO7O8Q4hQ4jpB2123pB2124pB2125pB0126pB0127pB0128Q11Q11Q11Q1:Q1Uf0f1O2Q1|Q1?f2O2O2Q1:Q1UQ1Uf1f2O2Q1YO2Q1|Q1?f3O2O2pB1000pB1126pB1127pB1128f0Q14p+02RO1Q17p+02QO1Q1Vp+02QO1fLO4pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NQ1:Q1UQ4oQ1YO2Q1|Q1?Q14p+02DO1O2O2eQ1:Q1UQ4pQ4vO2Q3RO2eQ1:Q1UQ4qQ4wO2Q3SO2ef=Q19Q1:Q1YQ2JQ3MO1S4yO2Q16Q4yQ2HO2O2eQ19Q1:Q1YQ2JQ2yO1S4zO2Q16Q4zQ2HO2O2ef<Q19Q1:Q1YQ2KQ3MO1S4{O2Q16Q4{Q2HO2O2eQ19Q1:Q1YQ2KQ2yO1S4|O2Q16Q4|Q2HO2O2ef;Q19Q1:Q1YQ2LQ3MO1S4}O2Q16Q4}Q2NO2O2eQ19Q1:Q1YQ2LQ2yO1S4~O2Q16Q4~Q2NO2O2ef3Q11Q19Q2OQ16f0Q1|Q1?Q14Q1LQ1MQ1NQ1OQ1PQ1QQ1RQ1SQ1TQ2zQ2Xp+02EO1Q2>p+02EO1Q26p+02EO1Q2cp+02EO1Q2dp+02EO1Q2Fp+02DO1Q2@p+02EO1Q2{p+02EO1Q2Ap+02EO1Q2ap+02EO1Q14p+02EO1Q1vp+02EO1Q1zp+02EO1Q2;p+02DO1Q1{p+02EO1Q2<p+02DO1Q2=p+02DO1Q2Kp+02DO1Q15p+02EO1Q20p+02EO1Q22p+02EO1Q23p+02EO1Q2|p+02DO1Q2}p+02DO1Q2~p+02EO1Q30p+02DO1Q1Vp+02DO1Q2Jp+02DO1Q17p+02DO1Q31p+02DO1Q32p+02EO1Q33p+02EO1Q2Cp+02EO1Q2Dp+02EO1Q34p+02EO1Q35p+02EO1Q36p+02EO1Q37p+02EO1Q38p+02EO1Q39p+02EO1Q3:p+02EO1Q3;p+02EO1Q3<p+02EO1Q3=p+02EO1Q3>p+02EO1Q3?p+02EO1Q3@p+02EO1Q3Ap+02EO1Q3Bp+02EO1Q3Cp+02EO1Q25p+02EO1Q3Dp+02EO1Q28p+02EO1Q3Ep+02EO1Q3Fp+02EO1Q3Gp+02EO1Q2Ip+02DO1Q2fp+02EO1Q2ep+02EO1Q2Lp+02DO1Q3Hp+02EO1Q1op+02EO1Q1qp+02EO1Q1rp+02EO1Q1sp+02EO1Q1`p+02DO1OrS50Q1UQ1VQ50O1Q17Q50O1O2O2S51Q1VQ51O1O2S52Q17Q52O1O2Q1YO2Q1[O2Q1[O2Q1YO2S53Q1]Q1^Q1_Q1`Q53O1Q1ap+02BO1O2Q1bp+02BO1O2Q1cp+02BO1O2O2p+02CO2S54O1S55O2O2O2Q19Q1:Q1YQ2PQ11Q2;Q1LQ1MQ1NQ1OQ1PQ1QQ1RQ1SQ1TQ2zQ2Xp+02FO1Q2>p+02FO1Q26p+02FO1Q2cp+02FO1Q2dp+02FO1Q2Fp+02EO1Q2@p+02FO1Q2{p+02FO1Q2Ap+02FO1Q2ap+02FO1Q14p+02FO1Q1vp+02FO1Q1zp+02FO1Q2;p+02EO1Q1{p+02FO1Q2<p+02EO1Q2=p+02EO1Q2Kp+02EO1Q15p+02FO1Q20p+02FO1Q22p+02FO1Q23p+02FO1Q2|p+02EO1Q2}p+02EO1Q2~p+02FO1Q30p+02EO1Q1Vp+02EO1Q2Jp+02EO1Q17p+02EO1Q31p+02EO1Q32p+02FO1Q33p+02FO1Q2Cp+02FO1Q2Dp+02FO1Q34p+02FO1Q35p+02FO1Q36p+02FO1Q37p+02FO1Q38p+02FO1Q39p+02FO1Q3:p+02FO1Q3;p+02FO1Q3<p+02FO1Q3=p+02FO1Q3>p+02FO1Q3?p+02FO1Q3@p+02FO1Q3Ap+02FO1Q3Bp+02FO1Q3Cp+02FO1Q25p+02FO1Q3Dp+02FO1Q28p+02FO1Q3Ep+02FO1Q3Fp+02FO1Q3Gp+02FO1Q2Ip+02EO1Q2fp+02FO1Q2ep+02FO1Q2Lp+02EO1Q3Hp+02FO1Q1op+02FO1Q1qp+02FO1Q1rp+02FO1Q1sp+02FO1Q1`p+02EO1OrS56Q1UQ1VQ56O1Q17Q56O1O2O2S57Q1VQ57O1O2S58Q17Q58O1O2Q1YO2Q1[O2Q1[O2Q1YO2S59Q1]Q1^Q1_Q1`Q59O1Q1ap+02CO1O2Q1bp+02CO1O2Q1cp+02CO1O2O2p+02DO2S5:O1f1O3S5;O2Q16Q5;Q2RO2O2pB1000pB1121eQ11Q19Q2OQ16f0Q1|Q1?Q14Q1LQ1MQ1NQ1OQ1PQ1QQ1RQ1SQ1TQ1Kp+02Ep+02DO2S5<Q1UQ1VQ5<O1Q17Q5<O1O2O2S5=Q1VQ5=O1O2S5>Q17Q5>O1O2Q1YO2Q1[O2Q1[O2Q1YO2S5?Q1]Q1^Q1_Q1`Q5?O1Q1ap+02BO1O2Q1bp+02BO1O2Q1cp+02BO1O2O2p+02CO2S5@O1S5AO2O2O2Q19Q1:Q1YQ2PQ11Q2;Q1LQ1MQ1NQ1OQ1PQ1QQ1RQ1SQ1TQ1Kp+02Fp+02EO2S5BQ1UQ1VQ5BO1Q17Q5BO1O2O2S5CQ1VQ5CO1O2S5DQ17Q5DO1O2Q1YO2Q1[O2Q1[O2Q1YO2S5EQ1]Q1^Q1_Q1`Q5EO1Q1ap+02CO1O2Q1bp+02CO1O2Q1cp+02CO1O2O2p+02DO2S5FO1f1O3S5GO2Q16Q5GQ2RO2O2pB1000pB1121ef2Q11Q19Q2OQ16f0Q55O2O2Q19Q1:Q1YQ2PQ11Q2<Q5:O1f1O3S5HO2Q16Q5HQ2TO2O2pB1000pB1121eQ11Q19Q2OQ16f0Q5AO2O2Q19Q1:Q1YQ2PQ11Q2<Q5FO1f1O3S5IO2Q16Q5IQ2TO2O2pB1000pB1121ef1Q11Q19Q2OQ16f0Q15Q54O1O2O2Q19Q1:Q1YQ2PQ11Q2=Q5:O1f1O3S5JO2Q16Q5JQ2TO2O2pB1000pB1121eQ11Q19Q2OQ16f0Q15Q5@O1O2O2Q19Q1:Q1YQ2PQ11Q2=Q5FO1f1O3S5KO2Q16Q5KQ2TO2O2pB1000pB1121eflQ11Q19Q2OQ16f0Q1|Q25Q54O1Q27O2O2O2Q19Q1:Q1YQ2PQ11Q2>Q5:O1f1O3S5LO2Q16Q5LQ2RO2O2pB1000pB1121eQ11Q19Q2OQ16f0Q1|Q25Q5@O1Q27O2O2O2Q19Q1:Q1YQ2PQ11Q2>Q5FO1f1O3S5MO2Q16Q5MQ2RO2O2pB1000pB1121efkQ2WQ1hQ11Q2XQ3MO1S5NQ2[O3Q2WQ1hQ11Q5NQ2^O3Q2WQ1hQ11Q5NQ2_O3Q1hQ11Q5NQ2`O3O2O2O2eQ2WQ1hQ11Q2XQ2yO1S5OQ2[O3Q2WQ1hQ11Q5OQ2^O3Q2WQ1hQ11Q5OQ2_O3Q1hQ11Q5OQ2`O3O2O2O2efjQ19Q1:Q1=Q2aQ3MO1S5PO2Q1:Q5PQ2bO2O2eQ19Q1:Q1=Q2aQ2yO1S5QO2Q1:Q5QQ2bO2O2efiQ19Q1:Q1YQ2cQ3MO1S5RO2Q19Q1:Q1YQ2dQ3MO1S5SO2Q1:Q1UQ5RQ5SO2Q3ZO2O2O2eQ19Q1:Q1YQ2cQ2yO1S5TO2Q19Q1:Q1YQ2dQ2yO1S5UO2Q1:Q1UQ5TQ5UO2Q3[O2O2O2efhQ19Q19Q1:Q1YQ2eQ3MO1S5VO2Q1:Q5VQ21O2O2Q19Q1:Q1YQ2fQ3MO1S5WO2Q16Q5WQ2gO2O2O2eQ19Q19Q1:Q1YQ2eQ2yO1S5XO2Q1:Q5XQ21O2O2Q19Q1:Q1YQ2fQ2yO1S5YO2Q16Q5YQ2gO2O2O2eOZi2O5wf_ibpB012Oi2P5wf_hbpB012Pi2Q5wf_pbpB012Qi2R5wf_wbpB012Ri2S6wf_ad2pB012Si2T6wf_ad1pB012Ti2U7wf_wrappB012Ui2V5wf_tipB012Vi2W8wf_inlenpB012Wi2X5wf_aipB012Xi2Y5wf_nipB012Yi2Z5wf_hwpB012Zi2[5wf_ihpB012[i2\5wf_mspB012\i2]5wf_slpB012]i2^7wf_lookpB012^i2_6wf_inspB012_i2`9wf_hshiftpB012`i2a8wf_hmaskpB012ai2b5wf_hlpB012bi2c6wf_hsrpB012ci2d5wf_hspB012di2e8wf_wmaskpB012ei2f5wf_plpB012fi2g6wf_wszpB012gi2h5wf_wlpB012hi2i6wf_wsrpB012ii2j5wf_wspB012jfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OLn300010000101L112j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12Oi2k5df_bipB012ki2l7df_pendpB012li2m5df_lfpB012mi2n6df_st4pB012ni2o5df_bbpB012oi2p5df_hbpB012pi2q5df_pbpB012qi2r5df_wbpB012ri2s5df_hwpB012si2t5df_ihpB012ti2u5df_mspB012ui2v5df_slpB012vi2w7df_lookpB012wi2x6df_inspB012xi2y;df_strstartpB012yi2z7df_wrappB012zi2{;df_strategypB012{i2|8df_levelpB012|i2}9df_methodpB012}i2~9df_gzheadpB012~i305df_tlpB0130i315df_blpB0131i325df_hlpB0132i335df_plpB0133i345df_wlpB0134i359df_symendpB0135i366df_pbspB0136i376df_lbspB0137i389df_hshiftpB0138i398df_hmaskpB0139i3:8df_hsizepB013:i3;8df_hbitspB013;i3<6df_wszpB013<i3=8df_wmaskpB013=i3>8df_wsizepB013>i3?8df_wbitspB013?i3@7df_blkbpB013@i3A7df_blkhpB013Ai3B7df_blkppB013Bi3C7df_blkwpB013Ci3D9df_statuspB013DfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OYn1010000101Y113D13C13B13A13@13?13>13=13<13;13:13913813713613513413313213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12kf8f4O6Q12g02oQS5ZQ10g02onS5[g00:SQ10Q5[Q1LQ1MQ1NQ1OQ1PQ1QQ1RQ1SQ1Tf8Q1UQ1Vf8O1Q17f8O1O2O2S5\Q1VQ5\O1O2S5]Q17Q5]O1O2Q1YO2Q1[O2Q1[O2Q1YO2S5^Q1]Q1^Q1_Q1`Q5^O1Q1af6O1O2Q1bf6O1O2Q1cf6O1O2O2f7O2S5_g031CQ1`Q5_O1g032bO2O4O3O1S5`eQ5`eQ12Q5ZQ10Q5[g0345f7f6f8O3O3O1ei3E3LwspB213Ei3F5HwrappB013Fi3G5HlookpB013Gi3H2HWpB013Hi3I2HkpB013Ii3J2HdpB013Ji3K5savedpB013Ki3L4wrappB013LpB0120i3M2dspB013Mo").
Qed.

Lemma dblocks_SDK : forall ds t, SDK ds t -> dblocks t = dblocks ds.
Proof. intros ds t Hk. unfold SDK in Hk. rewrite Hk. reflexivity. Qed.





Section SD.
  Variable ds : deflate_state.
Variable zc : ZCall.
Variable aout : Z.
Variable dict : list Z.
  Definition sd_cs : cstrm := cstrm_of_call (zc_ao zc aout).
  Definition sd_s0 : deflate_state := set_strm ds sd_cs.
  Definition sd_s3 : deflate_state := fst (sd_split (ds_wrap ds) (sd_s2 sd_s0 dict) dict).
  Definition sd_dict : list Z := snd (sd_split (ds_wrap ds) (sd_s2 sd_s0 dict) dict).
  Definition sd_clr : bool := (ds_w_size ds <=? zlength dict) && (ds_wrap ds =? 0).
  Definition sd_cs3 : cstrm := if ds_wrap ds =? 1 then cset_adler sd_cs (adler32_upd (cs_adler sd_cs) dict) else sd_cs.

  Lemma sd_s3_facts : 0 <= ds_w_size ds ->
    SDK ds sd_s3 /\ ds_wrap sd_s3 = 0 /\ ds_lookahead sd_s3 = ds_lookahead ds /\ ds_window sd_s3 = ds_window ds
    /\ ds_prev sd_s3 = ds_prev ds /\ ds_ins_h sd_s3 = ds_ins_h ds /\ ds_match_start sd_s3 = ds_match_start ds
    /\ ds_high_water sd_s3 = ds_high_water ds /\ ds_strm sd_s3 = sd_cs3
    /\ ds_strstart sd_s3 = (if sd_clr then 0 else ds_strstart ds)
    /\ ds_block_start sd_s3 = (if sd_clr then 0 else ds_block_start ds)
    /\ ds_insert sd_s3 = (if sd_clr then 0 else ds_insert ds)
    /\ ds_head sd_s3 = (if sd_clr then arr_fill (arr_set (ds_head ds) (ds_hash_size ds - 1) NIL) 0 (ds_hash_size ds - 1) 0 else ds_head ds)
    /\ sd_dict = (if ds_w_size ds <=? zlength dict then zskipn (zlength dict - ds_w_size ds) dict else dict)
    /\ zlength sd_dict = sd_n (ds_w_size ds) (zlength dict).
  Proof.
    intros Hws. unfold sd_s3, sd_dict, sd_clr, sd_cs3, sd_split, sd_s2, sd_s0, sd_clear, clear_hash, sd_n, SDK, sdput.
    assert (Hl : 0 <= zlength dict) by (unfold zlength; lia).
    change (ds_wrap (set_strm ds sd_cs)) with (ds_wrap ds).
    destruct (Z.eqb_spec (ds_wrap ds) 1) as [W1|W1];
      [rewrite W1 | replace (ds_wrap ds =? 0) with (0 =? ds_wrap ds) by apply Z.eqb_sym; destruct (Z.eqb_spec 0 (ds_wrap ds)) as [W0|W0]];
      cbn [Z.eqb Pos.eqb andb]; dsred;
      destruct (Z.leb_spec (ds_w_size ds) (zlength dict)); cbn [andb fst snd]; cbv zeta; dsred;
      first [ replace (zlength dict <? ds_w_size ds) with false by (symmetry; apply Z.ltb_ge; lia)
            | replace (zlength dict <? ds_w_size ds) with true by (symmetry; apply Z.ltb_lt; lia) ];
      repeat split; try reflexivity; rewrite ?zlength_zskipn by lia; try lia.
  Qed.

  Lemma sd_cs3_facts :
    cs_input sd_cs3 = arr_of_list (zc_input zc) /\ cs_next_in sd_cs3 = 0 /\ cs_out_rev sd_cs3 = []
    /\ cs_avail_out sd_cs3 = aout /\ cs_total_in sd_cs3 = zs_total_in (zc_strm zc) /\ cs_total_out sd_cs3 = zs_total_out (zc_strm zc)
    /\ cs_msg sd_cs3 = zs_msg (zc_strm zc) /\ cs_data_type sd_cs3 = zs_data_type (zc_strm zc)
    /\ cs_adler sd_cs3 = (if ds_wrap ds =? 1 then adler32_upd (zs_adler (zc_strm zc)) dict else zs_adler (zc_strm zc)).
  Proof. unfold sd_cs3, sd_cs. destruct (ds_wrap ds =? 1); repeat split; reflexivity. Qed.

  Lemma sd_s3_w1 : ds_wrap ds = 1 ->
    sd_s3 = set_wrap (set_strm sd_s0 (cset_adler (ds_strm sd_s0) (adler32_upd (cs_adler (ds_strm sd_s0)) dict))) 0.
  Proof.
    intros W1. unfold sd_s3, sd_split, sd_s2. change (ds_wrap sd_s0) with (ds_wrap ds). rewrite W1. cbn [Z.eqb Pos.eqb].
    destruct (_ <=? _); reflexivity.
  Qed.
  Lemma sd_s3_plain : ds_wrap ds <> 1 -> (zlength dict < ds_w_size ds \/ ds_wrap ds <> 0) -> sd_s3 = set_wrap sd_s0 0.
  Proof.
    intros W1 H. unfold sd_s3, sd_split, sd_s2. change (ds_wrap sd_s0) with (ds_wrap ds).
    replace (ds_wrap ds =? 1) with false by (symmetry; apply Z.eqb_neq; exact W1).
    change (ds_w_size (set_wrap sd_s0 0)) with (ds_w_size ds).
    destruct (Z.leb_spec (ds_w_size ds) (zlength dict)); [|reflexivity].
    replace (ds_wrap ds =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  Qed.
  Lemma sd_s3_clr : ds_wrap ds = 0 -> ds_w_size ds <= zlength dict -> sd_s3 = sd_clear (set_wrap sd_s0 0).
  Proof.
    intros W0 H. unfold sd_s3, sd_split, sd_s2. change (ds_wrap sd_s0) with (ds_wrap ds). rewrite W0. cbn [Z.eqb].
    change (ds_w_size (set_wrap sd_s0 0)) with (ds_w_size ds).
    destruct (Z.leb_spec (ds_w_size ds) (zlength dict)); [reflexivity | lia].
  Qed.

  Lemma sd_model : deflateStateCheck sd_s0 = false -> sd_bad sd_s0 = false ->
    deflateSetDictionary_m ds (zc_ao zc aout) dict = sd_tail (ds_wrap ds) sd_s3 sd_dict.
  Proof.
    intros Hc Hb. rewrite sdm_unfold. cbv zeta. change (set_strm ds (cstrm_of_call (zc_ao zc aout))) with sd_s0.
    rewrite Hc, Hb. change (ds_wrap sd_s0) with (ds_wrap ds). unfold sd_s3, sd_dict.
    destruct (sd_split _ _ _); reflexivity.
  Qed.
End SD.





Section Proofs.

  Section Call.
  Variable sp : Z.
Variable ZP : Z.
Variable nin : Z.
Variable ain : Z.
Variable nout : Z.
Variable aout : Z.
Variable S : Z.
Variable ds : deflate_state.
Variable zc : ZCall.
Variable pd : Z.
Variable dict : list Z.
Variable ra : Z.
  Hypothesis Hzok : zstrm_ok (zc_strm zc).
  Hypothesis Hdok : bytes_ok dict.
  Hypothesis Hdl : 0 < zlength dict < 2 ^ 32.
  Hypothesis HAP : ZP + ZS_SIZE <= pd \/ pd + zlength dict <= ZP.
  Local Notation ws := (ds_w_size ds).
  Local Notation hs := (ds_hash_size ds).
  Local Notation dl := (zlength dict).

  Local Notation SL := 192320. Local Notation SD' := 192352. Local Notation SB := 192384.

  Ltac rcs_via Hfr Hprev :=
    let r := fresh "r" in let Hr := fresh "Hr" in
    intros r Hr; rewrite <- (Hprev r Hr); apply Hfr; revert Hr; clear; intros Hr; cbn in Hr;
    destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; reflexivity.
  End Call.
End Proofs.





Section Api.
End Api.
