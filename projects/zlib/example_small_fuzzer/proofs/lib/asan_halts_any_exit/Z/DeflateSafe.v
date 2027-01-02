(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateSafe.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 1682 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 9 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)




From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateSafe () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=MIN_LOOKAHEADC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartI47Corelib4Init9Datatypes4bool00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM3SDKC47Corelib4Init9Datatypes3fstI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz:slide_hashC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_insertC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmK47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz8read_bufK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz6rb_dst01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9MIN_MATCHC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=set_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLzBfill_window_insertC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9set_ins_hC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;update_hashC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_ins_hK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM9SDK_transC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM6SDK_ifC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM8SDK_reflC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM:SDK_windowC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM?SDK_match_startC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM<SDK_strstartC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM?SDK_block_startC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM:SDK_insertC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM>slide_hash_SDKC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM<read_buf_SDKC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM=SDK_lookaheadC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM9SDK_ins_hC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMFfill_window_insert_SDKC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz@fill_window_bodyC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM7cset_aoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface9arr_sliceC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=cset_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=cset_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cset_next_inI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cset_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;adler32_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_adlerK47Corelib7Numbers7BinNums8positive02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz9crc32_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_total_inC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>cset_avail_outK47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM<set_strm_caoC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMAcao_cset_total_inC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM?cao_cs_total_inC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM@cao_cset_next_inC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM>cao_cs_next_inC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM>cao_cset_adlerC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM<cao_cs_adlerC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM<cao_cs_inputC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMAcao_cset_avail_inC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM8cao_wrapC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM>cao_set_windowC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM?cao_cs_avail_inC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM8cao_strmC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM:cao_windowI47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes7nat_indK47Corelib4Init9Datatypes3nat01C47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_prevC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM?update_hash_caoC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM:cao_insertC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM=cao_lookaheadC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM>cao_set_insertC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM<cao_set_headC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM8cao_headC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM<cao_set_prevC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM8cao_prevC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM:cao_w_maskC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM=cao_set_ins_hC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM9cao_ins_hK47Corelib4Init9Datatypes3nat02C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMFfill_window_insert_caoC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM<cao_strstartC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMAcao_set_lookaheadC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM<read_buf_caoC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM>slide_hash_caoC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMCcao_set_block_startC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM?cao_block_startC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM@cao_set_strstartC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMCcao_set_match_startC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM?cao_match_startC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM?cao_window_sizeC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM:cao_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>set_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_fillC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8WIN_INITC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMBcao_set_high_waterC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM>cao_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz@fill_window_highC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7Deflate=setdict_innerI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface4ZRet00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCset_match_availableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState@set_match_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_prev_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cset_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:zret_of_csC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface4Z_OKC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM=zret_of_cs_aoC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM<cao_set_wrapC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM>cao_cset_inputC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMGcao_set_match_availableC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMDcao_set_match_lengthC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictMCcao_set_prev_lengthC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM6sd_finC56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe?RefDeflateDictM2AIC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init5Logic3notK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9MAX_MATCHI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk8loop_out00I47Corelib4Init9Datatypes6option00C47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;fill_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface:Z_NO_FLUSHK47Corelib4Init9Datatypes6option01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk8loop_out03K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;block_state01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk8loop_out02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_match_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk8rle_cmpkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk<rle_cmp_loopC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees=tr_tally_distC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees<tr_tally_litI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;block_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk;flush_blockK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk8loop_out01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk@deflate_rle_bodyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe7rl_body".

Module RefDeflateDictM.


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.





Definition sdput (s t : deflate_state) : deflate_state :=
  mkDS (ds_status s) (ds_pending_buf s) (ds_pending_buf_size s) (ds_pending_out s) (ds_pending s) (ds_wrap t) (ds_gzhead s) (ds_gzindex s) (ds_method s) (ds_last_flush s) (ds_w_size s) (ds_w_bits s) (ds_w_mask s) (ds_window t) (ds_window_size s) (ds_prev t) (ds_head t) (ds_ins_h t) (ds_hash_size s) (ds_hash_bits s) (ds_hash_mask s) (ds_hash_shift s) (ds_block_start t) (ds_match_length t) (ds_prev_match s) (ds_match_available t) (ds_strstart t) (ds_match_start t) (ds_lookahead t) (ds_prev_length t) (ds_max_chain_length s) (ds_max_lazy_match s) (ds_level s) (ds_strategy s) (ds_good_match s) (ds_nice_match s) (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s) (ds_bl_tree_fc s) (ds_bl_tree_dl s) (ds_l_max_code s) (ds_d_max_code s) (ds_bl_max_code s) (ds_bl_count s) (ds_heap s) (ds_heap_len s) (ds_heap_max s) (ds_depth s) (ds_lit_bufsize s) (ds_sym_next s) (ds_sym_end s) (ds_opt_len s) (ds_static_len s) (ds_matches s) (ds_insert t) (ds_bi_buf s) (ds_bi_valid s) (ds_high_water t) (ds_self_blk s) (ds_window_blk s) (ds_prev_blk s) (ds_head_blk s) (ds_pending_buf_blk s) (ds_strm t).

Definition SDK (s t : deflate_state) : Prop := t = sdput s t.

Lemma sdput_self : forall s, sdput s s = s.
Proof. intros s; destruct s; reflexivity. Qed.
Lemma SDK_refl : forall s, SDK s s.
Proof. intros s. unfold SDK. symmetry. apply sdput_self. Qed.
Lemma sdput_l : forall s t u, sdput (sdput s t) u = sdput s u.
Proof. intros. reflexivity. Qed.
Lemma sdput_r : forall s t u, sdput s (sdput t u) = sdput s u.
Proof. intros. reflexivity. Qed.
Lemma SDK_trans : forall s t u, SDK s t -> SDK t u -> SDK s u.
Proof. intros s t u Ht Hu. unfold SDK in *. rewrite Hu, Ht, sdput_l, sdput_r. reflexivity. Qed.
Lemma SDK_if : forall s (b : bool) t u, SDK s t -> SDK s u -> SDK s (if b then t else u).
Proof. intros s b t u Ht Hu. destruct b; assumption. Qed.


Definition cset_ao (s : deflate_state) (v : Z) : deflate_state := set_strm s (cset_avail_out (ds_strm s) v).

Lemma SDK_wrap : forall s v, SDK s (set_wrap s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_window : forall s v, SDK s (set_window s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_prev : forall s v, SDK s (set_prev s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_head : forall s v, SDK s (set_head s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_ins_h : forall s v, SDK s (set_ins_h s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_block_start : forall s v, SDK s (set_block_start s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_match_length : forall s v, SDK s (set_match_length s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_match_available : forall s v, SDK s (set_match_available s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_strstart : forall s v, SDK s (set_strstart s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_match_start : forall s v, SDK s (set_match_start s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_lookahead : forall s v, SDK s (set_lookahead s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_prev_length : forall s v, SDK s (set_prev_length s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_insert : forall s v, SDK s (set_insert s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_high_water : forall s v, SDK s (set_high_water s v).
Proof. intros. reflexivity. Qed.
Lemma SDK_strm : forall s v, SDK s (set_strm s v).
Proof. intros. reflexivity. Qed.
Lemma cao_set_status : forall s v w, set_status (cset_ao s v) w = cset_ao (set_status s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_pending_buf : forall s v w, set_pending_buf (cset_ao s v) w = cset_ao (set_pending_buf s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_pending_buf_size : forall s v w, set_pending_buf_size (cset_ao s v) w = cset_ao (set_pending_buf_size s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_pending_out : forall s v w, set_pending_out (cset_ao s v) w = cset_ao (set_pending_out s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_pending : forall s v w, set_pending (cset_ao s v) w = cset_ao (set_pending s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_wrap : forall s v w, set_wrap (cset_ao s v) w = cset_ao (set_wrap s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_gzhead : forall s v w, set_gzhead (cset_ao s v) w = cset_ao (set_gzhead s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_gzindex : forall s v w, set_gzindex (cset_ao s v) w = cset_ao (set_gzindex s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_method : forall s v w, set_method (cset_ao s v) w = cset_ao (set_method s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_last_flush : forall s v w, set_last_flush (cset_ao s v) w = cset_ao (set_last_flush s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_w_size : forall s v w, set_w_size (cset_ao s v) w = cset_ao (set_w_size s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_w_bits : forall s v w, set_w_bits (cset_ao s v) w = cset_ao (set_w_bits s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_w_mask : forall s v w, set_w_mask (cset_ao s v) w = cset_ao (set_w_mask s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_window : forall s v w, set_window (cset_ao s v) w = cset_ao (set_window s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_window_size : forall s v w, set_window_size (cset_ao s v) w = cset_ao (set_window_size s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_prev : forall s v w, set_prev (cset_ao s v) w = cset_ao (set_prev s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_head : forall s v w, set_head (cset_ao s v) w = cset_ao (set_head s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_ins_h : forall s v w, set_ins_h (cset_ao s v) w = cset_ao (set_ins_h s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_hash_size : forall s v w, set_hash_size (cset_ao s v) w = cset_ao (set_hash_size s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_hash_bits : forall s v w, set_hash_bits (cset_ao s v) w = cset_ao (set_hash_bits s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_hash_mask : forall s v w, set_hash_mask (cset_ao s v) w = cset_ao (set_hash_mask s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_hash_shift : forall s v w, set_hash_shift (cset_ao s v) w = cset_ao (set_hash_shift s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_block_start : forall s v w, set_block_start (cset_ao s v) w = cset_ao (set_block_start s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_match_length : forall s v w, set_match_length (cset_ao s v) w = cset_ao (set_match_length s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_prev_match : forall s v w, set_prev_match (cset_ao s v) w = cset_ao (set_prev_match s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_match_available : forall s v w, set_match_available (cset_ao s v) w = cset_ao (set_match_available s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_strstart : forall s v w, set_strstart (cset_ao s v) w = cset_ao (set_strstart s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_match_start : forall s v w, set_match_start (cset_ao s v) w = cset_ao (set_match_start s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_lookahead : forall s v w, set_lookahead (cset_ao s v) w = cset_ao (set_lookahead s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_prev_length : forall s v w, set_prev_length (cset_ao s v) w = cset_ao (set_prev_length s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_max_chain_length : forall s v w, set_max_chain_length (cset_ao s v) w = cset_ao (set_max_chain_length s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_max_lazy_match : forall s v w, set_max_lazy_match (cset_ao s v) w = cset_ao (set_max_lazy_match s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_level : forall s v w, set_level (cset_ao s v) w = cset_ao (set_level s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_strategy : forall s v w, set_strategy (cset_ao s v) w = cset_ao (set_strategy s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_good_match : forall s v w, set_good_match (cset_ao s v) w = cset_ao (set_good_match s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_nice_match : forall s v w, set_nice_match (cset_ao s v) w = cset_ao (set_nice_match s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_dyn_ltree_fc : forall s v w, set_dyn_ltree_fc (cset_ao s v) w = cset_ao (set_dyn_ltree_fc s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_dyn_ltree_dl : forall s v w, set_dyn_ltree_dl (cset_ao s v) w = cset_ao (set_dyn_ltree_dl s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_dyn_dtree_fc : forall s v w, set_dyn_dtree_fc (cset_ao s v) w = cset_ao (set_dyn_dtree_fc s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_dyn_dtree_dl : forall s v w, set_dyn_dtree_dl (cset_ao s v) w = cset_ao (set_dyn_dtree_dl s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bl_tree_fc : forall s v w, set_bl_tree_fc (cset_ao s v) w = cset_ao (set_bl_tree_fc s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bl_tree_dl : forall s v w, set_bl_tree_dl (cset_ao s v) w = cset_ao (set_bl_tree_dl s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_l_max_code : forall s v w, set_l_max_code (cset_ao s v) w = cset_ao (set_l_max_code s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_d_max_code : forall s v w, set_d_max_code (cset_ao s v) w = cset_ao (set_d_max_code s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bl_max_code : forall s v w, set_bl_max_code (cset_ao s v) w = cset_ao (set_bl_max_code s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bl_count : forall s v w, set_bl_count (cset_ao s v) w = cset_ao (set_bl_count s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_heap : forall s v w, set_heap (cset_ao s v) w = cset_ao (set_heap s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_heap_len : forall s v w, set_heap_len (cset_ao s v) w = cset_ao (set_heap_len s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_heap_max : forall s v w, set_heap_max (cset_ao s v) w = cset_ao (set_heap_max s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_depth : forall s v w, set_depth (cset_ao s v) w = cset_ao (set_depth s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_lit_bufsize : forall s v w, set_lit_bufsize (cset_ao s v) w = cset_ao (set_lit_bufsize s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_sym_next : forall s v w, set_sym_next (cset_ao s v) w = cset_ao (set_sym_next s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_sym_end : forall s v w, set_sym_end (cset_ao s v) w = cset_ao (set_sym_end s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_opt_len : forall s v w, set_opt_len (cset_ao s v) w = cset_ao (set_opt_len s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_static_len : forall s v w, set_static_len (cset_ao s v) w = cset_ao (set_static_len s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_matches : forall s v w, set_matches (cset_ao s v) w = cset_ao (set_matches s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_insert : forall s v w, set_insert (cset_ao s v) w = cset_ao (set_insert s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bi_buf : forall s v w, set_bi_buf (cset_ao s v) w = cset_ao (set_bi_buf s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_bi_valid : forall s v w, set_bi_valid (cset_ao s v) w = cset_ao (set_bi_valid s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_high_water : forall s v w, set_high_water (cset_ao s v) w = cset_ao (set_high_water s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_self_blk : forall s v w, set_self_blk (cset_ao s v) w = cset_ao (set_self_blk s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_window_blk : forall s v w, set_window_blk (cset_ao s v) w = cset_ao (set_window_blk s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_prev_blk : forall s v w, set_prev_blk (cset_ao s v) w = cset_ao (set_prev_blk s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_head_blk : forall s v w, set_head_blk (cset_ao s v) w = cset_ao (set_head_blk s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_set_pending_buf_blk : forall s v w, set_pending_buf_blk (cset_ao s v) w = cset_ao (set_pending_buf_blk s w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_status : forall s v, ds_status (cset_ao s v) = ds_status s.
Proof. intros. reflexivity. Qed.
Lemma cao_pending_buf : forall s v, ds_pending_buf (cset_ao s v) = ds_pending_buf s.
Proof. intros. reflexivity. Qed.
Lemma cao_pending_buf_size : forall s v, ds_pending_buf_size (cset_ao s v) = ds_pending_buf_size s.
Proof. intros. reflexivity. Qed.
Lemma cao_pending_out : forall s v, ds_pending_out (cset_ao s v) = ds_pending_out s.
Proof. intros. reflexivity. Qed.
Lemma cao_pending : forall s v, ds_pending (cset_ao s v) = ds_pending s.
Proof. intros. reflexivity. Qed.
Lemma cao_wrap : forall s v, ds_wrap (cset_ao s v) = ds_wrap s.
Proof. intros. reflexivity. Qed.
Lemma cao_gzhead : forall s v, ds_gzhead (cset_ao s v) = ds_gzhead s.
Proof. intros. reflexivity. Qed.
Lemma cao_gzindex : forall s v, ds_gzindex (cset_ao s v) = ds_gzindex s.
Proof. intros. reflexivity. Qed.
Lemma cao_method : forall s v, ds_method (cset_ao s v) = ds_method s.
Proof. intros. reflexivity. Qed.
Lemma cao_last_flush : forall s v, ds_last_flush (cset_ao s v) = ds_last_flush s.
Proof. intros. reflexivity. Qed.
Lemma cao_w_size : forall s v, ds_w_size (cset_ao s v) = ds_w_size s.
Proof. intros. reflexivity. Qed.
Lemma cao_w_bits : forall s v, ds_w_bits (cset_ao s v) = ds_w_bits s.
Proof. intros. reflexivity. Qed.
Lemma cao_w_mask : forall s v, ds_w_mask (cset_ao s v) = ds_w_mask s.
Proof. intros. reflexivity. Qed.
Lemma cao_window : forall s v, ds_window (cset_ao s v) = ds_window s.
Proof. intros. reflexivity. Qed.
Lemma cao_window_size : forall s v, ds_window_size (cset_ao s v) = ds_window_size s.
Proof. intros. reflexivity. Qed.
Lemma cao_prev : forall s v, ds_prev (cset_ao s v) = ds_prev s.
Proof. intros. reflexivity. Qed.
Lemma cao_head : forall s v, ds_head (cset_ao s v) = ds_head s.
Proof. intros. reflexivity. Qed.
Lemma cao_ins_h : forall s v, ds_ins_h (cset_ao s v) = ds_ins_h s.
Proof. intros. reflexivity. Qed.
Lemma cao_hash_size : forall s v, ds_hash_size (cset_ao s v) = ds_hash_size s.
Proof. intros. reflexivity. Qed.
Lemma cao_hash_bits : forall s v, ds_hash_bits (cset_ao s v) = ds_hash_bits s.
Proof. intros. reflexivity. Qed.
Lemma cao_hash_mask : forall s v, ds_hash_mask (cset_ao s v) = ds_hash_mask s.
Proof. intros. reflexivity. Qed.
Lemma cao_hash_shift : forall s v, ds_hash_shift (cset_ao s v) = ds_hash_shift s.
Proof. intros. reflexivity. Qed.
Lemma cao_block_start : forall s v, ds_block_start (cset_ao s v) = ds_block_start s.
Proof. intros. reflexivity. Qed.
Lemma cao_match_length : forall s v, ds_match_length (cset_ao s v) = ds_match_length s.
Proof. intros. reflexivity. Qed.
Lemma cao_prev_match : forall s v, ds_prev_match (cset_ao s v) = ds_prev_match s.
Proof. intros. reflexivity. Qed.
Lemma cao_match_available : forall s v, ds_match_available (cset_ao s v) = ds_match_available s.
Proof. intros. reflexivity. Qed.
Lemma cao_strstart : forall s v, ds_strstart (cset_ao s v) = ds_strstart s.
Proof. intros. reflexivity. Qed.
Lemma cao_match_start : forall s v, ds_match_start (cset_ao s v) = ds_match_start s.
Proof. intros. reflexivity. Qed.
Lemma cao_lookahead : forall s v, ds_lookahead (cset_ao s v) = ds_lookahead s.
Proof. intros. reflexivity. Qed.
Lemma cao_prev_length : forall s v, ds_prev_length (cset_ao s v) = ds_prev_length s.
Proof. intros. reflexivity. Qed.
Lemma cao_max_chain_length : forall s v, ds_max_chain_length (cset_ao s v) = ds_max_chain_length s.
Proof. intros. reflexivity. Qed.
Lemma cao_max_lazy_match : forall s v, ds_max_lazy_match (cset_ao s v) = ds_max_lazy_match s.
Proof. intros. reflexivity. Qed.
Lemma cao_level : forall s v, ds_level (cset_ao s v) = ds_level s.
Proof. intros. reflexivity. Qed.
Lemma cao_strategy : forall s v, ds_strategy (cset_ao s v) = ds_strategy s.
Proof. intros. reflexivity. Qed.
Lemma cao_good_match : forall s v, ds_good_match (cset_ao s v) = ds_good_match s.
Proof. intros. reflexivity. Qed.
Lemma cao_nice_match : forall s v, ds_nice_match (cset_ao s v) = ds_nice_match s.
Proof. intros. reflexivity. Qed.
Lemma cao_dyn_ltree_fc : forall s v, ds_dyn_ltree_fc (cset_ao s v) = ds_dyn_ltree_fc s.
Proof. intros. reflexivity. Qed.
Lemma cao_dyn_ltree_dl : forall s v, ds_dyn_ltree_dl (cset_ao s v) = ds_dyn_ltree_dl s.
Proof. intros. reflexivity. Qed.
Lemma cao_dyn_dtree_fc : forall s v, ds_dyn_dtree_fc (cset_ao s v) = ds_dyn_dtree_fc s.
Proof. intros. reflexivity. Qed.
Lemma cao_dyn_dtree_dl : forall s v, ds_dyn_dtree_dl (cset_ao s v) = ds_dyn_dtree_dl s.
Proof. intros. reflexivity. Qed.
Lemma cao_bl_tree_fc : forall s v, ds_bl_tree_fc (cset_ao s v) = ds_bl_tree_fc s.
Proof. intros. reflexivity. Qed.
Lemma cao_bl_tree_dl : forall s v, ds_bl_tree_dl (cset_ao s v) = ds_bl_tree_dl s.
Proof. intros. reflexivity. Qed.
Lemma cao_l_max_code : forall s v, ds_l_max_code (cset_ao s v) = ds_l_max_code s.
Proof. intros. reflexivity. Qed.
Lemma cao_d_max_code : forall s v, ds_d_max_code (cset_ao s v) = ds_d_max_code s.
Proof. intros. reflexivity. Qed.
Lemma cao_bl_max_code : forall s v, ds_bl_max_code (cset_ao s v) = ds_bl_max_code s.
Proof. intros. reflexivity. Qed.
Lemma cao_bl_count : forall s v, ds_bl_count (cset_ao s v) = ds_bl_count s.
Proof. intros. reflexivity. Qed.
Lemma cao_heap : forall s v, ds_heap (cset_ao s v) = ds_heap s.
Proof. intros. reflexivity. Qed.
Lemma cao_heap_len : forall s v, ds_heap_len (cset_ao s v) = ds_heap_len s.
Proof. intros. reflexivity. Qed.
Lemma cao_heap_max : forall s v, ds_heap_max (cset_ao s v) = ds_heap_max s.
Proof. intros. reflexivity. Qed.
Lemma cao_depth : forall s v, ds_depth (cset_ao s v) = ds_depth s.
Proof. intros. reflexivity. Qed.
Lemma cao_lit_bufsize : forall s v, ds_lit_bufsize (cset_ao s v) = ds_lit_bufsize s.
Proof. intros. reflexivity. Qed.
Lemma cao_sym_next : forall s v, ds_sym_next (cset_ao s v) = ds_sym_next s.
Proof. intros. reflexivity. Qed.
Lemma cao_sym_end : forall s v, ds_sym_end (cset_ao s v) = ds_sym_end s.
Proof. intros. reflexivity. Qed.
Lemma cao_opt_len : forall s v, ds_opt_len (cset_ao s v) = ds_opt_len s.
Proof. intros. reflexivity. Qed.
Lemma cao_static_len : forall s v, ds_static_len (cset_ao s v) = ds_static_len s.
Proof. intros. reflexivity. Qed.
Lemma cao_matches : forall s v, ds_matches (cset_ao s v) = ds_matches s.
Proof. intros. reflexivity. Qed.
Lemma cao_insert : forall s v, ds_insert (cset_ao s v) = ds_insert s.
Proof. intros. reflexivity. Qed.
Lemma cao_bi_buf : forall s v, ds_bi_buf (cset_ao s v) = ds_bi_buf s.
Proof. intros. reflexivity. Qed.
Lemma cao_bi_valid : forall s v, ds_bi_valid (cset_ao s v) = ds_bi_valid s.
Proof. intros. reflexivity. Qed.
Lemma cao_high_water : forall s v, ds_high_water (cset_ao s v) = ds_high_water s.
Proof. intros. reflexivity. Qed.
Lemma cao_self_blk : forall s v, ds_self_blk (cset_ao s v) = ds_self_blk s.
Proof. intros. reflexivity. Qed.
Lemma cao_window_blk : forall s v, ds_window_blk (cset_ao s v) = ds_window_blk s.
Proof. intros. reflexivity. Qed.
Lemma cao_prev_blk : forall s v, ds_prev_blk (cset_ao s v) = ds_prev_blk s.
Proof. intros. reflexivity. Qed.
Lemma cao_head_blk : forall s v, ds_head_blk (cset_ao s v) = ds_head_blk s.
Proof. intros. reflexivity. Qed.
Lemma cao_pending_buf_blk : forall s v, ds_pending_buf_blk (cset_ao s v) = ds_pending_buf_blk s.
Proof. intros. reflexivity. Qed.
Lemma cao_strm : forall s v, ds_strm (cset_ao s v) = cset_avail_out (ds_strm s) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_input : forall st v, cs_input (cset_avail_out st v) = cs_input st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_input : forall st v w, cset_input (cset_avail_out st v) w = cset_avail_out (cset_input st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_next_in : forall st v, cs_next_in (cset_avail_out st v) = cs_next_in st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_next_in : forall st v w, cset_next_in (cset_avail_out st v) w = cset_avail_out (cset_next_in st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_avail_in : forall st v, cs_avail_in (cset_avail_out st v) = cs_avail_in st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_avail_in : forall st v w, cset_avail_in (cset_avail_out st v) w = cset_avail_out (cset_avail_in st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_out_rev : forall st v, cs_out_rev (cset_avail_out st v) = cs_out_rev st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_out_rev : forall st v w, cset_out_rev (cset_avail_out st v) w = cset_avail_out (cset_out_rev st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_total_in : forall st v, cs_total_in (cset_avail_out st v) = cs_total_in st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_total_in : forall st v w, cset_total_in (cset_avail_out st v) w = cset_avail_out (cset_total_in st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_total_out : forall st v, cs_total_out (cset_avail_out st v) = cs_total_out st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_total_out : forall st v w, cset_total_out (cset_avail_out st v) w = cset_avail_out (cset_total_out st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_msg : forall st v, cs_msg (cset_avail_out st v) = cs_msg st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_msg : forall st v w, cset_msg (cset_avail_out st v) w = cset_avail_out (cset_msg st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_data_type : forall st v, cs_data_type (cset_avail_out st v) = cs_data_type st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_data_type : forall st v w, cset_data_type (cset_avail_out st v) w = cset_avail_out (cset_data_type st w) v.
Proof. intros. reflexivity. Qed.
Lemma cao_cs_adler : forall st v, cs_adler (cset_avail_out st v) = cs_adler st.
Proof. intros. reflexivity. Qed.
Lemma cao_cset_adler : forall st v w, cset_adler (cset_avail_out st v) w = cset_avail_out (cset_adler st w) v.
Proof. intros. reflexivity. Qed.





Lemma set_strm_cao : forall s v st, set_strm (cset_ao s v) (cset_avail_out st v) = cset_ao (set_strm s st) v.
Proof. intros. reflexivity. Qed.
Lemma update_hash_cao : forall s v h c, update_hash (cset_ao s v) h c = update_hash s h c.
Proof. intros. reflexivity. Qed.
Lemma deflateStateCheck_cao : forall s v, deflateStateCheck (cset_ao s v) = deflateStateCheck s.
Proof. intros. reflexivity. Qed.





Lemma slide_hash_SDK : forall s, SDK s (slide_hash s).
Proof. intros s. unfold slide_hash. eapply SDK_trans; [apply SDK_head | apply SDK_prev]. Qed.

Lemma clear_hash_SDK : forall s, SDK s (clear_hash s).
Proof. intros s. unfold clear_hash. eapply SDK_trans; [apply SDK_head | apply SDK_head]. Qed.

Ltac sdk1 :=
  lazymatch goal with
  | |- SDK ?s ?s => apply SDK_refl
  | |- SDK ?s (if ?b then _ else _) => apply SDK_if
  | |- SDK ?s (set_wrap ?t ?v) => apply (SDK_trans s t); [| apply SDK_wrap]
  | |- SDK ?s (set_window ?t ?v) => apply (SDK_trans s t); [| apply SDK_window]
  | |- SDK ?s (set_prev ?t ?v) => apply (SDK_trans s t); [| apply SDK_prev]
  | |- SDK ?s (set_head ?t ?v) => apply (SDK_trans s t); [| apply SDK_head]
  | |- SDK ?s (set_ins_h ?t ?v) => apply (SDK_trans s t); [| apply SDK_ins_h]
  | |- SDK ?s (set_block_start ?t ?v) => apply (SDK_trans s t); [| apply SDK_block_start]
  | |- SDK ?s (set_match_length ?t ?v) => apply (SDK_trans s t); [| apply SDK_match_length]
  | |- SDK ?s (set_match_available ?t ?v) => apply (SDK_trans s t); [| apply SDK_match_available]
  | |- SDK ?s (set_strstart ?t ?v) => apply (SDK_trans s t); [| apply SDK_strstart]
  | |- SDK ?s (set_match_start ?t ?v) => apply (SDK_trans s t); [| apply SDK_match_start]
  | |- SDK ?s (set_lookahead ?t ?v) => apply (SDK_trans s t); [| apply SDK_lookahead]
  | |- SDK ?s (set_prev_length ?t ?v) => apply (SDK_trans s t); [| apply SDK_prev_length]
  | |- SDK ?s (set_insert ?t ?v) => apply (SDK_trans s t); [| apply SDK_insert]
  | |- SDK ?s (set_high_water ?t ?v) => apply (SDK_trans s t); [| apply SDK_high_water]
  | |- SDK ?s (set_strm ?t ?v) => apply (SDK_trans s t); [| apply SDK_strm]
  | |- SDK ?s (slide_hash ?t) => apply (SDK_trans s t); [| apply slide_hash_SDK]
  | |- SDK ?s (clear_hash ?t) => apply (SDK_trans s t); [| apply clear_hash_SDK]
  end.
Ltac sdk := repeat sdk1.

Lemma read_buf_SDK : forall s off more, SDK s (fst (read_buf s (RB_window off) more)).
Proof.
  intros s off more. unfold read_buf. cbv zeta.
  destruct (_ =? 0); [apply SDK_refl|]. cbn [fst]. sdk.
Qed.

Lemma fill_window_insert_SDK : forall n s str, SDK s (fill_window_insert n s str).
Proof.
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [apply SDK_refl|].
  destruct (negb _); [|apply SDK_refl]. cbv zeta.
  destruct (_ <? _); [sdk|].
  match goal with |- SDK _ (fill_window_insert _ ?t _) => apply (SDK_trans s t); [sdk | apply IH] end.
Qed.

Lemma fill_window_body_SDK : forall s ws, SDK s (fst (fill_window_body s ws)).
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSafe ()) [] "p%1p%2p'2g0000S10g001TS11g0022S12g002OS13f0g002lS14g003If1O1g004gO2O2g006IS15f1O1O2S16g007iS17Q17g008IS18f3g00:0S19Q10Q17g00:MS1:Q10Q11Q1:Q10Q17O2S1;Q17Q1:Q10Q11O2S1<f0g00:mS1=Q10Q11g00;MS1>Q17Q10g00<iS1?Q15g00=FS1@g00>jS1Ag00@KS1Bg00AoS1Cf3g00CNS1DQ11g00DeS1Ef3O1g00FCS1FQ1Ef3O1f2g00FaS1GQ14f2Q1GQ14Q14g00H6S1Hf3O1g00IYS1If3O1O2Q15f3O1O2O1S1JO2O1O6S1KO2S1LQ1GQ14g00K:S1MQ1LO1f2O2O1S1NO2S1OQ14Q15Q1OO1f2O2S1PO2S1QQ14g00L]S1RQ1QO1f2O2S1SO2S1TO1S1Ug00N@S1VQ1TO1O2S1Wg00O^S1XQ1TQ1UO2S1YQ1Tn0100000020101S1ZO1S1[Q1GQ13Q1Jf2O2O1S1\O4Q1=Q10Q11f3Q1JO4n0100000020100Q17Q1;g00Q=S1]g00QZS1^g00S:S1_f1O1O1Q1FO2Q1=Q10Q17f1g00TVS1`O4Q1:Q10Q11Q1;g00U6S1af1g00VPS1bQ13Q15f1O1Q1If1O1O2O1f0O3Q1=Q10Q17Q17Q10Q12g00WjS1cQ13Q1Ig00YHS1df1Q13Q1If1O1f0O2O2S1eO1Q1VQ1eO1S1fO2O2g00ZjS1gg00\NS1hQ1Vg00\nS1iQ1iQ1eg00^LS1jQ11Q1EQ1eO1Q14Q15Q1eO1Q1fO2S1kO3O2S1lg00_bS1mQ1lg00a?S1nQ1lO1Q1jQ11Q1EQ1lO1Q13Q1kg00b\S1og00c:S1pO1O2O3O3O2S1qO1O1Q1qQ1kO3Q1en0100000020100g00c_S1rO4S1si201xi211si221nn2001120000121121122n0100000020001S1ti234moren2001120000121121123O3O2f0Q1]Q1^Q1_Q1>Q17Q10Q1?Q15Q1@Q1AQ1BQ1Cf2Q1DQ11Q1Ef2O1Q1FQ1Ef2O1f1Q1GQ14f1Q1GQ14Q14Q1Hf2O1Q1If2O1O2Q15f2O1O2O1O2O1O6O2S1uQ1GQ14Q1MQ1uO1f1O2O1O2S1vQ14Q15Q1vO1f1O2O2S1wQ14Q1RQ1wO1f1O2O2S1xO1S1yQ1VQ1xO1O2Q1XQ1xQ1yO2Q1xn0100000020101O1O1O1Q1FO2Q17Q17Q18f4Q19Q10Q17Q17Q1;f0Q1=Q10Q17Q1>Q17Q10Q1?Q15Q1@Q1AQ1BQ1Cf4Q1DQ11Q1Ef4O1Q1FQ1Ef4O1f3Q1GQ14f3Q1GQ14Q14Q1Hf4O1Q1If4O1O2Q15f4O1O2O1S1zO2O1O6O2S1{Q1GQ14Q1MQ1{O1f3O2O1O2S1|Q14Q15Q1|O1f3O2O2S1}Q14Q1RQ1}O1f3O2O2S1~O1S20Q1VQ1~O1O2Q1XQ1~Q20O2Q1~n0100000020101O1S21Q1`O4Q1:Q10Q11Q1;Q1aQ21Q1bQ13Q15Q21O1Q1IQ21O1O2O1Q1GQ13Q1zf3O2O1O3S22Q1sn2001120000121121122n0100000020101O3O2f0g00d?S23f3Q1ZQ1[g00elS24f3Q1WQ1YQ1TQ23f3Q1TQ1YQ23f3Q1QQ1TQ23f3Q1OQ1QQ23f3Q1LQ1OQ23f3f3Q1Lg00gVS25f3O1g00iBS26f3Q1KO2O5g00k0S27Q1LQ1NO2O5g00lcS28Q1OQ1PO2O5g00nSS29Q1QQ1SO2O5S2:g010FS2;Q1TQ1UO2O5Q2:O6g0124S2<Q1ZO1O5Q18f3Q19Q10Q17Q1=Q10Q17Q1[Q1`O4O3O2eg013fS2=Q1[Q13Q15Q1[O1Q1IQ1[O1O2S2>Q1\O3Q18Q1[Q19Q10Q11Q1aQ1[Q1bQ2>O1Q1\O3O3O2Q22Q1<Q1:Q10Q11Q18Q1>Q17Q10Q1?Q15Q1@Q1AQ1BQ1Cf6Q1DQ11Q1Ef6O1Q1FQ1Ef6O1f5Q1GQ14f5Q1GQ14Q14Q1Hf6O1Q1If6O1O2Q15f6O1O2O1O2O1O6O2S2?Q1GQ14Q1MQ2?O1f5O2O1O2S2@Q14Q15Q2@O1f5O2O2S2AQ14Q1RQ2AO1f5O2O2S2BO1S2CQ1VQ2BO1O2Q1XQ2BQ2CO2Q2Bn0100000020101O1Q19Q10Q11f0O3S2DO2Q18f7Q19Q10Q17Q1:Q10Q11Q1;f1Q1sn2001120000121121122O3O2S2Ei242HRpB1124f0Q10Q11Q18Q1>Q17Q10Q1?Q15Q1@Q1AQ1BQ1Cf9Q1DQ11Q1Ef9O1Q1FQ1Ef9O1f8Q1GQ14f8Q1GQ14Q14Q1Hf9O1Q1If9O1O2Q15f9O1O2O1O2O1O6O2S2FQ1GQ14Q1MQ2FO1f8O2O1O2S2GQ14Q15Q2GO1f8O2O2S2HQ14Q1RQ2HO1f8O2O2S2IO1S2JQ1VQ2IO1O2Q1XQ2IQ2JO2Q2In0100000020101O1Q19Q10Q11Q1=Q10Q11f1f0O4O3S2KO2Q23f:f2Q17Q10Q12Q1cQ13Q1IQ1df2Q13Q1If2O1f1O2S2LO2S2MO1Q1VQ2MO1S2NO2O2S2OQ1gQ1hQ1VQ1iQ1iQ2MQ1jQ11Q1EQ2MO1Q14Q15Q2MO1Q2NO2S2PO3S2QO2S2RQ1mQ2RQ1nQ2RO1Q1jQ11Q1EQ2RO1Q13Q2PQ1oQ1pO1O2O3O3S2SO2S2TO1O1S2UQ2TQ2PO3S2VQ2Mn0100000020100S2WQ23f:Q1>Q17Q10Q1?Q15Q1@Q1AQ1BQ1Cf:Q1DQ11Q1Ef:O1Q1FQ1Ef:O1f9Q1GQ14f9Q1GQ14Q14Q1Hf:O1Q1If:O1O2Q15f:O1O2O1O2O1O6S2XO2S2YQ1GQ14Q1MQ2YO1f9O2O1S2ZO2S2[Q14Q15Q2[O1f9O2S2\O2S2]Q14Q1RQ2]O1f9O2S2^O2S2_O1S2`Q1VQ2_O1O2S2aQ1XQ2_Q2`O2S2bQ2_n0100000020101S2cO1S2df2Q23f:Q2cQ2dQ24f:Q2aQ2bQ2_Q23f:Q2_Q2bQ23f:Q2]Q2_Q23f:Q2[Q2]Q23f:Q2YQ2[Q23f:f:Q2YQ25f:O1Q26f:Q2XO2O5Q27Q2YQ2ZO2O5Q28Q2[Q2\O2O5Q29Q2]Q2^O2O5S2eQ2;Q2_Q2`O2O5Q2eO6Q2<Q2cO1O5f0O5Q24f2Q2OQ2VQ2MQ23f2Q2TQ2VQ23f2Q2RQ2TQ23f2Q2MQ2RQ23f2f2Q2MQ25f2O1g015Vf2Q2LO2O5S2fg017GS2gQ2MQ2QO2O5Q2gQ2RQ2SO2O5g0194Q2UQ2TQ2PO3O5Q2fO6S2hO5Q18f:Q19Q10Q17Q1=Q10Q17Q2WQ1rO4O3O2S2iepB0124pB0122i252s2pB0125f1f0O2i261pi271di281zn2001126010121127128f1O1pB2126pB2124i291bn0112901020101pB2129Q1]Q1^Q1_f2O1O1Q1FO2Q17Q17Q18f4Q19Q10Q17Q17Q1;f0Q1=Q10Q17f4Q1`O4Q1:Q10Q11Q1;Q1af4Q1bQ13Q15f4O1Q1If4O1O2O1Q1zO3S2jQ1sn2001120000121121122n0100000020001O3O2f0Q25f3O1Q18f3Q19Q10Q17Q1=Q10Q17f3Q1`O4O3O2eQ2=f3Q13Q15f3O1Q1If3O1O2S2kQ1JO3Q18f3Q19Q10Q11Q1af3Q1bQ2kO1Q1JO3O3O2Q2jQ1<Q1:Q10Q11Q18f6Q2DO2Q2EpB1124f0Q10Q11Q18f9Q2KO2Q23f:f2Q2Wf0Q2hO5Q2iepB0124pB0122pB0125f1f0O2n2001126010121127128f1O1pB2126pB2124n0112901020001pB2129n0112901020101pB2129Q18f1Q19Q10Q17Q1:Q10Q11Q1;Q17Q1<Q16Q1=Q10Q11Q1>Q17Q10Q1?Q15Q1@Q1AQ1BQ1Cf1Q1DQ11Q1Ef1O1Q1FQ1Ef1O1f0Q1GQ14f0Q1GQ14Q14Q1Hf1O1Q1If1O1O2Q15f1O1O2O1S2lO2O1O6O2S2mQ1GQ14Q1MQ2mO1f0O2O1O2S2nQ14Q15Q2nO1f0O2O2S2oQ14Q1RQ2oO1f0O2O2S2pO1S2qQ1VQ2pO1O2Q1XQ2pQ2qO2Q2pn0100000020101O1Q1GQ13Q2lf0O2O1O4Q1=Q10Q11f1Q2lO4n0100000020100Q1tn2001120000121121123O3O2eQ18f1Q19Q10Q17g01:nf1f0O2O3O2ei2:2wspB012:pB0121o").
Qed.

Lemma fill_window_loop_SDK : forall f s ws, SDK s (fill_window_loop f s ws).
Proof.
  induction f as [|f IH]; intros s ws; cbn [fill_window_loop]; [apply SDK_refl|].
  pose proof (fill_window_body_SDK s ws) as HB. destruct (fill_window_body s ws) as [s1 brk]. cbn [fst] in HB.
  destruct brk; [exact HB|]. destruct (_ && _); [|exact HB].
  apply (SDK_trans s s1); [exact HB | apply IH].
Qed.

Lemma fill_window_high_SDK : forall s, SDK s (fill_window_high s).
Proof.
  intros s. unfold fill_window_high. cbv zeta.
  destruct (_ <? ds_window_size s); [|apply SDK_refl].
  destruct (_ <? ds_strstart s + ds_lookahead s); [sdk|].
  destruct (_ <? _); [sdk | apply SDK_refl].
Qed.

Lemma fill_window_SDK : forall s, SDK s (fill_window s).
Proof.
  intros s. unfold fill_window. cbv zeta.
  eapply SDK_trans; [apply fill_window_loop_SDK | apply fill_window_high_SDK].
Qed.

Lemma setdict_inner_SDK : forall f s str n, SDK s (fst (setdict_inner f s str n)).
Proof.
  induction f as [|f IH]; intros s str n; cbn [setdict_inner]; [apply SDK_refl|]. cbv zeta.
  destruct (negb _).
  - match goal with |- SDK _ (fst (setdict_inner _ ?t ?a ?b)) => apply (SDK_trans s t); [sdk | apply IH] end.
  - cbn [fst]. sdk.
Qed.

Lemma setdict_outer_SDK : forall f s, SDK s (setdict_outer f s).
Proof.
  induction f as [|f IH]; intros s; cbn [setdict_outer]; [apply SDK_refl|]. cbv zeta.
  destruct (_ <=? _); [|apply SDK_refl].
  pose proof (setdict_inner_SDK (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s) (ds_lookahead s - (MIN_MATCH - 1))) as HI.
  destruct (setdict_inner _ s _ _) as [s1 str1]. cbn [fst] in HI.
  eapply SDK_trans; [| apply IH]. eapply SDK_trans; [| apply fill_window_SDK]. sdk. exact HI.
Qed.






Lemma slide_hash_cao : forall s v, slide_hash (cset_ao s v) = cset_ao (slide_hash s) v.
Proof. intros. reflexivity. Qed.
Lemma clear_hash_cao : forall s v, clear_hash (cset_ao s v) = cset_ao (clear_hash s) v.
Proof. intros. reflexivity. Qed.


Ltac cao1 :=
  match goal with
  | |- context [ds_status (cset_ao ?s ?v)] => rewrite (cao_status s v)
  | |- context [ds_pending_buf (cset_ao ?s ?v)] => rewrite (cao_pending_buf s v)
  | |- context [ds_pending_buf_size (cset_ao ?s ?v)] => rewrite (cao_pending_buf_size s v)
  | |- context [ds_pending_out (cset_ao ?s ?v)] => rewrite (cao_pending_out s v)
  | |- context [ds_pending (cset_ao ?s ?v)] => rewrite (cao_pending s v)
  | |- context [ds_wrap (cset_ao ?s ?v)] => rewrite (cao_wrap s v)
  | |- context [ds_gzhead (cset_ao ?s ?v)] => rewrite (cao_gzhead s v)
  | |- context [ds_gzindex (cset_ao ?s ?v)] => rewrite (cao_gzindex s v)
  | |- context [ds_method (cset_ao ?s ?v)] => rewrite (cao_method s v)
  | |- context [ds_last_flush (cset_ao ?s ?v)] => rewrite (cao_last_flush s v)
  | |- context [ds_w_size (cset_ao ?s ?v)] => rewrite (cao_w_size s v)
  | |- context [ds_w_bits (cset_ao ?s ?v)] => rewrite (cao_w_bits s v)
  | |- context [ds_w_mask (cset_ao ?s ?v)] => rewrite (cao_w_mask s v)
  | |- context [ds_window (cset_ao ?s ?v)] => rewrite (cao_window s v)
  | |- context [ds_window_size (cset_ao ?s ?v)] => rewrite (cao_window_size s v)
  | |- context [ds_prev (cset_ao ?s ?v)] => rewrite (cao_prev s v)
  | |- context [ds_head (cset_ao ?s ?v)] => rewrite (cao_head s v)
  | |- context [ds_ins_h (cset_ao ?s ?v)] => rewrite (cao_ins_h s v)
  | |- context [ds_hash_size (cset_ao ?s ?v)] => rewrite (cao_hash_size s v)
  | |- context [ds_hash_bits (cset_ao ?s ?v)] => rewrite (cao_hash_bits s v)
  | |- context [ds_hash_mask (cset_ao ?s ?v)] => rewrite (cao_hash_mask s v)
  | |- context [ds_hash_shift (cset_ao ?s ?v)] => rewrite (cao_hash_shift s v)
  | |- context [ds_block_start (cset_ao ?s ?v)] => rewrite (cao_block_start s v)
  | |- context [ds_match_length (cset_ao ?s ?v)] => rewrite (cao_match_length s v)
  | |- context [ds_prev_match (cset_ao ?s ?v)] => rewrite (cao_prev_match s v)
  | |- context [ds_match_available (cset_ao ?s ?v)] => rewrite (cao_match_available s v)
  | |- context [ds_strstart (cset_ao ?s ?v)] => rewrite (cao_strstart s v)
  | |- context [ds_match_start (cset_ao ?s ?v)] => rewrite (cao_match_start s v)
  | |- context [ds_lookahead (cset_ao ?s ?v)] => rewrite (cao_lookahead s v)
  | |- context [ds_prev_length (cset_ao ?s ?v)] => rewrite (cao_prev_length s v)
  | |- context [ds_max_chain_length (cset_ao ?s ?v)] => rewrite (cao_max_chain_length s v)
  | |- context [ds_max_lazy_match (cset_ao ?s ?v)] => rewrite (cao_max_lazy_match s v)
  | |- context [ds_level (cset_ao ?s ?v)] => rewrite (cao_level s v)
  | |- context [ds_strategy (cset_ao ?s ?v)] => rewrite (cao_strategy s v)
  | |- context [ds_good_match (cset_ao ?s ?v)] => rewrite (cao_good_match s v)
  | |- context [ds_nice_match (cset_ao ?s ?v)] => rewrite (cao_nice_match s v)
  | |- context [ds_dyn_ltree_fc (cset_ao ?s ?v)] => rewrite (cao_dyn_ltree_fc s v)
  | |- context [ds_dyn_ltree_dl (cset_ao ?s ?v)] => rewrite (cao_dyn_ltree_dl s v)
  | |- context [ds_dyn_dtree_fc (cset_ao ?s ?v)] => rewrite (cao_dyn_dtree_fc s v)
  | |- context [ds_dyn_dtree_dl (cset_ao ?s ?v)] => rewrite (cao_dyn_dtree_dl s v)
  | |- context [ds_bl_tree_fc (cset_ao ?s ?v)] => rewrite (cao_bl_tree_fc s v)
  | |- context [ds_bl_tree_dl (cset_ao ?s ?v)] => rewrite (cao_bl_tree_dl s v)
  | |- context [ds_l_max_code (cset_ao ?s ?v)] => rewrite (cao_l_max_code s v)
  | |- context [ds_d_max_code (cset_ao ?s ?v)] => rewrite (cao_d_max_code s v)
  | |- context [ds_bl_max_code (cset_ao ?s ?v)] => rewrite (cao_bl_max_code s v)
  | |- context [ds_bl_count (cset_ao ?s ?v)] => rewrite (cao_bl_count s v)
  | |- context [ds_heap (cset_ao ?s ?v)] => rewrite (cao_heap s v)
  | |- context [ds_heap_len (cset_ao ?s ?v)] => rewrite (cao_heap_len s v)
  | |- context [ds_heap_max (cset_ao ?s ?v)] => rewrite (cao_heap_max s v)
  | |- context [ds_depth (cset_ao ?s ?v)] => rewrite (cao_depth s v)
  | |- context [ds_lit_bufsize (cset_ao ?s ?v)] => rewrite (cao_lit_bufsize s v)
  | |- context [ds_sym_next (cset_ao ?s ?v)] => rewrite (cao_sym_next s v)
  | |- context [ds_sym_end (cset_ao ?s ?v)] => rewrite (cao_sym_end s v)
  | |- context [ds_opt_len (cset_ao ?s ?v)] => rewrite (cao_opt_len s v)
  | |- context [ds_static_len (cset_ao ?s ?v)] => rewrite (cao_static_len s v)
  | |- context [ds_matches (cset_ao ?s ?v)] => rewrite (cao_matches s v)
  | |- context [ds_insert (cset_ao ?s ?v)] => rewrite (cao_insert s v)
  | |- context [ds_bi_buf (cset_ao ?s ?v)] => rewrite (cao_bi_buf s v)
  | |- context [ds_bi_valid (cset_ao ?s ?v)] => rewrite (cao_bi_valid s v)
  | |- context [ds_high_water (cset_ao ?s ?v)] => rewrite (cao_high_water s v)
  | |- context [ds_self_blk (cset_ao ?s ?v)] => rewrite (cao_self_blk s v)
  | |- context [ds_window_blk (cset_ao ?s ?v)] => rewrite (cao_window_blk s v)
  | |- context [ds_prev_blk (cset_ao ?s ?v)] => rewrite (cao_prev_blk s v)
  | |- context [ds_head_blk (cset_ao ?s ?v)] => rewrite (cao_head_blk s v)
  | |- context [ds_pending_buf_blk (cset_ao ?s ?v)] => rewrite (cao_pending_buf_blk s v)
  | |- context [ds_strm (cset_ao ?s ?v)] => rewrite (cao_strm s v)
  | |- context [cs_input (cset_avail_out ?st ?v)] => rewrite (cao_cs_input st v)
  | |- context [cs_next_in (cset_avail_out ?st ?v)] => rewrite (cao_cs_next_in st v)
  | |- context [cs_avail_in (cset_avail_out ?st ?v)] => rewrite (cao_cs_avail_in st v)
  | |- context [cs_out_rev (cset_avail_out ?st ?v)] => rewrite (cao_cs_out_rev st v)
  | |- context [cs_total_in (cset_avail_out ?st ?v)] => rewrite (cao_cs_total_in st v)
  | |- context [cs_total_out (cset_avail_out ?st ?v)] => rewrite (cao_cs_total_out st v)
  | |- context [cs_msg (cset_avail_out ?st ?v)] => rewrite (cao_cs_msg st v)
  | |- context [cs_data_type (cset_avail_out ?st ?v)] => rewrite (cao_cs_data_type st v)
  | |- context [cs_adler (cset_avail_out ?st ?v)] => rewrite (cao_cs_adler st v)
  | |- context [set_status (cset_ao ?s ?v) ?w] => rewrite (cao_set_status s v w)
  | |- context [set_pending_buf (cset_ao ?s ?v) ?w] => rewrite (cao_set_pending_buf s v w)
  | |- context [set_pending_buf_size (cset_ao ?s ?v) ?w] => rewrite (cao_set_pending_buf_size s v w)
  | |- context [set_pending_out (cset_ao ?s ?v) ?w] => rewrite (cao_set_pending_out s v w)
  | |- context [set_pending (cset_ao ?s ?v) ?w] => rewrite (cao_set_pending s v w)
  | |- context [set_wrap (cset_ao ?s ?v) ?w] => rewrite (cao_set_wrap s v w)
  | |- context [set_gzhead (cset_ao ?s ?v) ?w] => rewrite (cao_set_gzhead s v w)
  | |- context [set_gzindex (cset_ao ?s ?v) ?w] => rewrite (cao_set_gzindex s v w)
  | |- context [set_method (cset_ao ?s ?v) ?w] => rewrite (cao_set_method s v w)
  | |- context [set_last_flush (cset_ao ?s ?v) ?w] => rewrite (cao_set_last_flush s v w)
  | |- context [set_w_size (cset_ao ?s ?v) ?w] => rewrite (cao_set_w_size s v w)
  | |- context [set_w_bits (cset_ao ?s ?v) ?w] => rewrite (cao_set_w_bits s v w)
  | |- context [set_w_mask (cset_ao ?s ?v) ?w] => rewrite (cao_set_w_mask s v w)
  | |- context [set_window (cset_ao ?s ?v) ?w] => rewrite (cao_set_window s v w)
  | |- context [set_window_size (cset_ao ?s ?v) ?w] => rewrite (cao_set_window_size s v w)
  | |- context [set_prev (cset_ao ?s ?v) ?w] => rewrite (cao_set_prev s v w)
  | |- context [set_head (cset_ao ?s ?v) ?w] => rewrite (cao_set_head s v w)
  | |- context [set_ins_h (cset_ao ?s ?v) ?w] => rewrite (cao_set_ins_h s v w)
  | |- context [set_hash_size (cset_ao ?s ?v) ?w] => rewrite (cao_set_hash_size s v w)
  | |- context [set_hash_bits (cset_ao ?s ?v) ?w] => rewrite (cao_set_hash_bits s v w)
  | |- context [set_hash_mask (cset_ao ?s ?v) ?w] => rewrite (cao_set_hash_mask s v w)
  | |- context [set_hash_shift (cset_ao ?s ?v) ?w] => rewrite (cao_set_hash_shift s v w)
  | |- context [set_block_start (cset_ao ?s ?v) ?w] => rewrite (cao_set_block_start s v w)
  | |- context [set_match_length (cset_ao ?s ?v) ?w] => rewrite (cao_set_match_length s v w)
  | |- context [set_prev_match (cset_ao ?s ?v) ?w] => rewrite (cao_set_prev_match s v w)
  | |- context [set_match_available (cset_ao ?s ?v) ?w] => rewrite (cao_set_match_available s v w)
  | |- context [set_strstart (cset_ao ?s ?v) ?w] => rewrite (cao_set_strstart s v w)
  | |- context [set_match_start (cset_ao ?s ?v) ?w] => rewrite (cao_set_match_start s v w)
  | |- context [set_lookahead (cset_ao ?s ?v) ?w] => rewrite (cao_set_lookahead s v w)
  | |- context [set_prev_length (cset_ao ?s ?v) ?w] => rewrite (cao_set_prev_length s v w)
  | |- context [set_max_chain_length (cset_ao ?s ?v) ?w] => rewrite (cao_set_max_chain_length s v w)
  | |- context [set_max_lazy_match (cset_ao ?s ?v) ?w] => rewrite (cao_set_max_lazy_match s v w)
  | |- context [set_level (cset_ao ?s ?v) ?w] => rewrite (cao_set_level s v w)
  | |- context [set_strategy (cset_ao ?s ?v) ?w] => rewrite (cao_set_strategy s v w)
  | |- context [set_good_match (cset_ao ?s ?v) ?w] => rewrite (cao_set_good_match s v w)
  | |- context [set_nice_match (cset_ao ?s ?v) ?w] => rewrite (cao_set_nice_match s v w)
  | |- context [set_dyn_ltree_fc (cset_ao ?s ?v) ?w] => rewrite (cao_set_dyn_ltree_fc s v w)
  | |- context [set_dyn_ltree_dl (cset_ao ?s ?v) ?w] => rewrite (cao_set_dyn_ltree_dl s v w)
  | |- context [set_dyn_dtree_fc (cset_ao ?s ?v) ?w] => rewrite (cao_set_dyn_dtree_fc s v w)
  | |- context [set_dyn_dtree_dl (cset_ao ?s ?v) ?w] => rewrite (cao_set_dyn_dtree_dl s v w)
  | |- context [set_bl_tree_fc (cset_ao ?s ?v) ?w] => rewrite (cao_set_bl_tree_fc s v w)
  | |- context [set_bl_tree_dl (cset_ao ?s ?v) ?w] => rewrite (cao_set_bl_tree_dl s v w)
  | |- context [set_l_max_code (cset_ao ?s ?v) ?w] => rewrite (cao_set_l_max_code s v w)
  | |- context [set_d_max_code (cset_ao ?s ?v) ?w] => rewrite (cao_set_d_max_code s v w)
  | |- context [set_bl_max_code (cset_ao ?s ?v) ?w] => rewrite (cao_set_bl_max_code s v w)
  | |- context [set_bl_count (cset_ao ?s ?v) ?w] => rewrite (cao_set_bl_count s v w)
  | |- context [set_heap (cset_ao ?s ?v) ?w] => rewrite (cao_set_heap s v w)
  | |- context [set_heap_len (cset_ao ?s ?v) ?w] => rewrite (cao_set_heap_len s v w)
  | |- context [set_heap_max (cset_ao ?s ?v) ?w] => rewrite (cao_set_heap_max s v w)
  | |- context [set_depth (cset_ao ?s ?v) ?w] => rewrite (cao_set_depth s v w)
  | |- context [set_lit_bufsize (cset_ao ?s ?v) ?w] => rewrite (cao_set_lit_bufsize s v w)
  | |- context [set_sym_next (cset_ao ?s ?v) ?w] => rewrite (cao_set_sym_next s v w)
  | |- context [set_sym_end (cset_ao ?s ?v) ?w] => rewrite (cao_set_sym_end s v w)
  | |- context [set_opt_len (cset_ao ?s ?v) ?w] => rewrite (cao_set_opt_len s v w)
  | |- context [set_static_len (cset_ao ?s ?v) ?w] => rewrite (cao_set_static_len s v w)
  | |- context [set_matches (cset_ao ?s ?v) ?w] => rewrite (cao_set_matches s v w)
  | |- context [set_insert (cset_ao ?s ?v) ?w] => rewrite (cao_set_insert s v w)
  | |- context [set_bi_buf (cset_ao ?s ?v) ?w] => rewrite (cao_set_bi_buf s v w)
  | |- context [set_bi_valid (cset_ao ?s ?v) ?w] => rewrite (cao_set_bi_valid s v w)
  | |- context [set_high_water (cset_ao ?s ?v) ?w] => rewrite (cao_set_high_water s v w)
  | |- context [set_self_blk (cset_ao ?s ?v) ?w] => rewrite (cao_set_self_blk s v w)
  | |- context [set_window_blk (cset_ao ?s ?v) ?w] => rewrite (cao_set_window_blk s v w)
  | |- context [set_prev_blk (cset_ao ?s ?v) ?w] => rewrite (cao_set_prev_blk s v w)
  | |- context [set_head_blk (cset_ao ?s ?v) ?w] => rewrite (cao_set_head_blk s v w)
  | |- context [set_pending_buf_blk (cset_ao ?s ?v) ?w] => rewrite (cao_set_pending_buf_blk s v w)
  | |- context [cset_input (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_input st v w)
  | |- context [cset_next_in (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_next_in st v w)
  | |- context [cset_avail_in (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_avail_in st v w)
  | |- context [cset_out_rev (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_out_rev st v w)
  | |- context [cset_total_in (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_total_in st v w)
  | |- context [cset_total_out (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_total_out st v w)
  | |- context [cset_msg (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_msg st v w)
  | |- context [cset_data_type (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_data_type st v w)
  | |- context [cset_adler (cset_avail_out ?st ?v) ?w] => rewrite (cao_cset_adler st v w)
  | |- context [set_strm (cset_ao ?s ?v) (cset_avail_out ?st ?v)] => rewrite (set_strm_cao s v st)
  | |- context [update_hash (cset_ao ?s ?v) ?h ?c] => rewrite (update_hash_cao s v h c)
  | |- context [deflateStateCheck (cset_ao ?s ?v)] => rewrite (deflateStateCheck_cao s v)
  | |- context [slide_hash (cset_ao ?s ?v)] => rewrite (slide_hash_cao s v)
  | |- context [clear_hash (cset_ao ?s ?v)] => rewrite (clear_hash_cao s v)
  end.
Ltac cao := repeat cao1.




Lemma read_buf_cao : forall s v off more,
  read_buf (cset_ao s v) (RB_window off) more
  = (cset_ao (fst (read_buf s (RB_window off) more)) v, snd (read_buf s (RB_window off) more)).
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSafe ()) [] "p%1p%2p%3p%4p'2g0000S10g001TS11Q11Q11g01<PS12g01<nS13g00DeS14f3O1Q13g01>@S15g00:MQ10Q11O2S16g007iS17Q16g00Q=S18Q17Q11g00<iS19f1g00QZS1:g00S:S1;g01>ZS1<f4f3O2S1=O1S1>O1S1?O2f1Q1?n0100000020000S1@g00FCS1AO2g00:mS1BQ10Q11Q1=Q1AO4S1CQ1BQ10Q11g01@ES1Dg00AoS1EQ1=g01AbS1FQ11f0f2g01C8S1GQ11g01DPS1Hg01EmS1IQ1>g002lS1JQ1?Q1@O2O2S1KO1g01GOS1LQ1KO1Q1@O4S1MO4O2S1Ng01HnS1Og01JPS1PQ17g01L1S1QQ18g01MMS1RQ1NO1S1Sg00b\S1Tg00c:S1UO1O2g01NiS1VQ1Kg01PHS1Wg01QeS1XQ1KO1S1YQ1MO2O2Q17Q1QQ18Q1SQ1Tg01SBQ1UO1O1S1ZO2Q1VQ1Kg01SgS1[Q1YQ1MO2O2Q1Kn0100000020100n0100000020101S1\g002OS1]Q1LQ1\O1Q1@O2O2S1^g01UBS1_Q1]g01VWS1`Q1^O1Q1@O2O1O2O2Q1@O4n0100000020001Q1BQ10Q11Q1<g00:0S1aQ10Q11Q17Q16Q18Q17Q11Q19f1Q1:Q1;f4O1O1S1bO2f1Q1bn0100000020000S1cQ1AO2S1dQ1BQ10Q11f4Q1AO4S1eQ1BQ10Q11Q1DQ1Ef4Q1FQ11Q14f4O1f2Q1GQ11Q1HQ1IQ1;f4O1Q1JQ1bQ1cO2S1fO2S1gO1S1hQ1LQ1gO1Q1cO4S1iO4O2S1jQ1OQ1PQ17Q1QQ18Q1RQ1jO1S1kQ1TQ1UO1O2S1lQ1VQ1gQ1WQ1XQ1gO1S1mQ1iO2O2S1nQ17Q1QQ18Q1kQ1ZO2S1oQ1VQ1gQ1[Q1mQ1iO2S1pO2S1qQ1gn0100000020100n0100000020101S1rQ1]Q1LQ1rO1Q1cO2O2S1sQ1_Q1]Q1`Q1sO1Q1cO2O1O2O2Q1cO4S1tn0100000020001S1uO3f3O2g01X7S1vQ10Q11Q1uO3O4S1wO3i201apB0120Q12Q1Qg01XTS1xQ1;f3O1f2O2S1yQ1QQ15Q16Q17Q16Q18Q17Q11Q19f1Q1:f0O1O2f1Q1:f0O1n0100000020000S1zQ1AO2Q1CQ1BQ10Q11Q1DQ1EQ1=Q1FQ11Q14f4O1f2Q1GQ11Q1HQ1If0Q1JQ1:f0O1Q1zO2O2S1{O1Q1LQ1{O1Q1zO4S1|O4O2S1}Q1OQ1PQ17Q1QQ18Q1RQ1}O1S1~Q1TQ1UO1O2Q1VQ1{Q1WQ1XQ1{O1S20Q1|O2O2Q17Q1QQ18Q1~Q1ZO2Q1VQ1{Q1[Q20Q1|O2O2Q1{n0100000020100n0100000020101S21Q1]Q1LQ21O1Q1zO2O2S22Q1_Q1]Q1`Q22O1Q1zO2O1O2O2Q1zO4n0100000020001Q1wO3i211cpB0121Q12Q11Q1:Q1;f3O1O1S23Q11Q15Q16Q17Q16Q18Q17Q11Q19f1f0O2f1f0n0100000020000S24Q1AO2Q1CQ1BQ10Q11Q1DQ1EQ1=Q1FQ11Q14f4O1f2Q1GQ11Q1HQ1IQ1xQ1;f4O1f3O2S25Q1Jf0Q24O2O2S26O1Q1LQ26O1Q24O4S27O4O2S28Q1OQ1PQ17Q1QQ18Q1RQ28O1S29Q1TQ1UO1O2Q1VQ26Q1WQ1XQ26O1S2:Q27O2O2Q17Q1QQ18Q29Q1ZO2Q1VQ26Q1[Q2:Q27O2O2Q26n0100000020100n0100000020101S2;Q1]Q1LQ2;O1Q24O2O2S2<Q1_Q1]Q1`Q2<O1Q24O2O1O2O2Q24O4n0100000020001Q1wO3i221zpB0122Q12Q10Q1<Q1Ef3Q1FQ11Q14f3O1f1Q1GQ11Q1HQ1IQ1yQ1JQ23Q17Q11Q19f0Q23O2f0Q23n0100000020000S2=O2S2>O2S2?O1Q1LQ2?O1Q2=O4O4S2@O2S2Af2O2S2BQ10Q15Q16Q17Q16Q1dQ1CQ1BQ10Q11Q1Df0Q1OQ1PQ17Q1QQ18Q1Rf0O1Q1TQ1UO1O2Q1VQ1IQ25Q1fO2S2CQ1WQ1XQ2CO1S2DQ1GQ11Q1HQ2CO1Q1LQ2CO1Q1cO4S2EO2O2S2FQ17Q1QQ18Q1Rf0O1Q1ZO2Q1VQ2CQ1[Q2DQ2EO2O2S2GQ2Cn0100000020100n0100000020101S2HQ1]Q1LQ2HO1Q1cO2O2S2IQ1_Q1]Q1`Q2IO1Q1cO2O1O2O2Q1cO4n0100000020001Q1wO3i231dpB0123Q12Q11Q1RQ2AO1Q11Q15Q16Q17Q16Q1dQ1CQ1BQ10Q11Q1DQ1<Q1Ef4Q1FQ11Q14f4O1f2Q2EO4O2f3O2Q1OQ1PQ17Q1QQ18f0Q1TQ1UO1O2Q2FQ17Q1QQ18f0Q1ZO2Q2GQ2Cn0100000020100n0100000020101S2JQ1]Q1LQ2JO1Q1cO2O2S2KQ1_Q1]Q1`Q2KO1Q1cO2O1O2O2Q1cO4n0100000020001Q1wO3pB0122Q12Q1QQ1xQ1IQ1;f3O1Q2>O2S2Lf2O2S2MQ1QQ15Q16Q17Q16Q1dQ1CQ1BQ10Q11Q1DQ1<Q1Ef4Q1FQ11Q14f4O1f2Q1GQ11Q1Hf0O1Q1Lf0O1Q1cO4S2NO4O2S2Of3O2Q1OQ1PQ17Q1QQ18Q1RQ2OO1S2PQ1TQ1UO1O2Q1Vf0Q1WQ1Xf0O1Q2NO2O2Q17Q1QQ18Q2PQ1ZO2Q1Vf0Q1[Q1Xf0O1Q2NO2O2f0n0100000020000n0100000020001S2QQ1]Q1LQ2QO1Q1cO2O2S2RQ1_Q1]Q1`Q2RO1Q1cO2O1O2O2Q1cO4n0100000020001Q1wO3pB0121Q12Q13Q1HQ2LO1S2SQ13Q15Q16Q17Q16Q1dQ1CQ1BQ10Q11Q1DQ1<Q1Ef4Q1FQ11Q14f4O1f2Q1GQ11f0Q1LQ1xQ1gf3O2S2TO1Q1cO4S2UO4O2S2Vf3O2Q1OQ1PQ17Q1QQ18Q1RQ2VO1S2WQ1TQ1UO1O2Q1VQ2TQ1WQ1XQ2TO1S2XQ2UO2O2Q17Q1QQ18Q2WQ1ZO2Q1VQ2TQ1[Q2XQ2UO2O2Q2Tn0100000020100n0100000020101S2YQ1]Q1LQ2YO1Q1cO2O2S2ZQ1_Q1]Q1`Q2ZO1Q1cO2O1O2O2Q1cO4n0100000020001Q1wO3pB0120Q12Q11Q1LQ2LO1S2[Q11Q15Q16Q17Q16Q1dQ1CQ1BQ10Q11Q1DQ1<Q1Ef4Q1FQ11Q14f4O1f2Q1GQ11Q1hf0Q1cO4S2\O4O2S2]f3O2Q1OQ1PQ17Q1QQ18Q1RQ2]O1S2^Q1TQ1UO1O2Q1VQ2TQ1WQ2XQ2\O2O2Q17Q1QQ18Q2^Q1ZO2Q1VQ2TQ1[Q2XQ2\O2O2Q2Tn0100000020100n0100000020101S2_Q1]Q1LQ2_O1Q1cO2O2S2`Q1_Q1]Q1`Q2`O1Q1cO2O1O2O2Q1cO4n0100000020001Q1wO3pB0122Q12Q11Q1XQ2LO1S2aQ11Q15Q16Q17Q16Q1dQ1CQ1BQ10Q11Q1DQ1<Q1jf3O2S2bQ1OQ1PQ17Q1QQ1lQ1VQ2TQ1Wf0Q1iO2O2Q17Q1QQ1oQ1VQ2TQ1[f0Q1iO2O2Q2Tn0100000020100n0100000020101S2cQ1]Q1LQ2cO1Q1cO2O2S2dQ1_Q1]Q1`Q2dO1Q1cO2O1O2O2Q1cO4n0100000020001Q1wO3pB0122Q12Q1QQ1xQ1VQ2LQ1WQ2aQ1GQ11Q2SQ2[Q2=O4S2eO2S2fO2S2gf2O2Q1QQ15Q16Q17Q16Q1dQ1CQ1BQ10Q11Q1DQ2bQ1OQ1PQ17Q1QQ1lf0Q17Q1QQ1oQ1VQ2TQ1pO2Q2Tn0100000020100n0100000020001S2hQ1]Q1LQ2hO1Q1cO2O2S2iQ1_Q1]Q1`Q2iO1Q1cO2O1O2O2Q1cO4n0100000020001Q1wO3pB0121Q12Q1QQ1xQ1VQ2LQ1[Q2aQ2eO2S2jO2S2kf2O2Q1QQ15Q16Q17Q16Q1dQ1CQ1BQ10Q11Q1DQ2bQ1OQ1PQ17Q1QQ1lQ1xQ1nf3O2S2lQ17Q1QQ1of0Q2Tn0100000020000n0100000020101S2mQ1]Q1LQ2mO1Q1cO2O2S2nQ1_Q1]Q1`Q2nO1Q1cO2O1O2O2Q1cO4n0100000020001Q1wO3pB0121Q18Q2=Q1AO2S2oQ17Q17Q15Q16Q17Q16f0Q1BQ10Q11Q1<f5f4O2Q1AO4Q1BQ10Q11Q1DQ1<Q1Ef5Q1FQ11Q14f5O1f3Q1GQ11Q1HQ1IQ1;f5O1Q1JQ1:Q1;f5O1O1S2pQ17Q11Q19f2Q2pO2f2Q2pn0100000020000S2qO2O2S2rO1Q1LQ2rO1Q2qO4S2sO4O2S2tf4O2S2uQ1OQ1PQ17Q1QQ18Q1RQ2tO1S2vQ1TQ1UO1O2S2wQ1xQ1VQ2rQ1WQ1XQ2rO1S2xQ2sO2O2S2yf4O2S2zQ17Q1QQ18Q2vQ1ZO2S2{Q1xQ1VQ2rQ1[Q2xQ2sO2O2S2|f4O2Q1xQ2rf4O2n0100000020100n0100000020101S2}Q1]Q1LQ2}O1Q2qO2O2S2~Q1_Q1]Q1`Q2~O1Q2qO2O1O2O2Q2qO4n0100000020001Q1BQ10Q11Q1<Q1aQ10Q11Q17Q16f0Q1BQ10Q11f5Q1AO4Q1BQ10Q11Q1DQ2tQ1OQ1PQ17Q1QQ2wQ2yQ17Q1QQ2{Q2|Q2rn0100000020100n0100000020101S30Q1]Q1LQ30O1Q2qO2O2S31Q1_Q1]Q1`Q31O1Q2qO2O1O2O2Q2qO4n0100000020001S32O3f4O2Q1vQ10Q11Q32O3O4O3f0g01Z7S33Q16Q1BQ10Q11Q1<Q1aQ10Q11Q1eO3f3O2Q1vQ10Q11Q1eO3O4O2Q1lQ17Q17Q15Q16Q1BQ10Q11Q1DQ1<Q1Ef6Q1FQ11Q14f6O1f4Q1GQ11Q1HQ1IQ1;f6O1Q1JQ1:Q1;f6O1O1S34Q17Q11Q19f3Q34O2f3Q34n0100000020000S35O2O2S36O1Q1LQ36O1S37Q35O4S38O4O2S39f5O2S3:Q1OQ1PQ17Q1Qf0Q1xQ1VQ36Q1WQ1XQ36O1S3;Q38O2O2S3<f5O2S3=Q17Q1QQ18Q1RQ39O1Q1ZO2S3>Q1xQ1VQ36Q1[Q3;Q38O2O2S3?f5O2S3@Q1xQ36f5O2S3An0100000020100n0100000020101S3BQ1]Q1LQ3BO1Q35O2O2S3CQ1_Q1]Q1`Q3CO1Q35O2O1O2O2Q35O4Q1BQ10Q11Q1<Q1DQ39Q1OQ1PQ17Q1Qf0Q3<Q17Q1QQ3>Q3?Q36n0100000020100n0100000020101S3DQ1]Q1LQ3DO1Q35O2O2S3EQ1_Q1]Q1`Q3EO1Q35O2O1O2O2f5O2Q35O4O3f0Q12Q11Q1LQ2yO1S3FQ11Q15Q16Q1BQ10Q11Q1DQ3:Q1OQ1PQ3=Q1]f0Q35O2S3GO2S3HQ1_Q1]Q1`Q3HO1Q35O2O1O2O2Q35O4Q1BQ10Q11Q1<Q1DQ39Q1OQ1PQ3<Q1]Q1LQ3<O1Q35O2O2S3IQ1_Q1]Q1`Q3IO1Q35O2O1O2O2f5O2Q35O4S3JO3pB0122Q12Q1QQ1xQ1PQ2yQ1]Q3FQ2qO2S3KO2S3Lf4O2S3MQ1QQ15Q16Q1BQ10Q11Q1DQ3:Q1Of0Q1_Q1]Q1`f0O1Q35O2O1O2O2Q35O4Q3JO3pB0121Q12Q11Q1`Q3LO1S3NQ11Q15Q16Q1BQ10Q11Q1DQ3:Q1OQ1xQ3If5O2Q1_Q3GO1O2O2Q35O4Q3JO3pB0122Q12Q1QQ1xQ1OQ3LQ1_Q1]Q3NQ2qO2O1S3OO2S3Pf4O2S3QQ1QQ15Q16Q1BQ10Q11Q1DQ3:f0O2Q35O4Q3JO3pB0121Q12Q10Q1<Q1DQ2tQ3PO2f4O2S3RQ10Q15Q16Q1BQ10Q11f0Q35O4Q3JO3pB0123Q33Q16Q1BQ10Q11Q3RQ2qO4O2Q1DQ2uQ3QO2g01ZQS3SQ2tf4Q3PO3O6Q1OQ3MQ3OO2g01\AS3TQ3Lf4Q3OO3O6Q1`Q3MO1g01^6S3UQ3Lf4O2O6Q1PQ2zQ3KO2g01_iS3VQ2yf4Q3KO3O6Q1LQ2zO1g01a]S3WQ2yf4O2O6Q2{Q17Q17Q15Q16Q1BQ10Q11Q1DQ1<Q1Ef7Q1FQ11Q14f7O1f5Q1GQ11Q1HQ1IQ1;f7O1Q1JQ1:Q1;f7O1O1S3XQ17Q11Q19f4Q3XO2f4Q3Xn0100000020000S3YO2O2S3ZO1Q1LQ3ZO1S3[Q3YO4S3\O4O2S3]f6O2S3^Q1OQ1PQ17Q1Qf0Q1xQ1VQ3ZQ1[Q1XQ3ZO1Q3\O2O2S3_f6O2S3`Q1xQ3Zf6O2S3an0100000020100S3bQ1]Q1LQ3bO1Q3YO2O2S3cQ1_Q1]Q1`Q3cO1Q3YO2O1O2O2Q3YO4Q1BQ10Q11Q1<Q1DQ3]Q1OQ1PQ17Q1Qf0Q3_Q3Zn0100000020100S3dQ1]Q1LQ3dO1Q3YO2O2S3eQ1_Q1]Q1`Q3eO1Q3YO2O1O2O2f6O2Q3YO4O3f0Q12Q11Q1LQ3?O1S3fQ11Q15Q16Q1BQ10Q11Q1DQ3^Q1OQ1PQ3`Q1]f0Q3YO2S3gO2S3hQ1_Q1]Q1`Q3hO1Q3YO2O1O2O2Q3YO4Q1BQ10Q11Q1<Q1DQ3]Q1OQ1PQ3_Q1]Q1LQ3_O1Q3YO2O2S3iQ1_Q1]Q1`Q3iO1Q3YO2O1O2O2f6O2Q3YO4S3jO3pB0122Q12Q1QQ1xQ1PQ3?Q1]Q3fQ35O2S3kO2S3lf5O2S3mQ1QQ15Q16Q1BQ10Q11Q1DQ3^Q1Of0Q1_Q1]Q1`f0O1Q3YO2O1O2O2Q3YO4S3nQ3jO3pB0121Q12Q11Q1`Q3lO1S3oQ11Q15Q16Q1BQ10Q11Q1DQ3^Q1OQ1xQ3if6O2Q1_Q3gO1S3pO2O2Q3YO4Q3jO3pB0122Q12Q1QQ1xQ1OQ3lQ1_Q1]Q3oQ35O2O1S3qO2S3rf5O2S3sQ1QQ15Q16Q1BQ10Q11Q1DQ3^f0O2Q3YO4S3tQ3jO3pB0121Q12Q10Q1<Q1DQ39Q3rO2f5O2S3uQ10Q15Q16Q1BQ10Q11f0Q3YO4S3vQ3jO3pB0123Q33Q16Q1BQ10Q11Q3uQ35O4O2Q1DQ3:Q3sO2Q3SQ39f5Q3rO3O6Q1OQ3mQ3qO2Q3TQ3lf5Q3qO3O6Q1`Q3mO1Q3UQ3lf5O2O6Q1PQ3@Q3kO2Q3VQ3?f5Q3kO3O6Q1LQ3@O1Q3WQ3?f5O2O6Q12Q11Q37Q11Q15Q16Q1BQ10Q11Q1DQ3^Q1OQ1PQ3aQ3gO2S3wQ1_Q1]Q1`Q3wO1Q3YO2O1O2O2Q3YO4Q1BQ10Q11Q1<Q1DQ3]Q1OQ1PQ3ZQ1]Q3[Q3YO2O2S3xQ1_Q1]Q1`Q3xO1Q3YO2O1O2O2f6O2Q3YO4S3yO3pB0122Q12Q1QQ1xQ1PQ36Q1]Q37Q35O2S3zO2S3{f5O2S3|Q1QQ15Q16Q3nQ3yO3pB0121Q12Q11Q1`Q3{O1S3}Q11Q15Q16Q1BQ10Q11Q1DQ3^Q1OQ1xQ3xf6O2Q3pO2O2Q3YO4Q3yO3pB0122Q12Q1QQ1xQ1OQ3{Q1_Q1]Q3}Q35O2O1S3~O2S40f5O2S41Q1QQ15Q16Q3tQ3yO3pB0121Q12Q10Q1<Q1DQ39Q40O2f5O2S42Q10Q15Q16Q3vQ3yO3pB0123Q33Q16Q1BQ10Q11Q42Q35O4O2Q1DQ3:Q41O2Q3SQ39f5Q40O3O6Q1OQ3|Q3~O2Q3TQ3{f5Q3~O3O6Q1`Q3|O1Q3UQ3{f5O2O6Q1PQ3AQ3zO2Q3VQ36f5Q3zO3O6Q1LQ3AO1Q3WQ36f5O2O6i241bn0112401020101pB2124n0112401020101pB2124Q15Q16Q1BQ10Q11Q1DQ2bQ1OQ1PQ17Q1QQ1lQ2lQ17Q1QQ1oQ1xQ1qf3O2Q2Tn0100000020100n0100000020101S43Q1]Q1LQ43O1Q1cO2O2S44Q1_Q1]Q1`Q44O1Q1cO2O1O2O2Q1cO4Q1BQ10Q11Q1<Q1aQ10Q11Q1tO3f3O2Q1vQ10Q11Q1tO3O4O3en0112401020001pB2124Q1VQ2MQ2jO2g01cOS45Q2Lf2Q2jO3O6Q1VQ2MQ2fO2Q45Q2Lf2Q2fO3O6Q1XQ2MO1g01eAQ2Lf2O2O6Q1LQ2MO1Q3WQ2Lf2O2O6Q1HQ2MO1g01g1Q2Lf2O2O6Q2?g01haQ1;f3O1f2Q2>O3O6Q1RQ2BO1g01jVQ2Af2O2O6Q1EQ1<f3f2O2S46Q2@O2g01lBf3f2Q2@O3O6Q1:Q1yO1g01n4Q1;f3O1f2O2O6Q1;Q46O1S47g01ogf3f2O2O6Q14Q46O1S48g021Sf3f2O2O6Q15Q16Q17Q16Q18Q17Q11Q19f0Q1:Q47O1S49O2f0Q49n0100000020000S4:Q1AO2Q1BQ10Q11Q46Q1AO4Q1BQ10Q11Q1DQ1EQ46Q1FQ11Q48f1Q1GQ11Q1HQ1IQ47Q1JQ49Q4:O2O2S4;O1Q1LQ4;O1Q4:O4S4<O4O2S4=Q1OQ1PQ17Q1QQ18Q1RQ4=O1S4>Q1TQ1UO1O2Q1VQ4;Q1WQ1XQ4;O1S4?Q4<O2O2Q17Q1QQ18Q4>Q1ZO2Q1VQ4;Q1[Q4?Q4<O2O2Q4;n0100000020100n0100000020101S4@Q1]Q1LQ4@O1Q4:O2O2S4AQ1_Q1]Q1`Q4AO1Q4:O2O1O2O2Q4:O4n0100000020001Q1BQ10Q11Q1<Q1aQ10Q11Q17Q16Q2oQ1BQ10Q11f3Q1AO4Q1BQ10Q11Q1DQ1Ef3Q1FQ11Q14f3O1f1Q2eO4O2S4BQ1OQ1PQ17Q1QQ18Q1RQ4BO1S4CQ1TQ1UO1O2Q2gQ17Q1QQ18Q4CQ1ZO2Q2kQ2Ln0100000020100n0100000020101S4DQ1]Q1LQ4DO1Q2=O2O2S4EQ1_Q1]Q1`Q4EO1Q2=O2O1O2O2Q2=O4n0100000020001S4FO3f2O2Q1vQ10Q11Q4FO3O4O3eQ15Q16g00U6S4GQ46g00VPS4Hf1O1f0O3Q1BQ10Q11Q1<Q1aQ10Q11Q4Gf3Q4Hf1O1f0O3S4IO3f2O2Q1vQ10Q11Q4IO3O4O3ei254morepB0125i263offpB0126i271vpB0127i281spB0128o").
Qed.

Lemma fill_window_insert_cao : forall n s v str,
  fill_window_insert n (cset_ao s v) str = cset_ao (fill_window_insert n s str) v.
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSafe ()) [] "p%1p%2p'2g023AS10g023`Q10g0000S11g001TS12Q12g01>@S13Q11g00ZjS14f3g01>ZS15f2f1O2S16f0O3Q15Q14f3f2f0O3f1O2O3i203strpB1120i211vpB1121i221spB1122S17i231npB0123Q11Q12Q12g01Z7S18Q11Q16O2Q13Q11Q14g024AS19Q16f0O3Q15Q14Q19f2f0O3f1O2O3epB0120pB0121pB0122Q10Q17Q11Q12Q12g01<PS1:g01<nS1;g00DeS1<f2O1Q1;Q13Q11g007iS1=Q11g024`S1>g00Q=S1?g00N@S1@Q15f3f2O2S1AO1g00FCS1BO2O1S1CQ1=Q11g00<iS1Dg002OS1Eg00IYS1Fg00O^S1Gg025>S1Hg026[S1Ig00\nS1JQ1Ag00_bS1KQ1Ag00a?S1LQ1AO1g00^LS1MQ12f0Q1Ef1g002lS1Ng00WjS1Og00b\S1Pg00c:S1QO1O2S1RO2S1SO3O3S1TO2S1Ug0288S1VQ12g029NS1WQ1UO1g02:jS1Xf1g02;HS1YQ1UO1O2Q1MQ12g02<fS1ZQ1UO1Q1TO3O4O2S1[Q1VQ12Q1ZQ1[O1Q1Tg02>BS1\f1O1O4O2S1]Q1NQ1@Q1]O1Q1PQ1QO1O2O2S1^O1Q1@Q1^O1O2Q1OO2Q1^Q14f5Q1^Q1Ef1Q1PQ1QO1O2S1_O3n0100000020101Q1An0100000020100Q15Q1=Q11Q1>Q1?Q1@f3O1Q1BO2O1S1`Q1=Q11Q1DQ1EQ1FQ1GQ1HQ1IQ1Jf3Q1Kf3Q1Lf3O1Q1MQ12Q1<f3O1Q1SO3S1aO3S1bO2S1cQ1VQ12Q1WQ1cO1Q1Xf1Q1YQ1cO1O2Q1MQ12Q1ZQ1cO1Q1bO3O4O2S1dQ1VQ12Q1ZQ1dO1Q1bQ1\f1O1O4O2S1eQ1NQ1@Q1eO1Q1PQ1QO1O2O2S1fO1Q1@Q1fO1O2Q1OO2S1gQ1fQ14f5Q1fQ1_O3n0100000020101S1hf3n0100000020100f2O2S1iO3i241apB0124Q1:Q12Q1Lf2O1Q12Q13Q11Q1=Q11Q1CQ1=Q11Q1DQ1EQ1FQ1GQ1HQ1IQ1JQ1AQ1KQ1Af0Q1aO3S1jO2S1kQ1VQ12Q1WQ1kO1Q1Xf1Q1YQ1kO1O2Q1MQ12Q1ZQ1kO1Q1jO3O4O2S1lQ1VQ12Q1ZQ1lO1Q1jQ1\f1O1O4O2S1mQ1NQ1@Q1mO1Q1PQ1QO1O2O2S1nO1Q1@Q1nO1O2Q1OO2Q1nQ14f5Q1nQ1_O3n0100000020101Q1An0100000020100Q1iO3i251zpB0125Q1:Q12Q1@f2O1Q12Q13Q11Q1=Q11Q1>Q1?f0Q1BO2O1Q1=Q11Q1DQ1EQ1FQ1GQ1HQ1IQ1JQ1AQ1KQ1AQ1Lf3O1Q1aO3S1oO2S1pQ1VQ12Q1WQ1pO1Q1Xf1Q1YQ1pO1O2Q1MQ12Q1ZQ1pO1Q1oO3O4O2S1qQ1VQ12Q1ZQ1qO1Q1oQ1\f1O1O4O2S1rQ1NQ1@Q1rO1Q1PQ1QO1O2O2S1sO1Q1@Q1sO1O2Q1OO2Q1sQ14f5Q1sQ1_O3n0100000020101Q1An0100000020100Q1iO3pB0125Q1:Q11Q15Q1Jf2Q1KQ16Q1Lf2O1Q1MQ12Q1<f2O1Q1Ef0Q1RO2O3S1tO3S1uO2S1vf1O2S1wQ11Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1FQ1GQ1HQ1If0Q1VQ12Q1Wf0O1Q1Xf1Q1Yf0O1O2Q1MQ12Q1Zf0O1Q1oO3O4O2S1xQ1VQ12Q1ZQ1xO1Q1oQ1\f1O1O4O2S1yQ1NQ1@Q1yO1Q1PQ1QO1O2O2S1zO1Q1@Q1zO1O2Q1OO2Q1zQ14f5Q1zQ1_O3n0100000020101Q1An0100000020100Q1iO3i261dpB0126Q1:Q12Q1YQ1vO1S1{Q12Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1FQ1GQ1HQ1IQ15Q1Jf3Q1oO2S1|f2O2S1}Q1VQ12Q1WQ1}O1Q1Xf1f0O2Q1MQ12Q1ZQ1}O1Q1oO3S1~O4O2S20Q1VQ12Q1ZQ20O1Q1oQ1\f1O1O4O2S21Q1NQ1@Q21O1Q1PQ1QO1O2O2S22O1Q1@Q22O1O2Q1OO2Q22Q14f5Q22Q1_O3n0100000020101Q1An0100000020100Q1iO3pB0125Q1:Q1;Q1WQ1vO1S23Q1;Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1FQ1GQ1HQ1IQ1}Q1VQ12f0Q1Xf1Q1YQ1|O1O2S24Q1~O4O2S25Q1VQ12Q1ZQ25O1Q1oQ1\f1O1O4O2S26Q1NQ1@Q26O1Q1PQ1QO1O2O2S27O1Q1@Q27O1O2Q1OO2Q27Q14f5Q27Q1_O3n0100000020101Q1An0100000020100Q1iO3pB0124Q1:Q1;Q1ZQ1vO1S28Q1;Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1FQ1GQ1HQ1IQ1}Q1VQ12Q1WQ1|O1S29Q24Q1MQ12f0Q1oO3O4O2S2:Q1VQ12Q1ZQ2:O1Q1oQ1\f1O1O4O2S2;Q1NQ1@Q2;O1Q1PQ1QO1O2O2S2<O1Q1@Q2<O1O2Q1OO2Q2<Q14f5Q2<Q1_O3n0100000020101Q1An0100000020100Q1iO3pB0124Q1:Q11Q15Q1IQ1vQ1VQ12Q23Q1Xf0Q1{O2Q1MQ12Q28Q1uO3O4S2=O2S2>f1O2S2?Q11Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1FQ1GQ1Hf0Q1VQ12Q1Zf0O1Q1oQ1\f1O1O4O2S2@Q1NQ1@Q2@O1Q1PQ1QO1O2O2S2AO1Q1@Q2AO1O2Q1OO2Q2AQ14f5Q2AQ1_O3n0100000020101Q1An0100000020100Q1iO3pB0126Q1:Q1;Q1ZQ2>O1S2BQ1;Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1FQ1GQ1HQ15Q1IQ1|Q1VQ12Q29Q24Q1MQ12Q1ZQ1|O1Q1oO3O4O2S2Cf2O2Q1VQ12f0Q1oQ1\f1O1O4O2S2DQ1NQ1@Q2DO1Q1PQ1QO1O2O2S2EO1Q1@Q2EO1O2Q1OO2Q2EQ14f5Q2EQ1_O3n0100000020101Q1An0100000020100Q1iO3pB0124Q1:Q11Q15Q1HQ2>Q1VQ12Q2BQ1uQ1\f0O1O4S2FO2S2Gf1O2S2HQ11Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1FQ1Gf0Q1NQ1@f0O1Q1PQ1QO1O2O2S2IO1Q1@Q2IO1O2Q1OO2Q2IQ14f5Q2IQ1_O3n0100000020000Q1An0100000020100Q1iO3pB0126Q1:Q12Q1@Q2GO1S2JQ12Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1FQ1GQ15Q1HQ2CQ1VQ12Q1ZQ2CO1Q1oQ1\f1O1O4O2S2Kf2O2Q1Nf0Q1PQ1QO1O2O2S2LO1Q1@Q2LO1O2Q1OO2Q2LQ14f5Q2LQ1_O3n0100000020101Q1An0100000020100Q1iO3pB0125Q1:Q11Q15Q1GQ2GQ1NQ2JQ1PQ1QO1O2S2MO2S2Nf1O2S2OQ11Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1Ff0O1Q1@f0O1O2Q1OO2f0Q14f5f0Q1_O3n0100000020000Q1An0100000020000Q1iO3pB0126Q1:Q12Q1FQ2NO1Q12Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1Ef0Q1@Q15Q1GQ2KQ1NQ1@Q2KO1Q1PQ1QO1O2O2S2Pf2O2S2QO1O2Q1OO2Q2QQ14f5Q2QQ1_O3S2Rn0100000020101Q1An0100000020100Q1iO3pB0125Q1:Q12Q1@Q2NO1Q12Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1FQ2PO1f0O2Q1OO2Q2QQ2Rn0100000020101Q1An0100000020100Q1iO3pB0125Q1:Q12Q1Kf2Q1Lf2O1Q1tO3Q12Q13Q11Q1=Q11Q1`Q1=Q11Q1DQ1EQ1FQ1GQ1HQ1IQ1Jf3f0O2S2SQ1VQ12Q1WQ2SO1Q1Xf1Q1YQ2SO1O2Q1MQ12Q1ZQ2SO1f0O3O4O2S2TQ1VQ12Q1ZQ2TO1f0Q1\f1O1O4O2S2UQ1NQ1@Q2UO1Q1PQ1QO1O2O2S2VO1Q1@Q2VO1O2Q1OO2Q15Q2Vf2O2S2WQ14f5Q2WQ1_O3n0100000020101Q1An0100000020100Q1iO3pB0125Q1>Q1?Q1@f2O1Q1BO2O1Q1=Q1=Q13Q11Q1=Q11f0Q1=Q11Q1DQ1EQ1FQ1GQ1HQ1IQ1Jf4Q1Kf4Q1Lf4O1Q1MQ12Q1<f4O1Q1Ef2Q1RO2O3O3S2XO2S2YQ1VQ12Q1WQ2YO1Q1Xf2Q1YQ2YO1O2Q1MQ12Q1ZQ2YO1Q2XO3O4O2S2ZQ1VQ12Q1ZQ2ZO1Q2XQ1\f2O1O4O2S2[Q1NQ1@Q2[O1Q1PQ1QO1O2O2S2\O1Q1@Q2\O1O2Q1OO2S2]Q15Q2\f3O2S2^Q14f6Q2^Q1Ef2Q1PQ1QO1O2S2_O3n0100000020101Q15f4f3O2n0100000020100Q15Q1=Q11f0Q1=Q11Q2]Q2\Q14f6Q2\Q2_O3n0100000020101f4n0100000020100f3O2O3f0Q1gQ1=Q1=Q13Q11Q1=Q11f0Q15Q1GQ1HQ1IQ1Jf5Q1Kf5Q1Lf5O1Q1MQ12Q1<f5O1Q1Ef3Q1RO2O3O3S2`O2S2aQ1VQ12Q1WQ2aO1Q1Xf3Q1YQ2aO1O2Q1MQ12Q1ZQ2aO1Q2`O3O4O2S2bQ1VQ12Q1ZQ2bO1Q2`Q1\f3O1O4O2S2cQ1NQ1@Q2cO1Q1PQ1QO1O2O2S2df4O2S2eQ14f7Q2eQ1Ef3Q1PQ1QO1O2S2fO3n0100000020101Q15Q1=Q11f0Q2dQ14f7Q2dQ2fO3n0100000020101f4O2O3f0Q18Q11Q2^O2f5Q2\f3Q2_O3i271bn0112701020101pB2127Q13Q11Q1=Q11Q1gQ15Q1ff2O2S2gQ14f5Q2gQ1_O3n0100000020101Q15Q1hf2O2O3eQ18Q11Q1AO2n0112701020100pB2127Q1ug02?Wf2f1Q1Lf2O1Q1tO4O6Q1@Q2OO1g02AJS2hQ2Nf1O2O6Q1FQ2OO1g02C8Q2Nf1O2O6Q1GQ2HQ2MO2g02DiQ2Gf1Q2MO3O6Q1@Q2HO1Q2hQ2Gf1O2O6Q1HQ2?Q2FO2g02F[Q2>f1Q2FO3O6Q1ZQ2?O1g02HKS2iQ2>f1O2O6Q1IQ1wQ2=O2g02J7Q1vf1Q2=O3O6Q1ZQ1wO1Q2iQ1vf1O2O6Q1WQ1wO1g02KgQ1vf1O2O6Q1YQ1wO1g02MSQ1vf1O2O6Q1JQ16Q1uO2g02OAf2f1Q1uO3O6Q1@Q16O1Q2hf2f1O2O6Q1LQ16O1g02Q2f2f1O2O6Q1<Q16O1g021Sf2f1O2O6Q13Q11Q14g02R_S2jf4O1Q16f0O3Q15Q14Q2jf4O1f2f0O3f1O2O3epB0120pB0121pB0122i282IHpB0128pB0123f0O4pB0123o").
Qed.

Lemma fill_window_body_cao : forall s v ws,
  fill_window_body (cset_ao s v) ws
  = (cset_ao (fst (fill_window_body s ws)) v, snd (fill_window_body s ws)).
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSafe ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000S10g001TS11Q11g01<PS12Q11g003IS13f2O1Q11g01>@S14g00:MS15Q10g007iS16O2S17Q15Q10Q11Q17Q16Q15Q10Q11O2S18g0022S19g002OS1:f1g002lS1;f0g004gS1<O2O2g006IS1=g01>ZS1>f3f2O2S1?O1S1@O2g00:mS1AQ10Q11g00;MS1BQ16Q10g00<iS1CQ1=g00=FS1Dg00>jS1Eg00@KS1Fg00AoS1GQ1?g00CNS1HQ11g00DeS1IQ1?O1S1Jg00FCS1KQ1Jf1g00FaS1LQ1;f1Q1LQ1;Q1;g00H6S1MQ1?O1g00IYS1NQ1?O1S1OO2Q1@O2O1S1PO2O1S1QO6O2S1RQ1LQ1;g00K:S1SQ1RO1f1O2O1O2S1TQ1;Q1=Q1TO1f1O2O2S1UQ1;g00L]S1VQ1UO1f1O2O2S1WO1S1Xg00N@S1YQ1WO1O2g00O^S1ZQ1WQ1XO2Q1Wn0100000020101O1Q1LQ1:Q1Pf1O2O1S1[O4Q1AQ10Q11Q1?Q1PO4S1\n0100000020100Q16Q17g00Q=S1]g00QZS1^g00S:S1_f1O1O1Q1KO2Q1AQ10Q16f1g00TVS1`O4Q15Q10Q11Q17g00U6S1af1g00VPS1bQ1:Q1=f1O1Q1Nf1O1O2O1f0O3Q1AQ10Q16Q16Q10Q19g00WjS1cQ1:Q1Ng00YHS1df1Q1:Q1Nf1O1f0O2S1eO2S1fO1S1gQ1YQ1fO1S1hO2O2S1ig00ZjS1jg00\NS1kQ1Yg00\nS1lQ1lQ1fg00^LS1mQ11Q1IQ1fO1S1nQ1;Q1=Q1fO1S1oQ1hO2S1pO3S1qO2S1rg00_bS1sQ1rg00a?S1tQ1rO1S1uQ1mQ11Q1IQ1rO1S1vQ1:Q1pg00b\S1wg00c:S1xO1O2O3S1yO3S1zO2S1{O1O1Q1{Q1pO3Q1fn0100000020100g00c_S1|O4S1}i201xi211si221nn2001120000121121122n0100000020001S1~i234moren2001120000121121123Q1AQ10Q16Q1>g00:0S20Q10Q16Q15Q10Q11Q17Q16Q18Q19Q1:f1Q1;Q13f3O1Q1<O2O2S21Q1=f3O1O2S22Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1EQ1FQ1Gf3Q1HQ11Q1If3O1Q1KQ1If3O1f1Q1LQ1;f1Q1LQ1;Q1;Q1Mf3O1Q1Nf3O1O2Q1=f3O1O2O1S23O2O1O6O2S24Q1LQ1;Q1SQ24O1f1O2O1O2S25Q1;Q1=Q25O1f1O2O2S26Q1;Q1VQ26O1f1O2O2S27O1S28Q1YQ27O1O2S29Q1ZQ27Q28O2Q27n0100000020101O1Q1LQ1:Q23f1O2O1S2:O4Q1AQ10Q11f3Q23O4n0100000020100Q1~n2001120000121121123S2;O3f2O2g01X7S2<Q10Q16Q2;O3O4S2=O3i241zpB0124Q12g01<nS2>Q1If2O1Q2>Q14Q17Q15Q10Q11Q17Q16Q18Q19Q21Q1@O2S2?Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1EQ1FQ1GQ1?Q1HQ11f0Q1Kf0f1Q1QO6O2S2@Q1LQ1;Q1SQ2@O1f1O2O1O2S2AQ1;Q1=Q2AO1f1O2O2S2BQ1;Q1VQ2BO1f1O2O2S2CO1S2DQ1YQ2CO1O2Q1ZQ2CQ2DO2Q2Cn0100000020101O1Q1[O4Q1\n0100000020100Q1~n2001120000121121123Q2=O3i251apB0125Q12Q11Q1Mf2O1Q11Q14Q17Q15Q10Q11Q17Q16Q18Q2?Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1EQ1FQ1GQ1?Q1HQ11Q1If3O1Q1KQ1If3O1f1Q1LQ1;f1Q1LQ1;Q1;f0Q1OO2Q1@O2O1S2EO2O1O6O2S2FQ1LQ1;Q1SQ2FO1f1O2O1O2S2GQ1;Q1=Q2GO1f1O2O2S2HQ1;Q1VQ2HO1f1O2O2S2IO1S2JQ1YQ2IO1O2Q1ZQ2IQ2JO2Q2In0100000020101O1Q1LQ1:Q2Ef1O2O1O4Q1AQ10Q11Q1?Q2EO4n0100000020100Q1~n2001120000121121123Q2=O3pB0124Q12Q11Q1=f2O1Q11Q14Q17Q15Q10Q11Q17Q16Q18Q19Q21f0O2Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1EQ1FQ1GQ1?Q1HQ11Q1If3O1Q1KQ1If3O1f1Q1LQ1;f1Q1LQ1;Q1;Q1Mf3O1Q1OO2f0O2O1S2KO2O1O6O2S2LQ1LQ1;Q1SQ2LO1f1O2O1O2S2MQ1;Q1=Q2MO1f1O2O2S2NQ1;Q1VQ2NO1f1O2O2S2OO1S2PQ1YQ2OO1O2Q1ZQ2OQ2PO2Q2On0100000020101O1Q1LQ1:Q2Kf1O2O1O4Q1AQ10Q11Q1?Q2KO4n0100000020100Q1~n2001120000121121123Q2=O3pB0124Q12Q11Q1Nf2O1Q11Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1EQ1FQ1GQ1?Q1HQ11Q1If3O1Q1KQ1If3O1f1Q1LQ1;f1Q1LQ1;Q1;Q1Mf3O1f0O2Q1=f3O1O2O1S2QO2O1O6O2S2RQ1LQ1;Q1SQ2RO1f1O2O1O2S2SQ1;Q1=Q2SO1f1O2O2S2TQ1;Q1VQ2TO1f1O2O2S2UO1S2VQ1YQ2UO1O2Q1ZQ2UQ2VO2Q2Un0100000020101O1Q1LQ1:Q2Qf1O2O1O4Q1AQ10Q11Q1?Q2QO4n0100000020100Q1~n2001120000121121123Q2=O3pB0124Q12Q10Q1>Q1Gf2Q1HQ11Q1If2O1Q1KQ1If2O1f0Q1LQ1;f0Q1LQ1;Q1;Q1Mf2O1Q1Nf2O1O2Q1=f2O1O2O1S2WO2O1O6S2XO2S2Yf1O2S2ZQ10Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1EQ1Ff0Q1LQ1;Q1Sf0O1f1O2O1O2S2[Q1;Q1=Q2[O1f1O2O2S2\Q1;Q1VQ2\O1f1O2O2S2]O1S2^Q1YQ2]O1O2Q1ZQ2]Q2^O2Q2]n0100000020101O1Q2:O4Q1AQ10Q11Q1?Q23O4S2_n0100000020100Q1~n2001120000121121123Q2=O3i261dpB0126Q12Q11Q1SQ2YO1S2`Q11Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1EQ1FQ1>Q24f2O2Q1LQ1;f0f1O2S2aO1O2S2bQ1;Q1=Q2bO1f1O2O2S2cQ1;Q1VQ2cO1f1O2O2S2dO1S2eQ1YQ2dO1O2Q1ZQ2dQ2eO2Q2dn0100000020101O1Q2:O4Q2_n0100000020100Q1~n2001120000121121123Q2=O3pB0124Q12Q10Q1>Q1FQ2YQ1LQ1;Q2`f0O2O1S2fO2S2gf1O2S2hQ10Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1Ef0Q1;Q1=f0O1f1O2O2S2iQ1;Q1VQ2iO1f1O2O2S2jO1S2kQ1YQ2jO1O2Q1ZQ2jQ2kO2Q2jn0100000020000O1Q2:O4Q2_n0100000020100Q1~n2001120000121121123Q2=O3pB0126Q12Q11Q1=Q2gO1S2lQ11Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1EQ1>Q25f2O2Q2aO2S2mQ1;Q1VQ2mO1f1O2O2S2nO1S2oQ1YQ2nO1O2Q1ZQ2nQ2oO2Q2nn0100000020101O1Q2:O4Q2_n0100000020100Q1~n2001120000121121123Q2=O3pB0124Q12Q10Q1>Q1EQ2gQ1;Q2lf0O2S2pO2S2qf1O2S2rQ10Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1Df0Q1;Q1Vf0O1f1O2O2S2sO1S2tQ1YQ2sO1O2Q1ZQ2sQ2tO2Q2sn0100000020000O1Q2:O4Q2_n0100000020100Q1~n2001120000121121123Q2=O3pB0126Q12Q11Q1VQ2qO1S2uQ11Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1>Q26f2O2Q2aO2S2vO1S2wQ1YQ2vO1O2Q1ZQ2vQ2wO2Q2vn0100000020101O1Q2:O4Q2_n0100000020100Q1~n2001120000121121123Q2=O3pB0124Q12Q10Q1>Q1DQ2qQ1;Q2uf0O2S2xO2S2yf1O2S2zQ10Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q1CQ1=f0O1Q1Yf0O1O2Q1Zf0Q1=f0O1O2f0n0100000020000O1Q2:O4Q2_n0100000020000Q1~n2001120000121121123Q2=O3pB0126Q12Q11Q1=Q2yO1S2{Q11Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q1Cf0Q1YQ1>Q27f2O2S2|O1O2Q1ZQ2|f0O2Q2|n0100000020101O1Q2:O4Q2_n0100000020100Q1~n2001120000121121123Q2=O3pB0124Q12Q11Q1YQ2yO1S2}Q11Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q1CQ28f0O2Q1ZQ2|Q28O2Q2|n0100000020101O1Q2:O4Q2_n0100000020100Q1~n2001120000121121123Q2=O3pB0124Q12Q10Q1>Q1ZQ2yQ2{O2S2~f1O2Q10Q14Q17Q15Q10Q11Q17Q16Q18Q22Q1AQ10Q11Q1BQ16Q10Q29f0Q2|n0100000020001O1Q2:O4Q2_n0100000020100Q1~n2001120000121121123Q2=O3pB0126Q19Q1:f0Q1;Q13f2O1Q1<O2O2Q1=f2O1O2S30Q16Q16Q14Q17Q15Q10Q11Q17Q16Q18f0Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1EQ1FQ1Gf4Q1HQ11Q1If4O1Q1KQ1If4O1f2Q1LQ1;f2Q1LQ1;Q1;Q1Mf4O1Q1Nf4O1O2Q1=f4O1O2O1S31O2O1O6O2S32Q1LQ1;Q1SQ32O1f2O2O1O2S33Q1;Q1=Q33O1f2O2O2S34Q1;Q1VQ34O1f2O2O2S35O1S36Q1YQ35O1O2S37Q1>Q1ZQ35Q36O2S38f3O2S39Q1>Q35f3O2S3:n0100000020101O1Q1LQ1:Q31f2O2O1S3;O4Q1AQ10Q11Q1>f4f3O2S3<Q31O4n0100000020100Q1~n2001120000121121123Q1AQ10Q16Q1>Q20Q10Q16Q15Q10Q11Q17Q16Q18f0Q1AQ10Q11Q1BQ16Q10Q37Q38Q35n0100000020101O1Q3;O4Q1AQ10Q11f4Q31O4n0100000020100Q1~n2001120000121121123S3=O3f3O2Q2<Q10Q16Q3=O3O4O3f0Q29Q16Q16Q14Q17Q16Q17Q1]Q1^Q1_Q1BQ16Q10f0Q1>Q1ZQ1DQ1EQ1FQ1Gf5Q1HQ11Q1If5O1Q1KQ1If5O1f3Q1LQ1;f3Q1LQ1;Q1;Q1Mf5O1Q1Nf5O1O2Q1=f5O1O2O1S3>O2O1O6O2S3?Q1LQ1;Q1SQ3?O1f3O2O1O2S3@Q1;Q1=Q3@O1f3O2O2S3AQ1;Q1VQ3AO1f3O2O2S3BQ1=Q3BO1O2S3Cf4O2Q1>Q3Bf4O2n0100000020101O1S3DO1O1Q1KO2Q1AQ10Q16Q3DQ1`O4Q15Q10Q11Q17Q1aQ3DQ1bQ1:Q1=Q3DO1Q1NQ3DO1O2O1Q1LQ1:Q3>f3O2O1S3EO3Q1}n2001120000121121122n0100000020101Q1AQ10Q16Q1>Q20Q10Q16Q16Q17Q1]Q1^Q1_Q1BQ16Q10f0Q3CQ3Bn0100000020101O1S3FO1O1Q1KO2Q1AQ10Q16Q3FQ1`O4Q15Q10Q11Q17Q1aQ3FQ1bQ1:Q1=Q3FO1Q1NQ3FO1O2O1Q3EO3Q1}n2001120000121121122n0100000020101S3GO3f4O2Q2<Q10Q16Q3GO3O4O3f0Q12Q10Q1>Q1BQ38O1S3Hf3O2S3IQ10Q14Q17Q16Q17Q1]Q1^Q1_f0O1O1Q1KO2Q1AQ10Q16f0Q1`O4Q15Q10Q11Q17Q1af0Q1bQ1:Q1=f0O1Q1Nf0O1O2O1Q3EO3Q1}n2001120000121121122n0100000020001S3JQ1AQ10Q16Q1>Q20Q10Q16Q16Q17Q1]Q1^Q1_Q1BQ3CO1S3KO1O1Q1KO2Q1AQ10Q16Q3KQ1`O4S3LQ15Q10Q11Q17Q1aQ3KQ1bQ1:Q1=Q3KO1S3MQ1NQ3KO1O2S3NO1S3OQ3EO3S3PQ1}n2001120000121121122n0100000020101S3QO3f4O2Q2<Q10Q16Q3QO3O4S3RO3pB0126Q12Q11Q1=Q3HO1Q11Q14Q17Q16Q17Q1]Q1^Q1_Q1>Q3Kf4O2S3SO1O1Q1KO2S3TQ1AQ10Q16Q3SQ1`O4S3UQ15Q10Q11Q17Q1aQ3SQ1bQ1:f0Q1NQ3SO1O2O1Q3EO3Q1}n2001120000121121122n0100000020101Q3RO3pB0124Q12Q11Q1NQ3HO1Q11Q14Q17Q16Q17Q3TQ3UQ15Q10Q11Q17Q1aQ3SQ1bQ1:Q3Mf0O2O1Q3EO3Q1}n2001120000121121122n0100000020101Q3RO3pB0124Q12g01L1S3Vg01XTS3WQ1_Q3HO1S3Xf3O2S3YQ3VQ14Q17Q16Q17Q1]Q1^f0O1Q1KO2S3ZQ3UQ15Q10Q11Q17Q1aQ3SQ3OQ3EO3S3[Q1}n2001120000121121122S3\n0100000020101Q3RO3i271cpB0127Q12Q11Q1^Q3XO1S3]Q11Q14Q17Q16Q17Q1]f0Q1KO2S3^Q3UQ3\n0100000020101Q3RO3pB0124Q1]Q3]Q1KO2Q16Q16Q14Q17Q16Q17f0Q1AQ10Q16Q1>Q1BQ1ZQ1DQ1EQ1FQ1Gf6Q1HQ11Q1If6O1Q1KQ1If6O1f4Q1LQ1;f4Q1LQ1;Q1;Q1Mf6O1Q1Nf6O1O2Q1=f6O1O2O1S3_O2O1O6O2S3`Q1LQ1;Q1SQ3`O1f4O2O1O2S3aQ1;Q1=Q3aO1f4O2O2S3bQ1;Q1VQ3bO1f4O2O2S3cQ1=Q3cO1O2O1S3df5O2S3eQ1`O4Q15Q10Q11Q17Q1aQ3eQ1bQ1:Q1=Q3dO1Q1NQ3dO1O2O1S3fQ1LQ1:Q3_f4O2O1S3gO3Q1}n2001120000121121122n0100000020101Q1AQ10Q16Q1>Q20Q10Q16Q16Q17f0Q1AQ10Q16Q3dQ1`O4Q15Q10Q11Q17Q1aQ3dQ3fQ3gO3Q1}n2001120000121121122S3hn0100000020101S3iO3f5O2Q2<Q10Q16Q3iO3O4O3f0g01Z7S3jQ17Q1AQ10Q16Q1>Q20Q10Q16Q3LO3f4O2Q2<Q10Q16Q3LO3O4O2Q12Q18Q1AQ10Q11Q1>Q20Q10Q11Q3PO3f4O2Q2<Q10Q11Q3PO3O4Q18Q14Q17Q15Q10Q11Q17f0Q1}n2001120000121121122S3kQ1AQ10Q16Q1>Q20Q10Q16Q3hO3f5O2Q2<Q10Q16Q3hO3O4O3i281ppB0128Q3PQ18Q15Q10Q11Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:Q1NQ1dQ1>Q20Q10Q11f0O3S3lf6O2S3mQ1:Q1NQ3mO1Q2<Q10Q11f0O3S3nO2O2S3oO1Q1YQ3oO1S3pO2O2Q1jQ1kQ1YQ1lQ1lQ3oQ1mQ11Q1IQ3oO1Q1;Q1=Q3oO1Q3pO2S3qO3O2S3rQ1sQ3rQ1tQ3rO1Q1mQ11Q1IQ3rO1Q1:Q3qQ1wQ1xO1O2O3O3O2S3sO1O1Q3sQ3qO3Q3on0100000020100Q1|O4Q1AQ10Q16Q1>Q20Q10Q16Q3kO3S3tf6O2Q2<Q10Q16Q3kO3S3uO4O3f0Q10Q11Q12Q11Q1Nf1O1Q11Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:Q1NQ1dQ1>f2f:O2Q1:f0f1O2S3vO2S3wO1Q1YQ3wO1S3xO2O2Q1jQ1kQ1YQ1lQ1lQ3wQ1mQ11Q1IQ3wO1Q1;Q1=Q3wO1Q3xO2S3yO3O2S3zQ1sQ3zQ1tQ3zO1Q1mQ11Q1IQ3zO1Q1:Q3yQ1wQ1xO1O2O3O3O2S3{O1O1Q3{Q3yO3Q3wn0100000020100Q1|O4Q1AQ10Q16Q1>Q16Q10Q19Q1cQ1:Q1NQ1df2Q1:Q1Nf2O1f1O2O2S3|O1S3}Q1YQ3|O1S3~O2O2S40Q1jQ1kQ1YQ1lQ1lQ3|Q1mQ11Q1IQ3|O1S41Q1;Q1=Q3|O1S42Q3~O2S43O3O2S44Q1sQ44Q1tQ44O1S45Q1mQ11Q1IQ44O1Q1:Q43Q1wQ1xO1O2S46O3S47O3O2S48O1O1S49Q48Q43O3S4:Q3|n0100000020100S4;f:O2Q1|O4S4<O3pB0124Q12Q10Q1>Q1ff9O2S4=Q10Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:Q1Nf0O1Q1Yf0O1O2O2Q1jQ1kQ1YQ1lQ1lf0Q1mQ11Q1If0O1Q1;Q1=f0O1Q1Yf0O1O2S4>O3O2S4?Q1sQ4?Q1tQ4?O1Q1mQ11Q1IQ4?O1Q1:Q4>Q1wQ1xO1O2O3O3O2S4@O1O1Q4@Q4>O3f0n0100000020100Q1|O4S4AQ4<O3pB0126Q12Q2>Q1nQ2>Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:Q1NQ1>Q3|f:O2S4BO1Q1YQ4BO1S4CO2O2S4DQ1jQ1kQ1YQ1lQ1lQ4BQ1mQ11f0Q1;Q1=Q4BO1Q4CO2S4EO3O2S4FQ1sQ4FQ1tQ4FO1Q1mQ11Q1IQ4FO1Q1:Q4EQ1wQ1xO1O2O3O3O2S4GO1O1Q4GQ4EO3Q4Bn0100000020100Q1|O4Q4<O3pB0125Q12Q11Q1oQ11Q14Q17Q1AQ10Q16Q16Q10Q4DQ1jQ1kQ1YQ1lQ1lQ4BQ1mQ11Q41Q1;f0Q4CO2S4HO3O2S4IQ1sQ4IQ1tQ4IO1Q1mQ11Q1IQ4IO1Q1:Q4HQ1wQ1xO1O2O3O3O2S4JO1O1Q4JQ4HO3Q4Bn0100000020100Q1|O4Q4<O3pB0124Q12Q11Q1gQ11Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:f0Q4CO2O2Q1jQ1kQ1YQ1lQ1lQ4BQ1mQ11Q41Q1;Q42Q4CO2S4KO3O2S4LQ1sQ4LQ1tQ4LO1Q1mQ11Q1IQ4LO1Q1:Q4KQ1wQ1xO1O2O3O3O2S4MO1O1Q4MQ4KO3Q4Bn0100000020100Q1|O4Q4<O3pB0124Q12Q11Q1hQ11Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:Q3}f0O2O2S4NQ1jQ1kQ1YQ1lQ1lQ4BQ1mQ11Q41Q1;Q42f0O2S4OO3S4PO2S4QQ1sQ4QQ1tQ4QO1Q1mQ11Q1IQ4QO1Q1:Q4OQ1wQ1xO1O2S4RO3O3O2S4SO1O1Q4SQ4OO3Q4Bn0100000020100Q1|O4Q4<O3pB0124Q12Q10Q1>Q1rf9O2S4TQ10Q14Q17Q1AQ10Q16Q16Q10Q40Q1jQ1kQ1YQ1lf0Q1sf0Q1tf0O1Q1mQ11Q1If0O1Q46O3O3O2S4UO1O1Q4UQ43O3S4VQ4Bn0100000020100Q1|O4Q4<O3pB0126Q12Q2>Q1vQ2>Q14Q17Q1AQ10Q16Q16Q10Q40Q1jQ1kQ1YQ1lQ1>Q44f:O2S4WQ1sQ4WQ1tQ4WO1Q1mQ11f0Q46O3S4XO3O2S4YO1O1Q4YQ43O3Q4Bn0100000020100Q1|O4Q4<O3pB0125Q12Q11Q1uQ11Q14Q17Q1AQ10Q16Q16Q10Q40Q1jQ1kQ1YQ1lQ4WQ1sQ4Wf0Q47O3O2S4ZO1O1Q4ZQ43O3Q4Bn0100000020100Q1|O4Q4<O3pB0124Q12Q10Q1>Q1lQ1rQ1sQ4TQ1uQ1yO3S4[O2S4\f9O2S4]Q10Q14Q17Q1AQ10Q16Q16Q10Q40Q1jQ1kQ1Yf0O1O1f0Q43O3S4^Q4Bn0100000020000Q1|O4Q4<O3pB0126Q12Q11Q1YQ4\O1Q11Q14Q17Q1AQ10Q16Q16Q10Q40Q1jQ1kf0O1Q1>Q1lQ44Q1sQ4WQ45Q47O3O2f:O2Q43O3Q4Bn0100000020100Q1|O4Q4<O3pB0124Q12Q11Q1zQ11Q14Q17Q1AQ10Q16Q16Q10Q40Q1jQ1kQ1YQ1lQ44f0O2S4_O1O1S4`Q1>Q4_f:O2Q43O3Q4Bn0100000020100Q1|O4Q4<O3pB0124Q1iQ16Q16Q14Q17Q1AQ10Q16Q16Q10f0Q1jQ1kQ1YQ1lQ1lQ1df3Q1:Q1Nf3O1f2O2O2S4aQ1mQ11Q1IQ4aO1Q1;Q1=Q4aO1Q1YQ4aO1O2S4bO3O2S4cQ1sQ4cQ1tQ4cO1Q1mQ11Q1IQ4cO1Q1:Q4bQ1wQ1xO1O2O3O3O2S4dO1O1S4eQ1>Q4df;O2Q4bO3Q1>Q4af;O2n0100000020100Q1|O4Q1AQ10Q16Q1>Q16Q10f0Q1jQ4eQ4dQ4bO3S4fQ4an0100000020100S4gf;O2Q1|O4O3f0Q12Q10Q1>Q4:f:O2S4hQ10Q14Q17Q1AQ10Q16f0Q1|O4S4iQ1AQ10Q16Q1>Q4ff;O2Q1|O4O3pB0126Q3jQ17Q1AQ10Q16Q4hQ1|O4O2Q1jQ49Q1>Q48f:O2Q43O3g02S>S4jQ49Q48f:Q43O4O6Q3jQ17Q1AQ10Q16Q4BQ1|O4O2i291bn0112901020100pB2129Q4[g02?WS4kQ1rf9Q1uQ1yO4O6Q1YQ4]O1g02AJS4lQ4\f9O2O6Q1lQ4TQ4[O2g02OAS4mQ1rf9Q4[O3O6Q1tQ4TO1g02Q2S4nQ1rf9O2O6Q1IQ4TO1g021SS4oQ1rf9O2O6Q1lQ4=Q1qO2Q4mQ1ff9Q1qO3O6Q1YQ4=O1Q4lQ1ff9O2O6Q1NQ4=O1g02C8S4pQ1ff9O2O6Q1=Q4=O1g02U8S4qQ1ff9O2O6Q1IQ4=O1Q4oQ1ff9O2O6Q1dQ1>f1f9O2S4rQ1eO2g02VhS4sf1f9Q1eO3O6Q1NQ4rO1Q4pf1f9O2O6Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:Q1NQ1dQ1>Q20Q10Q11Q1AQ10Q11f1f0O4S4tO3S4uf9O2S4vQ1:Q1NQ4vO1Q2<Q10Q11Q4tO3S4wO2O2S4xO1Q1YQ4xO1S4yO2O2Q1jQ1kQ1YQ1lQ1lQ4xQ1mQ11Q1IQ4xO1Q1;Q1=Q4xO1Q4yO2S4zO3O2S4{Q1sQ4{Q1tQ4{O1Q1mQ11Q1IQ4{O1Q1:Q4zQ1wQ1xO1O2O3O3O2S4|O1O1Q4|Q4zO3Q4xn0100000020100Q1|O4Q1AQ10Q16Q1>Q20Q10Q16Q1}O3S4}f9O2Q2<Q10Q16Q1}O3S4~O4O3epB0122i2:2s2pB012:f1f0O2n2001128010121126124S50pB2128Q3[g02X]S51Q3Kf4Q3NQ3EO4O6n0112901020101pB2129Q1^Q3YO1g01n4S52Q3Xf3O2O6Q1_Q3IO1g01ogS53Q3Hf3O2O6Q1NQ3IO1Q4pQ3Hf3O2O6Q1=Q3IO1Q4qQ3Hf3O2O6Q1BQ39O1g02ZMS54Q38f3O2O6Q12Q10Q1>Q1BQ35O1S55f3O2S56Q10Q14Q17Q3JQ1AQ10Q16Q1>Q20Q10Q16Q16Q17Q1]Q1^Q1_Q1BQ3BO1S57O1O1Q1KO2Q1AQ10Q16Q57Q1`O4S58Q15Q10Q11Q17Q1aQ57Q1bQ1:Q1=Q57O1S59Q1NQ57O1O2S5:O1S5;Q3EO3S5<Q1}n2001120000121121122n0100000020101S5=O3f4O2Q2<Q10Q16Q5=O3O4S5>O3pB0126Q12Q11Q1=Q55O1Q11Q14Q17Q16Q17Q1]Q1^Q1_Q1>Q57f4O2S5?O1O1Q1KO2S5@Q1AQ10Q16Q5?Q1`O4S5AQ15Q10Q11Q17Q1aQ5?Q1bQ1:f0Q1NQ5?O1O2O1Q3EO3Q1}n2001120000121121122n0100000020101Q5>O3pB0124Q12Q11Q1NQ55O1Q11Q14Q17Q16Q17Q5@Q5AQ15Q10Q11Q17Q1aQ5?Q1bQ1:Q59f0O2O1Q3EO3Q1}n2001120000121121122n0100000020101Q5>O3pB0124Q12Q3VQ3WQ1_Q55O1S5Bf3O2S5CQ3VQ14Q17Q16Q17Q3ZQ5AQ15Q10Q11Q17Q1aQ5?Q5;Q3EO3S5DQ1}n2001120000121121122S5En0100000020101Q5>O3pB0127Q12Q11Q1^Q5BO1S5FQ11Q14Q17Q16Q17Q3^Q5AQ5En0100000020101Q5>O3pB0124Q1]Q5FQ1KO2Q16Q16Q14Q17Q16Q17f0Q1AQ10Q16Q1>Q1BQ3cO1S5Gf5O2S5HQ1`O4Q15Q10Q11Q17Q1aQ5HQ1bQ1:Q1=Q5GO1Q1NQ5GO1O2O1S5IQ3gO3Q1}n2001120000121121122n0100000020101Q1AQ10Q16Q1>Q20Q10Q16Q16Q17f0Q1AQ10Q16Q5GQ1`O4Q15Q10Q11Q17Q1aQ5GQ5IQ3gO3Q1}n2001120000121121122S5Jn0100000020101S5KO3f5O2Q2<Q10Q16Q5KO3O4O3f0Q3jQ17Q1AQ10Q16Q1>Q20Q10Q16Q58O3f4O2Q2<Q10Q16Q58O3O4O2Q12Q18Q1AQ10Q11Q1>Q20Q10Q11Q5<O3f4O2Q2<Q10Q11Q5<O3O4Q18Q14Q17Q3kQ1AQ10Q16Q1>Q20Q10Q16Q5JO3f5O2Q2<Q10Q16Q5JO3O4O3pB0128Q5<Q18Q50pB2128Q5DQ51Q57f4Q5:Q3EO4O6n0112901020101pB2129Q1^Q5CO1Q52Q5Bf3O2O6Q1_Q56O1Q53Q55f3O2O6Q1NQ56O1Q4pQ55f3O2O6Q1=Q56O1Q4qQ55f3O2O6Q1BQ3:O1Q54Q35f3O2O6n0112901020101pB2129Q1]Q1^Q1_Q1?O1O1Q1KO2Q16Q16Q14Q17Q16Q17f0Q1AQ10Q16Q1>f5f4O2S5LQ1`O4Q15Q10Q11Q17Q1aQ5LQ1bQ1:Q1=Q5LO1Q1NQ5LO1O2O1Q3>O3Q1}n2001120000121121122n0100000020001Q1AQ10Q16Q1>Q20Q10Q16Q16Q17f0Q1AQ10Q16f5Q1`O4Q15Q10Q11Q17Q1af5Q1bQ1:Q1=f5O1Q1Nf5O1O2O1Q3>O3Q1}n2001120000121121122S5Mn0100000020001S5NO3f4O2Q2<Q10Q16Q5NO3O4O3f0Q3jQ17Q1AQ10Q16Q1>Q20Q10Q16Q1AQ10Q16f4Q1`O4S5OO3f3O2Q2<Q10Q16Q5OO3O4O2Q12Q18Q1AQ10Q11Q1>Q20Q10Q11Q1af4Q1bQ1:Q1=Q3<O1Q1NQ3<O1O2S5PO1S5QQ31O3S5RO3f3O2Q2<Q10Q11Q5RO3O4Q18Q14Q17Q3kQ1AQ10Q16Q1>Q20Q10Q16Q5MO3f4O2Q2<Q10Q16Q5MO3O4O3pB0128Q5RQ18Q15Q10Q11Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:Q1NQ1dQ1>Q3lf5O2S5SQ1:Q1NQ5SO1Q3nO2O2S5TO1Q1YQ5TO1S5UO2O2Q1jQ1kQ1YQ1lQ1lQ5TQ1mQ11Q1IQ5TO1Q1;Q1=Q5TO1Q5UO2S5VO3O2S5WQ1sQ5WQ1tQ5WO1Q1mQ11Q1IQ5WO1Q1:Q5VQ1wQ1xO1O2O3O3O2S5XO1O1Q5XQ5VO3Q5Tn0100000020100Q1|O4Q1AQ10Q16Q1>Q3tf5O2Q3uO4O3f0Q10Q11Q12Q11Q1Nf1O1Q11Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:Q1NQ1dQ1>f2f9O2Q3vO2S5YO1Q1YQ5YO1S5ZO2O2Q1jQ1kQ1YQ1lQ1lQ5YQ1mQ11Q1IQ5YO1Q1;Q1=Q5YO1Q5ZO2S5[O3O2S5\Q1sQ5\Q1tQ5\O1Q1mQ11Q1IQ5\O1Q1:Q5[Q1wQ1xO1O2O3O3O2S5]O1O1Q5]Q5[O3Q5Yn0100000020100Q1|O4Q1AQ10Q16Q1>Q4;f9O2Q1|O4S5^O3pB0124Q12Q10Q1>Q1ff8O2S5_Q10Q14Q17Q4AQ5^O3pB0126Q12Q2>Q1nQ2>Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:Q1NQ1>Q3|f9O2S5`O1Q1YQ5`O1S5aO2O2S5bQ1jQ1kQ1YQ1lQ1lQ5`Q1mQ11f0Q1;Q1=Q5`O1Q5aO2S5cO3O2S5dQ1sQ5dQ1tQ5dO1Q1mQ11Q1IQ5dO1Q1:Q5cQ1wQ1xO1O2O3O3O2S5eO1O1Q5eQ5cO3Q5`n0100000020100Q1|O4Q5^O3pB0125Q12Q11Q1oQ11Q14Q17Q1AQ10Q16Q16Q10Q5bQ1jQ1kQ1YQ1lQ1lQ5`Q1mQ11Q41Q1;f0Q5aO2S5fO3O2S5gQ1sQ5gQ1tQ5gO1Q1mQ11Q1IQ5gO1Q1:Q5fQ1wQ1xO1O2O3O3O2S5hO1O1Q5hQ5fO3Q5`n0100000020100Q1|O4Q5^O3pB0124Q12Q11Q1gQ11Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:f0Q5aO2O2Q1jQ1kQ1YQ1lQ1lQ5`Q1mQ11Q41Q1;Q42Q5aO2S5iO3O2S5jQ1sQ5jQ1tQ5jO1Q1mQ11Q1IQ5jO1Q1:Q5iQ1wQ1xO1O2O3O3O2S5kO1O1Q5kQ5iO3Q5`n0100000020100Q1|O4Q5^O3pB0124Q12Q11Q1hQ11Q14Q17Q1AQ10Q16Q16Q10Q4NQ1jQ1kQ1YQ1lQ1lQ5`Q4PO2S5lQ1sQ5lQ1tQ5lO1Q1mQ11Q1IQ5lO1Q4RO3O3O2S5mO1O1Q5mQ4OO3Q5`n0100000020100Q1|O4Q5^O3pB0124Q12Q10Q1>Q1rf8O2S5nQ10Q14Q17Q1AQ10Q16Q16Q10Q40Q4VQ5`n0100000020100Q1|O4Q5^O3pB0126Q12Q2>Q1vQ2>Q14Q17Q1AQ10Q16Q16Q10Q40Q1jQ1kQ1YQ1lQ1>Q44f9O2S5oQ1sQ5oQ1tQ5oO1Q4XO3O2S5pO1O1Q5pQ43O3Q5`n0100000020100Q1|O4Q5^O3pB0125Q12Q11Q1uQ11Q14Q17Q1AQ10Q16Q16Q10Q40Q1jQ1kQ1YQ1lQ5oQ1sQ5of0Q47O3O2S5qO1O1Q5qQ43O3Q5`n0100000020100Q1|O4Q5^O3pB0124Q12Q10Q1>Q1lQ1rQ1sQ5nQ1uQ1yO3S5rO2S5sf8O2S5tQ10Q14Q17Q1AQ10Q16Q16Q10Q40Q4^Q5`n0100000020000Q1|O4Q5^O3pB0126Q12Q11Q1YQ5sO1Q11Q14Q17Q1AQ10Q16Q16Q10Q40Q1jQ1kf0O1Q1>Q1lQ44Q1sQ5oQ45Q47O3O2f9O2Q43O3Q5`n0100000020100Q1|O4Q5^O3pB0124Q12Q11Q1zQ11Q14Q17Q1AQ10Q16Q16Q10Q40Q1jQ4`Q1>Q4_f9O2Q43O3Q5`n0100000020100Q1|O4Q5^O3pB0124Q1iQ16Q16Q14Q17Q1AQ10Q16Q16Q10f0Q1jQ4eQ1>Q4df:O2Q4bO3Q1>Q4af:O2n0100000020100Q1|O4Q1AQ10Q16Q1>Q4gf:O2Q1|O4O3f0Q12Q10Q1>Q4:f9O2S5uQ10Q14Q17Q4iQ1AQ10Q16Q1>Q4ff:O2Q1|O4O3pB0126Q3jQ17Q1AQ10Q16Q5uQ1|O4O2Q1jQ49Q1>Q48f9O2Q43O3Q4jQ49Q48f9Q43O4O6Q3jQ17Q1AQ10Q16Q5`Q1|O4O2n0112901020100pB2129Q5rQ4kQ1rf8Q1uQ1yO4O6Q1YQ5tO1Q4lQ5sf8O2O6Q1lQ5nQ5rO2Q4mQ1rf8Q5rO3O6Q1tQ5nO1Q4nQ1rf8O2O6Q1IQ5nO1Q4oQ1rf8O2O6Q1lQ5_Q1qO2Q4mQ1ff8Q1qO3O6Q1YQ5_O1Q4lQ1ff8O2O6Q1NQ5_O1Q4pQ1ff8O2O6Q1=Q5_O1Q4qQ1ff8O2O6Q1IQ5_O1Q4oQ1ff8O2O6Q1dQ1>f1f8O2S5vQ1eO2Q4sf1f8Q1eO3O6Q1NQ5vO1Q4pf1f8O2O6Q14Q17Q1AQ10Q16Q16Q10Q19Q1cQ1:Q1NQ1dQ1>Q4uf8O2S5wQ1:Q1NQ5wO1Q4wO2O2S5xO1Q1YQ5xO1S5yO2O2Q1jQ1kQ1YQ1lQ1lQ5xQ1mQ11Q1IQ5xO1Q1;Q1=Q5xO1Q5yO2S5zO3O2S5{Q1sQ5{Q1tQ5{O1Q1mQ11Q1IQ5{O1Q1:Q5zQ1wQ1xO1O2O3O3O2S5|O1O1Q5|Q5zO3Q5xn0100000020100Q1|O4Q1AQ10Q16Q1>Q4}f8O2Q4~O4O3epB0122pB012:f1f0O2n2001128010121126124pB2128Q1aQ3<Q5QQ31O3Q51f4f3Q5PQ31O4O6n0112901020001pB2129n0112901020101pB2129Q1ZQ2zQ2{O2g02DiQ2yf1Q2{O3O6Q1YQ2zO1Q4lQ2yf1O2O6Q1=Q2zO1Q4qQ2yf1O2O6Q1DQ2rQ2xO2g02\?Q2qf1Q2xO3O6Q1VQ2rO1g02^6Q2qf1O2O6Q1EQ2hQ2pO2g02_iQ2gf1Q2pO3O6Q1=Q2hO1Q4qQ2gf1O2O6Q1FQ2ZQ2fO2g02a]Q2Yf1Q2fO3O6Q1SQ2ZO1g02cTQ2Yf1O2O6Q1GQ1>f2f1O2S5}Q2XO2g01lBf2f1Q2XO3O6Q1NQ5}O1S5~Q4pf2f1O2O6Q1=Q5}O1S60Q4qf2f1O2O6Q1MQ5}O1S61g02eGf2f1O2O6Q1IQ5}O1S62Q4of2f1O2O6Q13Q5}O1S63g02g:f2f1O2O6Q14Q17Q15Q10Q11Q17Q16Q18Q19Q1:f0Q1;Q63Q1<O2O2Q60O2Q1AQ10Q11Q1BQ16Q10Q1CQ1=Q1DQ1EQ1FQ1GQ5}Q1HQ11Q62Q1KQ62f0Q1LQ1;f0Q1LQ1;Q1;Q61Q5~O2Q60O2O1S64O2O1O6O2S65Q1LQ1;Q1SQ65O1f0O2O1O2S66Q1;Q1=Q66O1f0O2O2S67Q1;Q1VQ67O1f0O2O2S68O1S69Q1YQ68O1O2Q1ZQ68Q69O2Q68n0100000020101O1Q1LQ1:Q64f0O2O1O4Q1AQ10Q11Q5}Q64O4n0100000020100Q1~n2001120000121121123Q1AQ10Q16Q1>Q20Q10Q16Q15Q10Q11Q17Q16Q18Q30Q1AQ10Q11Q1BQ16Q10Q1CQ2{Q2}O2Q2~Q2yn0100000020101O1Q1LQ1:Q2Wf0O2O1O4Q1AQ10Q11f2Q2WO4n0100000020100Q1~n2001120000121121123S6:O3f1O2Q2<Q10Q16Q6:O3O4O3eQ14Q17g01:nS6;Q5}f0O2Q1AQ10Q16Q1>Q20Q10Q16Q6;f2f0O2S6<O3f1O2Q2<Q10Q16Q6<O3O4O3ei2;2wspB012;i2<1vpB012<pB0121o").
Qed.

Lemma fill_window_loop_cao : forall f s v ws,
  fill_window_loop f (cset_ao s v) ws = cset_ao (fill_window_loop f s ws) v.
Proof.
  induction f as [|f IH]; intros s v ws; cbn [fill_window_loop]; [reflexivity|].
  rewrite fill_window_body_cao. destruct (fill_window_body s ws) as [s1 brk]. cbn [fst snd].
  destruct brk; [reflexivity|]. cao. destruct (_ && _); [apply IH | reflexivity].
Qed.

Lemma fill_window_high_cao : forall s v, fill_window_high (cset_ao s v) = cset_ao (fill_window_high s) v.
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSafe ()) [] "p%1p%2p'2g0000S10g001TS11g01<PS12g01<nS13g00DeS14f1O1Q13g01>@S15Q10g007iS16Q10g00<iS17g02hhS18g01>ZS19f2f1O2S1:O1S1;g00H6S1<Q1:O1S1=O2Q16Q10Q17Q1;g002OS1>g006IS1?Q1:O1g00IYS1@Q1:O1S1AO2S1BO2S1Cg02jJS1Dg00AoS1EQ1:g02kmS1FQ11f0Q1Bg00FaS1GQ16Q11Q17g02mDS1Hg002lS1IQ1=Q1BO2S1JO2Q1HQ1Jn0100000020000S1KO1g00FCS1LO5O2Q1>Q1BQ1KO2O2Q16Q10Q17Q1;Q1>Q1BQ1HO2S1MO2S1NQ1DQ1EQ1:Q1FQ11f0Q1;Q1GQ16Q11Q17Q1IQ1=Q1;O2S1OQ1IQ1MQ1;O2S1PO2Q1OQ1Pn0100000020000S1QO1Q1LO5O2S1RQ1>Q18Q1RO1Q1QO2O2Q1:n0100000020100n0100000020101Q1:n0100000020100Q19Q16Q10Q17Q18f2O1Q1<f2O1O2S1SQ16Q10Q17Q18f2O1Q1>Q1?f2O1Q1@f2O1O2S1TO2S1UQ1DQ1Ef2Q1FQ11Q14f2O1Q1TQ1GQ16Q11Q17Q1HQ1IQ1<f2O1Q1TO2S1VO2Q1HQ1Vn0100000020000S1WO1Q1LO5S1XO2S1YQ1>Q1TQ1WO2S1ZO2S1[Q16Q10Q17Q18f2O1Q1>Q1TQ1HO2S1\O2S1]Q1DQ1Ef2Q1FQ11Q14f2O1Q18f2O1Q1GQ16Q11Q17Q1IQ1<f2O1Q18f2O1O2S1^Q1IQ1\Q18f2O1O2S1_O2Q1^Q1_n0100000020000S1`O1Q1LO5S1aO2S1bQ1>Q18Q1bO1Q1`O2S1cO2f2n0100000020100n0100000020101f2n0100000020100f1O2S1dO3i201apB0120Q12Q11Q1<f1O1Q11Q15Q10Q16Q10Q17Q1;f0O2Q16Q10Q1CQ1DQ1EQ1:Q1FQ11Q14f2O1Q1BQ1GQ16Q11Q17Q1HQ1If0Q1BO2S1eO2Q1HQ1en0100000020000S1fO1Q1LO5O2Q1>Q1BQ1fO2O2Q16Q10Q1NQ1DQ1EQ1:Q1FQ11Q14f2O1Q1;Q1GQ16Q11Q17Q1If0Q1;O2S1gQ1PO2Q1gQ1Pn0100000020000S1hO1Q1LO5O2S1iQ1>Q18Q1iO1Q1hO2O2Q1:n0100000020100n0100000020101Q1:n0100000020100Q1dO3i211zpB0121Q12Q11Q1?f1O1Q11Q15Q10Q16Q10Q17Q1;Q1<f2O1O2S1jQ16Q10Q17Q1;Q1>f0Q1AO2S1kO2Q1DQ1EQ1:Q1FQ11Q14f2O1Q1kQ1GQ16Q11Q17Q1HQ1IQ1<f2O1Q1kO2S1lO2Q1HQ1ln0100000020000S1mO1Q1LO5O2Q1>Q1kQ1mO2O2Q16Q10Q17Q1;Q1>Q1kQ1HO2S1nO2Q1DQ1EQ1:Q1FQ11Q14f2O1Q1;Q1GQ16Q11Q17Q1IQ1<f2O1Q1;O2S1oQ1IQ1nQ1;O2S1pO2Q1oQ1pn0100000020000S1qO1Q1LO5O2S1rQ1>Q18Q1rO1Q1qO2O2Q1:n0100000020100n0100000020101Q1:n0100000020100Q1dO3pB0121Q12Q11Q1@f1O1Q11Q15Q10Q16Q10Q1jQ16Q10Q17Q1;Q1>Q1?f2O1f0O2S1sO2Q1DQ1EQ1:Q1FQ11Q14f2O1Q1sQ1GQ16Q11Q17Q1HQ1IQ1<f2O1Q1sO2S1tO2Q1HQ1tn0100000020000S1uO1Q1LO5O2Q1>Q1sQ1uO2O2Q16Q10Q17Q1;Q1>Q1sQ1HO2S1vO2Q1DQ1EQ1:Q1FQ11Q14f2O1Q1;Q1GQ16Q11Q17Q1oQ1IQ1vQ1;O2S1wO2Q1oQ1wn0100000020000S1xO1Q1LO5O2S1yQ1>Q18Q1yO1Q1xO2O2Q1:n0100000020100n0100000020101Q1:n0100000020100Q1dO3pB0121Q12Q11Q18f1O1Q11Q15Q10Q16Q10Q17f0Q1<f2O1O2Q16Q10Q17f0Q1TO2Q1DQ1EQ1:Q1XO2Q1ZO2Q16Q10Q17f0Q1\O2Q1DQ1EQ1:Q1FQ11Q14f2O1f0Q1GQ16Q11Q17Q1IQ1<f2O1f0O2S1zQ1IQ1\f0O2S1{O2Q1zQ1{n0100000020000S1|O1Q1LO5O2S1}Q1>Q18Q1}O1Q1|O2O2Q1:n0100000020100n0100000020101Q1:n0100000020100Q1dO3pB0121Q12Q10Q19Q1Ef1Q1FQ11Q14f1O1Q1>Q1?f1O1Q1@f1O1O2S1~Q1GQ16Q11Q17Q1HQ1IQ1<f1O1Q1~O2S20O2Q1HQ20n0100000020000S21O1Q1LO5S22O2S23f0O2S24Q10Q15Q10Q16Q10Q1SQ16Q10Q1UQ1Df0Q1ZO2Q16Q10Q1]Q1DQ1EQ1:Q1aO2S25Q1>Q18Q25O1Q1`O2O2Q1:n0100000020100n0100000020001Q1:n0100000020100Q1dO3i221dpB0122Q12Q10Q19Q1Ef1Q1FQ11Q14f1O1Q18f1O1Q1GQ16Q11Q17Q1IQ1<f1O1Q18f1O1O2S26Q1IQ1>Q1~Q1HO2S27Q18f1O1O2S28O2Q26Q28n0100000020000S29O1Q1LO5S2:O2S2;f0O2S2<Q10Q15Q10Q16Q10Q1SQ16Q10Q1UQ1DQ19Q1Yf1O2Q1ZO2S2=Q16Q10Q1]Q1Df0Q1>Q18f0O1Q1`O2O2Q1:n0100000020000n0100000020101Q1:n0100000020100Q1dO3pB0122Q12Q11Q18Q2;O1S2>Q11Q15Q10Q16Q10Q1SQ16Q10Q1UQ2=Q16Q10Q1]Q1DQ19Q1bf1O2S2?Q1>f0Q1`O2O2Q1:n0100000020100n0100000020101Q1:n0100000020100Q1dO3pB0121Q12Q10Q19Q1DQ23Q1>Q1~Q21O2S2@O2S2Af0O2Q10Q15Q10Q16Q10Q1SQ16Q10Q1Uf0Q16Q10Q1]Q1DQ2?Q1cO2Q1:n0100000020100n0100000020001Q1:n0100000020100Q1dO3pB0122Q12Q10Q19Q1DQ2;Q1>Q2>Q29O2S2BO2S2Cf0O2Q10Q15Q10Q16Q10Q1SQ16Q10Q1UQ19Q1[f1O2Q16Q10Q1]f0Q1:n0100000020000n0100000020100Q1:n0100000020100Q1dO3pB0122Q17Q18f1O1Q1<f1O1O2S2DQ16Q16Q15Q10Q16Q10f0Q16Q10Q17Q18f3O1Q1>Q1?f3O1Q1@f3O1O2S2EO2S2FQ19Q1DQ1Ef3Q1FQ11Q14f3O1Q2EQ1GQ16Q11Q17Q1HQ1IQ1<f3O1Q2EO2S2GO2Q1HQ2Gn0100000020000S2HO1Q1LO5O2Q1>Q2EQ2HO2O2S2If2O2S2JQ16Q10Q17Q18f3O1Q1>Q2EQ1HO2S2KO2S2LQ19Q1DQ1Ef3Q1FQ11Q14f3O1Q18f3O1Q1GQ16Q11Q17Q1IQ1<f3O1Q18f3O1O2S2MQ1IQ2KQ18f3O1O2S2NO2Q2MQ2Nn0100000020000S2OO1Q1LO5O2S2PQ1>Q18Q2PO1Q2OO2O2S2Qf2O2Q19f3f2O2S2Rn0100000020100n0100000020101Q2Rn0100000020100Q19Q16Q10f0Q16Q10Q2FQ2IQ16Q10Q2LQ2Qf3n0100000020100n0100000020101f3n0100000020100f2O2O3f0Q1UQ16Q16Q15Q10Q16Q10f0Q19Q1DQ1Ef4Q1FQ11Q14f4O1Q1>Q1?f4O1Q1@f4O1O2S2SQ1GQ16Q11Q17Q1HQ1IQ1<f4O1Q2SO2S2TO2Q1HQ2Tn0100000020000S2UO1Q1LO5O2Q1>Q2SQ2UO2O2S2Vf3O2Q16Q10Q17Q18f4O1Q1>Q2SQ1HO2S2WO2S2XQ19Q1DQ1Ef4Q1FQ11Q14f4O1Q18f4O1Q1GQ16Q11Q17Q1IQ1<f4O1Q18f4O1O2S2YQ1IQ2WQ18f4O1O2S2ZO2Q2YQ2Zn0100000020000S2[O1Q1LO5O2S2\Q1>Q18Q2\O1Q2[O2O2S2]f3O2S2^Q19f4f3O2S2_n0100000020100n0100000020101Q19Q16Q10f0Q2VQ16Q10Q2XQ2]f4n0100000020100n0100000020101f3O2O3f0g01Z7S2`Q10Q2JO2Q2LQ16Q16Q15Q10Q16Q10f0Q19Q1DQ1Ef5Q1FQ11Q14f5O1Q18f5O1Q1GQ16Q11Q17Q1IQ1<f5O1Q18f5O1O2S2aQ1IQ1>Q1>Q1?f5O1Q1@f5O1O2Q1HO2Q18f5O1O2S2bO2Q2aQ2bn0100000020000S2cO1Q1LO5O2S2dQ1>Q18Q2dO1Q2cO2O2S2ef4O2Q19f5f4O2n0100000020100Q19Q16Q10f0Q2ef5n0100000020100f4O2O3f0Q2`Q10Q2^O2Q2`Q10Q2_O2i231bn0112301020100pB2123n0112301020101pB2123Q2`Q10Q1:O2n0112301020100pB2123Q1DQ2<Q2BO2g02naS2fQ2;f0Q2BO3O6Q1DQ24Q2@O2Q2fQ23f0Q2@O3O6Q18Q2<O1g030WS2gQ2;f0O2O6Q1EQ19f1f0O2S2hQ2:O2g01lBS2if1f0Q2:O3O6Q1EQ2hQ22O2Q2if1f0Q22O3O6Q18Q2hO1S2jQ2gf1f0O2O6Q1@Q2hO1S2kg02C8f1f0O2O6Q1?Q2hO1S2lg02U8f1f0O2O6Q1<Q2hO1S2mg02eGf1f0O2O6Q14Q2hO1S2ng021Sf1f0O2O6Q15Q10Q16Q10Q17Q2jQ2mO2Q16Q10Q17Q2jQ1>Q2lQ2kO2S2oO2Q1DQ1EQ2hQ1FQ11Q2nQ2oQ1GQ16Q11Q17Q1HQ1IQ2mQ2oO2S2pO2Q1HQ2pn0100000020000S2qO1Q1LO5O2Q1>Q2oQ2qO2O2Q16Q10Q17Q2jQ1>Q2oQ1HO2S2rO2Q1DQ1EQ2hQ1FQ11Q2nQ2jQ1GQ16Q11Q17Q1IQ2mQ2jO2S2sQ1IQ2rQ2jO2S2tO2Q2sQ2tn0100000020000S2uO1Q1LO5O2S2vQ1>Q18Q2vO1Q2uO2O2Q2hn0100000020100n0100000020101Q2hn0100000020100Q19Q16Q10Q2DQ16Q10Q17Q18f1O1Q1~O2Q2AQ16Q10Q17Q18f1O1Q27O2Q2Cf1n0100000020100n0100000020101f1n0100000020100f0O2O3eQ15Q10g032IS2wQ2hO1Q19Q2wf1O1f0O2O3ei241vpB0124i251spB0125o").
Qed.

Lemma fill_window_cao : forall s v, fill_window (cset_ao s v) = cset_ao (fill_window s) v.
Proof.
  intros s v. unfold fill_window. cbv zeta. cao. rewrite fill_window_loop_cao. apply fill_window_high_cao.
Qed.

Lemma setdict_inner_cao : forall f s v str n,
  setdict_inner f (cset_ao s v) str n = (cset_ao (fst (setdict_inner f s str n)) v, snd (setdict_inner f s str n)).
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSafe ()) [] "p%1p%2p'2g023AS10g023`Q10g0000S11g001TS12Q12Q12g01>@S13g00:MQ11Q12O2S14g033kS15f4g01>ZS16f3f2O2S17f1f0O4g00:mS18Q11Q12Q16g00:0S19Q11Q12Q15f4f3f1f0O4S1:O3f2O2g01X7S1;Q11Q12Q1:O3O4O3i201npB1120i213strpB1121i221vpB1122i231spB1123S1<i241fpB0124Q11Q12Q12Q12g01Z7S1=Q14Q18Q11Q12Q16Q19Q11Q12Q18Q11Q12f3f1O4S1>O3f2O2Q1;Q11Q12Q1>O3O4O2Q13Q14Q15g024AS1?Q17f1f0O4Q18Q11Q12Q16Q19Q11Q12Q15Q1?f3f1f0O4S1@O3f2O2Q1;Q11Q12Q1@O3O4O3epB0120pB0121pB0122pB0123Q10Q1<Q11Q12Q12Q12g01<PS1Ag01<nS1Bg00DeS1Cf3O1Q1BQ13Q14g007iS1DQ14g024`S1Eg00Q=S1Fg002lS1Gf1g00b\S1Hg00c:S1IO1O2S1Jg00FCS1KO2O1S1LQ15f6g025>S1Mg026[S1Ng00\nS1OQ16f4f3O2S1Pg00_bS1QQ1Pg00a?S1RQ1PO1g00^LS1SQ12f0g002OS1Tf2Q1Gg00WjQ1HQ1IO1O2S1UO2S1VO3O3S1WO2S1Xg0288S1YQ12g029NS1ZQ1XO1g02:jS1[f2g02;HS1\Q1XO1O2Q1SQ12g02<fS1]Q1XO1Q1WO3O4O2S1^Q1YQ12Q1]Q1^O1Q1Wg02>BS1_f2O1O4O2S1`Q1Tf2Q1HQ1IO1O2S1aQ1JO4Q18Q11Q12Q1`Q1aO4n0100000020101Q18Q11Q12Q16Q19Q11Q12Q1DQ14Q1LQ15f6Q1MQ1NQ1Of4Q1Qf4Q1Rf4O1Q1SQ12Q1Cf4O1Q1VO3S1bO3S1cO2S1dQ1YQ12Q1ZQ1dO1Q1[f2Q1\Q1dO1O2Q1SQ12Q1]Q1dO1Q1cO3O4O2S1eQ1YQ12Q1]Q1eO1Q1cQ1_f2O1O4O2S1fQ1aQ1JO4Q18Q11Q12Q1fQ1aO4S1gn0100000020101S1hO3f3O2Q1;Q11Q12Q1hO3O4S1iO3i251apB0125Q1AQ12Q1Rf3O1Q12Q13Q14Q1DQ14Q1LQ15f6Q1MQ1NQ1OQ1PQ1QQ1Pf0Q1bO3S1jO2S1kQ1YQ12Q1ZQ1kO1Q1[f2Q1\Q1kO1O2Q1SQ12Q1]Q1kO1Q1jO3O4O2S1lQ1YQ12Q1]Q1lO1Q1jQ1_f2O1O4O2S1mQ1aQ1JO4Q18Q11Q12Q1mQ1aO4n0100000020101Q1iO3i261zpB0126Q1AQ11Q16Q1Of3Q1QQ17Q1Rf3O1Q1SQ12Q1Cf3O1Q1Tf1Q1UO2S1nO3S1oO3S1pO2S1qf2O2S1rQ11Q13Q14Q1DQ14Q1LQ15f6Q1MQ1Nf0Q1YQ12Q1Zf0O1Q1[f2Q1\f0O1O2Q1SQ12Q1]f0O1Q1QQ1PQ1Rf4O1Q1bO3S1sO3O4O2S1tQ1YQ12Q1]Q1tO1Q1sQ1_f2O1O4O2S1uQ1aQ1JO4Q18Q11Q12Q1uQ1aO4n0100000020101Q1iO3i271dpB0127Q1AQ12Q1\Q1qO1S1vQ12Q13Q14Q1DQ14Q1LQ15f6Q1MQ1NQ16Q1Of4Q1sO2S1wf3O2S1xQ1YQ12Q1ZQ1xO1Q1[f2f0O2Q1SQ12Q1]Q1xO1Q1sO3S1yO4O2S1zQ1YQ12Q1]Q1zO1Q1sQ1_f2O1O4O2S1{Q1aQ1JO4Q18Q11Q12Q1{Q1aO4n0100000020101Q1iO3pB0126Q1AQ1BQ1ZQ1qO1S1|Q1BQ13Q14Q1DQ14Q1LQ15f6Q1MQ1NQ1xQ1YQ12f0Q1[f2Q1\Q1wO1O2S1}Q1yO4O2S1~Q1YQ12Q1]Q1~O1Q1sQ1_f2O1O4O2S20Q1aQ1JO4Q18Q11Q12Q20Q1aO4n0100000020101Q1iO3pB0125Q1AQ1BQ1]Q1qO1S21Q1BQ13Q14Q1DQ14Q1LQ15f6Q1MQ1NQ1xQ1YQ12Q1ZQ1wO1S22Q1}Q1SQ12f0Q1sO3O4O2S23Q1YQ12Q1]Q23O1Q1sQ1_f2O1O4O2S24Q1aQ1JO4Q18Q11Q12Q24Q1aO4n0100000020101Q1iO3pB0125Q1AQ11Q16Q1NQ1qQ1YQ12Q1|Q1[f1Q1vO2Q1SQ12Q21Q1pO3O4S25O2S26f2O2S27Q11Q13Q14Q1DQ14Q1LQ15f6Q1Mf0Q1YQ12Q1]f0O1Q1sQ1_f2O1O4O2S28Q1aQ1JO4Q18Q11Q12Q28Q1aO4n0100000020000Q1iO3pB0127Q1AQ1BQ1]Q26O1S29Q1BQ13Q14Q1DQ14Q1LQ15f6Q1MQ16Q1NQ1wQ1YQ12Q22Q1}Q1SQ12Q1]Q1wO1Q1sO3O4O2f3O2Q1YQ12f0Q1sQ1_f2O1O4O2S2:Q1aQ1JO4Q18Q11Q12Q2:Q1aO4n0100000020101Q1iO3pB0125Q1AQ11Q16Q1MQ26Q1YQ12Q29Q1pQ1_f1O1O4S2;O2f2O2Q11Q13Q14Q1DQ14Q1LQ15f6f0Q1aQ1JO4Q18Q11Q12f0Q1aO4n0100000020000Q1iO3pB0127Q1AQ12Q1Qf3Q1Rf3O1Q1oO3S2<Q12Q13Q14Q1DQ14Q1LQ15f6Q16Q1MQ1NQ1Of4f0O2S2=Q1YQ12Q1ZQ2=O1Q1[f2Q1\Q2=O1O2Q1SQ12Q1]Q2=O1f0O3O4O2S2>Q1YQ12Q1]Q2>O1f0Q1_f2O1O4O2f3O2S2?Q1aQ1JO4Q18Q11Q12Q2?Q1aO4n0100000020101Q1iO3pB0126Q1EQ1FQ1Gf0Q1HQ1IO1O2S2@Q1KO2O1S2AQ1DQ1DQ13Q14Q1DQ14f0Q15f7Q16Q1MQ1NQ1Of5Q1Qf5Q1Rf5O1Q1SQ12Q1Cf5O1Q1Tf3Q1UO2O3O3S2BO2S2CQ1YQ12Q1ZQ2CO1Q1[f3Q1\Q2CO1O2Q1SQ12Q1]Q2CO1Q2BO3O4O2S2DQ1YQ12Q1]Q2DO1Q2BQ1_f3O1O4O2S2Ef4O2S2FQ1Tf3Q1HQ1IO1O2S2GQ1Gf2Q1HQ1IO1O2S2HO4Q18Q11Q12Q2FQ2GO4n0100000020101Q18Q11Q12Q16Q19Q11Q12Q1DQ14f0Q15f7Q2EQ2GQ2HO4Q18Q11Q12Q2EQ2GO4n0100000020101S2IO3f4O2Q1;Q11Q12Q2IO3O4O3f0f5Q1ff3Q1aQ1JO4Q1=Q14Q18Q11Q12Q16Q19Q11Q12Q1gO3f3O2Q1;Q11Q12Q1gO3O4O2i281bn0112801020101pB2128Q1pg02?Wf3f2Q1Rf3O1Q1oO4O6Q1MQ27Q2;O2g02F[Q26f2Q2;O3O6Q1]Q27O1g02HKS2JQ26f2O2O6Q1NQ1rQ25O2g02J7Q1qf2Q25O3O6Q1]Q1rO1Q2JQ1qf2O2O6Q1ZQ1rO1g02KgQ1qf2O2O6Q1\Q1rO1g02MSQ1qf2O2O6Q1OQ17Q1pO2g02OAf3f2Q1pO3O6Q1RQ17O1S2Kg02Q2f3f2O2O6Q1CQ17O1S2Lg021Sf3f2O2O6Q13Q14Q1DQ14Q2AQ15f5Q1MQ1NQ1OQ17Q1QQ17Q2KQ1SQ12Q2LQ1nO3O3S2MO2S2NQ1YQ12Q1ZQ2NO1Q1[f1Q1\Q2NO1O2Q1SQ12Q1]Q2NO1Q2MO3O4O2S2OQ1YQ12Q1]Q2OO1Q2MQ1_f1O1O4O2S2PQ1Tf1Q1HQ1IO1O2S2QQ2@O4Q18Q11Q12Q2PQ2QO4n0100000020101Q18Q11Q12Q16Q19Q11Q12Q1DQ14Q2AQ15f5Q1MQ1NQ1Of3Q2<O2S2RQ1YQ12Q1ZQ2RO1Q1[f1Q1\Q2RO1O2Q1SQ12Q1]Q2RO1Q2<O3O4O2S2SQ1YQ12Q1]Q2SO1Q2<Q1_f1O1O4O2S2TQ2QQ2@O4Q18Q11Q12Q2TQ2QO4n0100000020101S2UO3f2O2Q1;Q11Q12Q2UO3O4O3eQ13Q14Q15g02R_S2Vf5O1Q17f1f0O4Q18Q11Q12Q16Q19Q11Q12Q15Q2Vf5O1f3f1f0O4S2WO3f2O2Q1;Q11Q12Q2WO3O4O3epB0120pB0121pB0122pB0123i292IHpB0129pB0124f0O4pB0124o").
Qed.

Lemma setdict_outer_cao : forall f s v, setdict_outer f (cset_ao s v) = cset_ao (setdict_outer f s) v.
Proof.
  induction f as [|f IH]; intros s v; cbn [setdict_outer]; [reflexivity|]. cbv zeta. cao.
  destruct (_ <=? _); [|reflexivity].
  rewrite setdict_inner_cao. destruct (setdict_inner _ s _ _) as [s1 str1]. cbn [fst snd].
  cao. rewrite fill_window_cao. apply IH.
Qed.


Definition zc_ao (zc : ZCall) (ao : Z) : ZCall := mkZCall (zc_input zc) ao (zc_strm zc).

Lemma cstrm_of_call_ao : forall zc ao s,
  set_strm s (cstrm_of_call (zc_ao zc ao)) = cset_ao (set_strm s (cstrm_of_call zc)) ao.
Proof. intros. reflexivity. Qed.
Lemma zret_of_cs_ao : forall st ao rc, zret_of_cs (cset_avail_out st ao) rc = zret_of_cs st rc.
Proof. intros. reflexivity. Qed.
Lemma zret_of_call_ao : forall zc ao rc, zret_of_cs (cstrm_of_call (zc_ao zc ao)) rc = zret_of_cs (cstrm_of_call zc) rc.
Proof. intros. reflexivity. Qed.






Definition sd_bad (s0 : deflate_state) : bool :=
  (ds_wrap s0 =? 2) || ((ds_wrap s0 =? 1) && negb (ds_status s0 =? INIT_STATE)) || negb (ds_lookahead s0 =? 0).

Definition sd_s2 (s0 : deflate_state) (dict : list Z) : deflate_state :=
  set_wrap (if ds_wrap s0 =? 1
            then set_strm s0 (cset_adler (ds_strm s0) (adler32_upd (cs_adler (ds_strm s0)) dict))
            else s0) 0.

Definition sd_clear (s2 : deflate_state) : deflate_state :=
  set_insert (set_block_start (set_strstart (clear_hash s2) 0) 0) 0.

Definition sd_split (wrap : Z) (s2 : deflate_state) (dict : list Z) : deflate_state * list Z :=
  if ds_w_size s2 <=? zlength dict
  then (let s := if wrap =? 0 then sd_clear s2 else s2 in (s, zskipn (zlength dict - ds_w_size s) dict))
  else (s2, dict).

Definition sd_s4 (s3 : deflate_state) (dict' : list Z) : deflate_state :=
  set_strm s3 (cset_avail_in (cset_next_in (cset_input (ds_strm s3) (arr_of_list dict')) 0) (zlength dict')).

Definition sd_fin (wrap : Z) (saved : cstrm) (s6 : deflate_state) : deflate_state * ZRet :=
  let s := set_strstart s6 (ds_strstart s6 + ds_lookahead s6) in
  let s := set_block_start s (ds_strstart s) in
  let s := set_insert s (ds_lookahead s) in
  let s := set_lookahead s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_match_available s 0 in
  let st := ds_strm s in
  let st := cset_input (cset_next_in (cset_avail_in st (cs_avail_in saved)) (cs_next_in saved)) (cs_input saved) in
  let s := set_strm s st in
  let s := set_wrap s wrap in
  (s, zret_of_cs (ds_strm s) Z_OK).

Definition sd_tail (wrap : Z) (s3 : deflate_state) (dict' : list Z) : deflate_state * ZRet :=
  sd_fin wrap (ds_strm s3) (setdict_outer (Z.to_nat (zlength dict' + 2)) (fill_window (sd_s4 s3 dict'))).

Lemma sdm_unfold : forall s zc dict,
  deflateSetDictionary_m s zc dict =
  let s0 := set_strm s (cstrm_of_call zc) in
  if deflateStateCheck s0 then (s0, zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR)
  else if sd_bad s0 then (s0, zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR)
  else let '(s3, dict') := sd_split (ds_wrap s0) (sd_s2 s0 dict) dict in sd_tail (ds_wrap s0) s3 dict'.
Proof.
  intros s zc dict. unfold deflateSetDictionary_m, sd_split, sd_tail, sd_s4, sd_fin, sd_s2, sd_bad, sd_clear. cbv zeta.
  destruct (deflateStateCheck _); [reflexivity|].
  destruct (_ || _); [reflexivity|].
  destruct (ds_w_size _ <=? zlength dict); reflexivity.
Qed.

Lemma sd_s2_cao : forall s0 ao dict, sd_s2 (cset_ao s0 ao) dict = cset_ao (sd_s2 s0 dict) ao.
Proof. intros. unfold sd_s2. cao. destruct (ds_wrap s0 =? 1); cao; reflexivity. Qed.
Lemma sd_clear_cao : forall s ao, sd_clear (cset_ao s ao) = cset_ao (sd_clear s) ao.
Proof. intros. reflexivity. Qed.
Lemma sd_split_cao : forall w s ao dict,
  sd_split w (cset_ao s ao) dict = (cset_ao (fst (sd_split w s dict)) ao, snd (sd_split w s dict)).
Proof.
  intros. unfold sd_split. cao. destruct (_ <=? _); [|reflexivity]. destruct (w =? 0); cbv zeta; [|cao; reflexivity].
  rewrite sd_clear_cao. cao. reflexivity.
Qed.
Lemma sd_s4_cao : forall s ao d, sd_s4 (cset_ao s ao) d = cset_ao (sd_s4 s d) ao.
Proof. intros. unfold sd_s4. cao. reflexivity. Qed.
Lemma sd_fin_cao : forall w st ao s,
  sd_fin w (cset_avail_out st ao) (cset_ao s ao) = (cset_ao (fst (sd_fin w st s)) ao, snd (sd_fin w st s)).
Proof. ltac2:(KReplay.run1 (kr_t_DeflateSafe ()) [] "p%1p%2p'2g001TS10g01L1S11Q10g0000S12g01<PS13Q10g006IS14f0O1Q10g01>@S15g00:MQ12g035HS16O2S17g00:mS18Q12Q16g036]S19g01@ES1:g038:S1;g039bS1<g03;GS1=g00YHS1>g00O^S1?g00=FS1@g00>jS1Ag01>ZS1Bf1f2O2S1Cg002OS1Df0g00IYS1EQ1CO1O2O2S1FQ14Q1FO1O2S1GQ1EQ1GO1O2g00FCS1HO2g002lg00Wjg00b\g00c:O1O2S1IO2Q1IO2Q1HO2S1Jg03<kS1Kg01JPS1Lg01EmS1Mg00S:S1NQ1JO1g00QZS1Og01XTS1Pf3f2O2S1QO1S1RO2g01GOS1SQ1QO1S1TO2g01DPS1UQ1QO1S1VO2O2f4O2S1Wg03>JS1XQ1NQ1WO1g03?iS1YO2O4Q18Q12Q16Q1Bg00:0S1ZQ12Q16Q18Q12Q16Q19Q1:Q1;Q1<Q1=Q1>Q1?Q1@Q1Af1Q1DQ14f1O1Q1Ef1O1O2S1[O2S1\Q14Q1\O1O2S1]Q1EQ1]O1O2Q1HO2Q1IO2Q1IO2Q1HO2S1^Q1KQ1LQ1MQ1NQ1^O1Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S1_Q1XQ1NQ1_O1Q1YO2S1`O4S1aO3f2O2g01X7S1bQ12Q16Q1aO3O4S1cO3i201zpB0120Q13Q10Q1Ef0O1Q10Q15Q17Q18Q12Q16Q19Q1:Q1;Q1<Q1=Q1>Q1?Q1@Q1AQ1CQ1DQ14f1O1f0O2O2S1dQ14Q1dO1O2S1eQ1EQ1eO1O2Q1HO2Q1IO2Q1IO2Q1HO2S1fQ1KQ1LQ1MQ1NQ1fO1Q1RO2Q1TO2Q1VO2O2f4O2S1gQ1XQ1NQ1gO1Q1YO2O4Q1cO3pB0120Q13g01<nS1hQ1Uf2O1Q1hQ15Q17Q18Q12Q16Q19Q1:Q1;Q1<Q1=Q1>Q1?Q1@Q1AQ1CQ1[O2S1iQ14Q1iO1O2S1jQ1EQ1jO1O2Q1HO2Q1IO2Q1IO2Q1HO2S1kQ1KQ1LQ1MQ1NQ1kO1S1lQ1RO2S1mQ1TO2f0O2O2f4O2S1nQ1XQ1NQ1nO1Q1YO2O4Q1cO3i211apB0121Q13Q10Q1Sf2O1Q10Q15Q17Q18Q12Q16Q19Q1:Q1kQ1KQ1LQ1mf0O2Q1Uf3O1O2O2f4O2S1oQ1XQ1NQ1oO1Q1YO2O4Q1cO3pB0120Q13Q10Q1Of2O1Q10Q15Q17Q18Q12Q16Q19Q1:Q1kQ1KQ1LQ1MQ1lf0O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S1pQ1XQ1NQ1pO1Q1YO2O4Q1cO3pB0120Q13Q12Q1BQ1Af0Q1DQ14f0O1Q1Ef0O1O2S1qO2S1rf1O2S1sQ12Q15Q17Q18Q12Q16Q19Q1:Q1;Q1<Q1=Q1>Q1?Q1@f0Q14f0O1O2S1tQ1EQ1tO1O2Q1HO2Q1IO2Q1IO2Q1HO2S1uQ1KQ1LQ1MQ1NQ1uO1Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S1vQ1XQ1NQ1vO1Q1YO2O4Q1cO3i221dpB0122Q13Q10Q14Q1rO1S1wQ10Q15Q17Q18Q12Q16Q19Q1:Q1;Q1<Q1=Q1>Q1?Q1@Q1BQ1\f2O2f0O2S1xQ1EQ1xO1O2Q1HO2Q1IO2Q1IO2Q1HO2S1yQ1KQ1LQ1MQ1NQ1yO1Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S1zQ1XQ1NQ1zO1Q1YO2O4Q1cO3pB0120Q13Q12Q1BQ1@Q1rQ1wO2S1{f1O2S1|Q12Q15Q17Q18Q12Q16Q19Q1:Q1;Q1<Q1=Q1>Q1?f0Q1Ef0O1O2Q1HO2Q1IO2Q1IO2Q1HO2S1}Q1KQ1LQ1MQ1NQ1}O1Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S1~Q1XQ1NQ1~O1Q1YO2O4Q1cO3pB0122Q13Q10Q1EQ1{O1S20Q10Q15Q17Q18Q12Q16Q19Q1:Q1;Q1<Q1=Q1>Q1?Q1BQ1]f2O2f0O2Q1HO2Q1IO2Q1IO2Q1HO2S21Q1KQ1LQ1MQ1NQ21O1Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S22Q1XQ1NQ22O1Q1YO2O4Q1cO3pB0120Q13Q12Q1BQ1?Q1{Q20O2S23f1O2S24Q12Q15Q17Q18Q12Q16Q19Q1:Q1;Q1<Q1=Q1>f0Q1HO2Q1IO2Q1IO2Q1HO2S25Q1KQ1LQ1MQ1NQ25O1Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S26Q1XQ1NQ26O1Q1YO2O4Q1cO3pB0122Q13Q12Q1BQ1>Q23Q1HO2S27f1O2S28Q12Q15Q17Q18Q12Q16Q19Q1:Q1;Q1<Q1=f0Q1IO2Q1IO2Q1HO2S29Q1KQ1LQ1MQ1NQ29O1Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S2:Q1XQ1NQ2:O1Q1YO2O4Q1cO3pB0122Q13Q12Q1BQ1=Q27Q1IO2S2;f1O2S2<Q12Q15Q17Q18Q12Q16Q19Q1:Q1;Q1<f0Q1IO2Q1HO2S2=Q1KQ1LQ1MQ1NQ2=O1Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S2>Q1XQ1NQ2>O1Q1YO2O4Q1cO3pB0122Q13Q12Q1BQ1<Q2;Q1IO2S2?f1O2S2@Q12Q15Q17Q18Q12Q16Q19Q1:Q1;f0Q1HO2S2AQ1KQ1LQ1MQ1NQ2AO1Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S2BQ1XQ1NQ2BO1Q1YO2O4Q1cO3pB0122Q13Q12Q1BQ1;Q2?Q1HO2S2Cf1O2S2DQ12Q15Q17Q18Q12Q16Q19Q1:f0Q1KQ1LQ1MQ1Nf0O1Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S2EQ1XQ1NQ2EO1Q1YO2O4Q1cO3pB0122Q13Q11Q1PQ1NQ2CO1S2Ff1O2S2GQ11Q15Q17Q18Q12Q16Q19Q1:Q1BQ1^f2O2S2HQ1KQ1LQ1Mf0Q1Of3O1O2Q1Sf3O1O2Q1Uf3O1O2O2f4O2S2IQ1XQ1NQ2IO1Q1YO2O4Q1cO3i231cpB0123Q13Q11Q1PQ1MQ2FQ1Of2O1O2S2Jf1O2S2KQ11Q15Q17Q18Q12Q16Q19Q1:Q2HQ1KQ1Lf0Q1Sf3O1O2Q1Uf3O1O2O2f4O2S2LQ1XQ1NQ2LO1Q1YO2O4Q1cO3pB0123Q13Q11Q1PQ1LQ2JQ1Sf2O1O2S2Mf1O2S2NQ11Q15Q17Q18Q12Q16Q19Q1:Q2HQ1Kf0Q1Uf3O1O2O2f4O2S2OQ1XQ1NQ2OO1Q1YO2O4Q1cO3pB0123Q13Q11Q1PQ1KQ2MQ1Uf2O1O2S2Pf1O2S2QQ11Q15Q17Q18Q12Q16Q19Q1:Q2Hf0O2f4O2S2RQ1XQ1NQ2RO1Q1YO2O4Q1cO3pB0123Q13Q12Q1BQ1:Q2CQ2PO2S2Sf1O2S2TQ12Q15Q17Q18Q12Q16Q19f0f4O2S2UQ1XQ1NQ2UO1Q1YO2O4Q1cO3pB0122Q13Q12Q1BQ19Q2Sf3O2S2Vf1O2S2WQ12Q15Q17Q18Q12Q16f0Q1XQ1Nf0O1Q1YO2O4Q1cO3pB0122Q13Q11Q1PQ1NQ2VO1S2Xf1O2S2YQ11Q15Q17Q18Q12Q16Q1BQ1_f2O2S2ZQ1Xf0Q1YO2O4Q1cO3pB0123Q13Q16Q1XQ2XQ1YO2S2[Q16Q15Q17Q18Q12Q16Q2Zf0O4Q18Q12Q16Q2ZQ1`O4O3pB0120g01Z7Q17Q18Q12Q16Q2WQ2[O4O2Q1XQ2YQ1YO2S2\g03A<Q2Xf1Q1YO3O6Q15Q17Q18Q12Q16Q2WQ2\O4Q18Q12Q16Q1BQ1ZQ12Q16Q18Q12Q16Q2VQ2[O4S2]O3f1O2Q1bQ12Q16Q2]O3O4S2^O3eQ1NQ2WO1g01ogS2_Q2Vf1O2O6Q19Q2Tf3O2g03BmQ2Sf1f3O3O6Q1:Q2DQ2QO2g01ZQQ2Cf1Q2PO3O6Q1KQ2NQ1Uf2O1O2g03D]Q2Mf1Q1Uf2O1O3O6Q1LQ2KQ1Sf2O1O2g01_iQ2Jf1Q1Sf2O1O3O6Q1MQ2GQ1Of2O1O2g01haQ2Ff1Q1Of2O1O3O6Q1NQ2DO1Q2_Q2Cf1O2O6Q1;Q2@Q1HO2g03FOQ2?f1Q1HO3O6Q1<Q2<Q1IO2g03HJQ2;f1Q1IO3O6Q1=Q28Q1IO2g03JBQ27f1Q1IO3O6Q1>Q24Q1HO2g02VhQ23f1Q1HO3O6Q1?Q1|Q20O2g02DiQ1{f1Q20O3O6Q1EQ1|O1g02C8S2`Q1{f1O2O6Q1@Q1sQ1wO2g02\?Q1rf1Q1wO3O6Q14Q1sO1g02U8S2aQ1rf1O2O6Q1AQ1Bf0f1O2S2bQ1qO2g02_if0f1Q1qO3O6Q1OQ1Pf2f1O2S2cO1S2dg01n4f2f1O2O6Q1SQ2cO1S2eg01a]f2f1O2O6Q1UQ2cO1S2fg01g1f2f1O2O6Q1EQ2bO1S2gQ2`f0f1O2O6Q14Q2bO1S2hQ2af0f1O2O6Q15Q17Q18Q12Q16Q19Q1:Q1;Q1<Q1=Q1>Q1?Q1@Q1AQ2bQ1DQ2hQ2gO2O2S2iQ14Q2iO1O2S2jQ1EQ2jO1O2Q1HO2Q1IO2Q1IO2Q1HO2S2kQ1KQ1LQ1MQ1NQ2kO1Q2dO2Q2eO2Q2fO2O2f3O2S2lQ1XQ1NQ2lO1Q1YO2O4Q2^O3eQ15Q17g03L9S2mf3Q2cQ2bO3Q18Q12Q16Q1BQ1ZQ12Q16Q2mf3f2f0O3S2nO3f1O2Q1bQ12Q16Q2nO3O4O3ei241spB0124i252aopB0125i262stpB0126i271wpB0127o").
Qed.
Lemma sd_tail_cao : forall w s ao d,
  sd_tail w (cset_ao s ao) d = (cset_ao (fst (sd_tail w s d)) ao, snd (sd_tail w s d)).
Proof.
  intros. unfold sd_tail. rewrite sd_s4_cao, fill_window_cao, setdict_outer_cao. cao. apply sd_fin_cao.
Qed.

Lemma sdm_ao : forall s zc dict ao,
  deflateSetDictionary_m s (zc_ao zc ao) dict
  = (cset_ao (fst (deflateSetDictionary_m s zc dict)) ao, snd (deflateSetDictionary_m s zc dict)).
Proof.
  intros s zc dict ao. rewrite !sdm_unfold. cbv zeta.
  rewrite cstrm_of_call_ao, zret_of_call_ao. cao.
  destruct (deflateStateCheck _); [reflexivity|].
  unfold sd_bad at 1. cao. fold (sd_bad (set_strm s (cstrm_of_call zc))).
  destruct (sd_bad _); [reflexivity|].
  rewrite sd_s2_cao, sd_split_cao. destruct (sd_split _ _ dict) as [s3 dict']. cbn [fst snd].
  apply sd_tail_cao.
Qed.





Definition LA (s : deflate_state) : Z := ds_lookahead s + cs_avail_in (ds_strm s).
Definition AI (s : deflate_state) : Z := cs_avail_in (ds_strm s).

Lemma fill_window_insert_LA : forall n s str,
  ds_lookahead (fill_window_insert n s str) = ds_lookahead s /\ ds_strm (fill_window_insert n s str) = ds_strm s.
Proof.
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [split; reflexivity|].
  destruct (negb _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [split; reflexivity|].
  match goal with |- _ (fill_window_insert _ ?t _) = _ /\ _ => destruct (IH t (str + 1)) as [A B]; rewrite A, B end.
  split; reflexivity.
Qed.

Lemma fw_slide_LA : forall s ws m,
  ds_lookahead (fw_slide s ws m) = ds_lookahead s /\ ds_strm (fw_slide s ws m) = ds_strm s.
Proof. intros. unfold fw_slide. cbv zeta. destruct (_ <? _); split; reflexivity. Qed.

Lemma fw_insert_LA : forall s, ds_lookahead (fw_insert s) = ds_lookahead s /\ ds_strm (fw_insert s) = ds_strm s.
Proof.
  intros s. unfold fw_insert. cbv zeta. destruct (_ <=? _); [|split; reflexivity].
  match goal with |- context [fill_window_insert ?n ?t ?str] => destruct (fill_window_insert_LA n t str) as [A B]; rewrite A, B end.
  split; reflexivity.
Qed.

Lemma read_buf_LA : forall s off m, 0 <= AI s -> 0 <= m ->
  ds_lookahead (fst (read_buf s (RB_window off) m)) = ds_lookahead s
  /\ AI (fst (read_buf s (RB_window off) m)) = AI s - snd (read_buf s (RB_window off) m)
  /\ 0 <= snd (read_buf s (RB_window off) m) <= AI s.
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSafe ()) [] "p%1p%2p%3p'2g0000S10g001TS11Q11g03McS12g00FCS13g03N?S14f2O1O2Q12Q13f1O2S15g007iS16Q11g00<iS17f2g00QZS18g00S:S19f4O1O1S1:O2f2Q1:n0100000020000S1;Q11g03Oef3Q18Q19f5O1O1S1<O2g03PGS1=g03PkS1>f3Q1<O2Q12Q1<f3O2Q17f3Q1<O2O3Q17f4Q18Q19f6O1O1O2Q16Q1=Q1>f5Q18Q19f7O1O1S1?O2Q12Q1?f5O2g03QGS1@Q12Q13Q16Q11f1f7Q18Q19f9O1O1S1An0100000020000S1BO2Q12Q1BQ1AO2O2f1Q1>f6Q18Q19f8O1O1S1CO2Q11Q11g03QbS1Dg03RBS1EO1g03RnS1FQ1EO1g03SNS1GQ11g03SlS1HQ11f2O2S1If1g03TJQ11O1O4S1Jg03ThS1KQ11O1g03UFS1Lg03UjS1MQ11O1g03VUS1Ng03W4S1OQ1Og03WTS1Pg03X4S1QQ1MQ11O1Q1NQ1OQ1OQ1Pg03XXS1RQ11g03YCS1SQ11g00c:S1TO2S1Ug03YfQ1SQ11g01SBS1VQ1TO1O2S1WO4g03ZMS1XO7g03ZmS1YQ1OO1Q1LQ1MQ11O1Q1NQ1OQ1OQ1PQ1QQ1MQ11O1Q1NQ1OQ1OQ1PQ1RQ11g03[OQ11Q13O2S1Zg03\2S1[Q1UO4Q1XO7S1\Q1YQ1OO1g03\YS1]Q1MQ11O1Q1NQ1OQ1OQ1PQ1\Q1QQ1MQ11O1Q1NQ1OQ1OQ1PQ1RQ11Q1UQ1[Q1WO4Q1XO7O7O8O8g03]=Q1MQ11O1Q1PO2S1^g03]_f0f2g01Z7S1_Q16g00TVS1`O2g01>@S1aQ16g03^Qf0f2O2Q1`O3dg03_=Q11Q13f1O3O4S1bi204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__x2pB0124Q11Q11Q1>f0f1O2Q15Q1@Q12Q13f2O2S1cQ12f2f3O2O2pB1000pB1000pB1123pB1124f0Q18Q19f:O1O1S1df8f1f6O4i257__arithpB2125i261HpB0126f0O1Q12Q1Cf6O2Q11Q1DQ1EO1Q1FQ1EO1Q1HQ11f1O2Q1KQ11O1Q1LQ1MQ11O1Q1NQ1OQ1OQ1PQ1\Q1YQ1OO1Q1]Q1MQ11O1Q1NQ1OQ1OQ1PQ1\Q1QQ1MQ11O1Q1NQ1OQ1OQ1PQ1RQ11Q1UQ1[Q1UO4Q1XO7O7O8Q1^Q1bpB2120pB2121pB2122pB0123Q11Q12Q13f0O2S1eQ1@Q15Q12f1f1O2O2pB1000pB1123f0Q1df7O2pB2125pB0126f0O1i271bn200212700000021100011000i282b0pB2128pB2127Q1@Q1eQ12f0Q1<O2O2g03_\f1Q13O2g03`>S1fQ1aQ11f1Q13O3g00Q=S1gf1Q13O2O2Q1gf2Q13O2Q16Q1fQ1aQ11f3Q13O3Q1@Q1aQ11g00IYS1hg00:0S1iQ10Q11Q16g00:MQ10Q11O2S1jf1g00:mS1kQ10Q11f:Q13O4S1lQ1kQ10Q11g01@ES1mg00AoS1nf:g01AbS1oQ11g00DeS1pf:O1f9g01C8S1qQ11g01DPS1rg01EmS1sQ19f:O1g002lS1tQ1df5O2O2S1uO1g01GOS1vQ1uO1f5O4S1wO4O2S1xg01HnS1yg01JPS1zQ16g01L1S1{Q1gg01MMS1|Q1xO1S1}g00b\S1~Q1TO1O2S20g01NiS21Q1ug01PHS22g01QeS23Q1uO1S24Q1wO2O2Q16Q1{Q1gQ1}Q1~Q1VQ1TO1O1S25O2Q21Q1ug01SgS26Q24Q1wO2O2Q1un0100000020100n0100000020101S27g002OS28Q1vQ27O1f5O2O2S29g01UBS2:Q28g01VWS2;Q29O1f5O2O1O2O2f5O4S2<n0100000020001S2=O3S2>O1Q1hf:O1O3Q1@Q1aQ11Q18Q19Q2>O1O1Q1tQ1dg01X7S2?Q10Q11Q2=O3S2@O2O3Q1@Q12Q13Q2@O2Q12Q2@Q1dO2O2O2O2f1Q1aQ11f4Q13O3S2AQ1_Q11Q16Q11Q17f8Q1dO2f8Q1dn0100000020000S2BO2Q1aQ11f5Q2BO3S2CeQ2CQ11Q11Q1DQ1EO1Q1FQ1EO1Q1JQ1KQ11O1Q1LQ1MQ11O1Q1NQ1OQ1OQ1PQ1QQ1MQ11O1Q1NQ1OQ1OQ1PQ1RQ11Q1ZQ1[Q1WO4Q1XO7S2DQ1YQ1OO1Q1]Q1MQ11O1Q1NQ1OQ1OQ1PQ1QQ1MQ11O1Q1NQ1OQ1OQ1PQ1RQ11Q1Ug03`aS2EQ1UO4Q1XO7S2FQ1]Q1MQ11O1Q1NQ1OQ1OQ1PQ1QQ1MQ11O1Q1NQ1OQ1OQ1PQ1RQ11Q1WQ2Eg03aHS2GQ11Q1WQ1ZO3O4Q1XO7Q1]Q1MQ11O1Q1NQ1OQ1OQ1PQ1QQ1MQ11O1Q1NQ1OQ1OQ1PQ1RQ11Q1ZQ1[Q1ZO4Q1XO7Q2DO7O7O7O8Q1^Q1bpB2120pB2121pB2122pB0123pB0124Q11Q11Q15Q1@Q1aQ11f1f1O3S2HQ1@Q1aQ11f2Q1tf2Q13O2O3Q1@Q12Q13Q13O2Q1cO2O2O2pB1000pB1123pB1124f0Q18Q19f<O1O1S2IQ1hf<O1f9O3pB2125i297heq_lenpB2129Q1@Q1aQ11Q1hQ1iQ10Q11Q1lO3S2JO1Q1hf:O1O3Q1@Q1aQ11Q18Q19Q2JO1O1Q1tQ1dQ2?Q10Q11Q1lO3S2KO2O3Q1@Q12Q13Q2KO2Q12Q2KQ1dO2O2O2O2ei2:2L0pB012:f0O1g03akQ2AO1Q20Q16Q16Q1@Q1aQ11Q1hQ1mQ1nf<Q1oQ11Q1pf<O1f;Q1qQ11Q1rQ1sQ19f<O1Q1tQ2If7O2S2LO2S2MO1Q1vQ2MO1S2Nf7O4S2OO4O2S2PQ1yQ1zQ16Q1{f0Q21Q2MQ22Q23Q2MO1S2QQ2OO2O2Q16Q1{Q1gQ1|Q2PO1Q25O2Q21Q2MQ26Q2QQ2OO2O2S2RQ2Mn0100000020100n0100000020101S2SQ28Q1vQ2SO1f7O2O2S2TQ2:Q28Q2;Q2TO1f7O2O1O2O2S2UO1Q1hf<O1O3Q1@Q1aQ11Q18Q19Q2UO1O1Q2LO3Q1@Q12Q13f7O2Q12f7Q2IO2O2S2VO2O2f0Q1_Q11Q16Q11Q17f9Q18Q19f;O1O1S2WO2f9Q2Wn0100000020000S2XO2Q1aQ11f6Q2XO3S2YeQ2YQ11Q11Q11Q1DQ1EO1Q1FQ1EO1Q1GQ11Q1If1Q1HQ11f3O2O4Q1KQ11O1Q1LQ1MQ11O1Q1NQ1OQ1OQ1PQ1]Q1MQ11O1Q1NQ1OQ1OQ1PQ1QQ1MQ11O1Q1NQ1OQ1OQ1PQ1RQ11Q1ZQ1[Q1SQ11g03bDQ1TO1O2S2ZO4Q1XO7Q1QQ1MQ11O1Q1NQ1OQ1OQ1PQ1RQ11Q2ZQ1[Q1WO4Q1XO7O7S2[Q1YQ1OO1Q1]Q1MQ11O1Q1NQ1OQ1OQ1PQ2FQ1]Q1MQ11O1Q1NQ1OQ1OQ1PQ1QQ1MQ11O1Q1NQ1OQ1OQ1PQ1RQ11Q2GQ11Q1WQ2ZO3S2\Q2EQ2\O4Q1XO7Q2[O7O7O8Q1^Q1bpB2120pB2121pB2122pB0123pB0124i2;4__x3pB012;S2]Q11Q11Q11Q1@Q1cQ12f2f1O2O2Q1@Q2HQ1@Q1aQ11Q1tf2f3O2S2^Q2^O3Q1@Q12Q13f3O2Q12f3f2O2O2O2O2pB1000pB1123pB1124pB112;S2_f0f8Q18Q19f=O1O1S2`Q1hf=O1f7O4pB2125pB2129Q1@Q1aQ11Q1hQ1mQ1nf;Q1oQ11Q1pf;O1f:Q1qQ11Q1rQ1sQ19f;O1Q1tQ2Wf6O2S2aO2S2bO1Q1vQ2bO1f6O4S2cO4O2S2dQ1yQ1zQ21Q2bQ22Q23Q2bO1Q2cO2O2S2eQ28Q1vQ2eO1f6O2O2S2fQ2:Q28Q2;Q2fO1f6O2O1O2O2S2gO1Q1hf;O1O3Q1@Q1aQ11Q18Q19Q2gO1O1Q2aO3Q1@Q12Q13f6O2Q12f6Q2WO2O2O2O2eQ1gQ1|Q2dO1Q25O2Q16Q16Q1@Q1aQ11Q1hQ1mQ1nf=Q1oQ11Q1pf=O1f<Q1qQ11Q1rQ1sQ19f=O1Q1tQ2`f8O2S2hO2S2iO1Q1vQ2iO1f8O4S2jO4O2Q1yQ1zQ16Q1{f0Q21Q2iQ26Q23Q2iO1Q2jO2O2Q2in0100000020100S2kQ28Q1vQ2kO1f8O2O2S2lQ2:Q28Q2;Q2lO1f8O2O1O2O2S2mO1Q1hf=O1O3Q1@Q1aQ11Q18Q19Q2mO1O1Q2hO3Q1@Q12Q13f8O2Q12f8Q2`O2O2O2O2f0Q1_Q11Q16Q11Q17f:Q2IO2f:Q2In0100000020000S2nO2Q1aQ11f7Q2nO3S2oeQ2oQ2]Q2_f0f9Q18Q19f>O1O1Q1hf>O1f8O4pB2125pB2129S2pQ1@Q1aQ11Q1hQ1mQ2PQ1yQ1zQ2RQ28Q1vQ2RO1f7O2O2S2qQ2:Q28Q2;Q2qO1f7O2O1O2O2S2rO1Q1hf<O1O3Q1@Q1aQ11Q18Q19Q2rO1O1Q2LO3Q2VO2O2eQ2pQ1@Q1aQ11Q1hQ1mQ2PQ1yQ1zQ2MQ28Q2Nf7O2O2S2sQ2:Q28Q2;Q2sO1f7O2O1O2O2S2tO1Q1hf<O1O3Q1@Q1aQ11Q18Q19Q2tO1O1Q2LO3Q2VO2O2en0112701020101pB2127n0112701020101pB2127Q1@Q1aQ11Q1hQ1iQ10Q11Q2<O3S2uO1Q1hf:O1O3Q1@Q1aQ11Q18Q19Q2uO1O1Q1tQ1dQ2?Q10Q11Q2<O3S2vO2O3Q1@Q12Q13Q2vO2Q12Q2vQ1dO2O2O2O2epB012:f0O1i2<1ri2=1ei2>1nn10212712<01021112=1112>pB2127pB212<i2?4HlenpB212?i2@3lenpB212@Q1@Q1aQ11Q1hQ1iQ10Q11Q16Q1jQ1gQ1;Q13O2Q1kQ10Q11f4Q13O4Q1kQ10Q11Q1mQ1nf4Q1oQ11Q1pf4O1f3Q1qQ11Q1rQ1sQ19f4O1Q1tQ1:Q1;O2O2S2wO1Q1vQ2wO1Q1;O4S2xO4O2S2yQ1yQ1zQ16Q1{Q1gQ1|Q2yO1S2zQ1~Q1TO1O2Q21Q2wQ22Q23Q2wO1S2{Q2xO2O2Q16Q1{Q1gQ2zQ25O2Q21Q2wQ26Q2{Q2xO2O2Q2wn0100000020100n0100000020101S2|Q28Q1vQ2|O1Q1;O2O2S2}Q2:Q28Q2;Q2}O1Q1;O2O1O2O2Q1;O4n0100000020001S2~O3S30O1Q1hf4O1O3Q1@Q1aQ11Q18Q19Q30O1O1Q1tQ1:Q2?Q10Q11Q2~O3S31O2O3Q1@Q12Q13Q31O2Q12Q31Q1:O2O2O2O2eQ1@Q1aQ11Q1hQ1iQ10Q11g00U6f4g00VPf3O1f2O3S32O3S33O1Q1hf4O1O3S34Q1@Q1aQ11Q18Q19Q33O1O1Q1tQ1:Q2?Q10Q11Q32O3S35O2O3Q1@Q12Q13Q35O2S36Q12Q35Q1:O2O2O2O2eQ1@Q34Q1@Q1aQ11Q14Q33O1Q1tQ14f4O1Q35O2O3Q1@Q36Q12Q35Q14f4O1O2O2O2O2ei2A2HmpB012Ai2B3HaipB012Bi2C1mpB012Ci2D3offpB012Di2E1spB012Eo").
Qed.

Lemma fill_window_body_LA : forall s ws, 0 <= AI s ->
  LA (fst (fill_window_body s ws)) = LA s /\ 0 <= AI (fst (fill_window_body s ws)) <= AI s.
Proof.
  intros s ws Hai. rewrite fill_window_body_eq.
  match goal with |- context [fw_slide s ws ?m] =>
    destruct (fw_slide_LA s ws m) as [E1l E1s]; revert E1l E1s; generalize (fw_slide s ws m) as s1; intros s1 E1l E1s end.
  unfold LA, AI in *.
  destruct (_ <=? ds_strstart s).
  - rewrite E1s. destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0]; [cbn [fst]; rewrite E1l, E1s; lia|].
    match goal with |- context [read_buf s1 (RB_window ?off) ?m] =>
      destruct (read_buf_LA s1 off m ltac:(unfold AI; rewrite E1s; lia) ltac:(apply wrap32_range)) as (R1 & R2 & R3);
      destruct (read_buf s1 (RB_window off) m) as [s2 n] end.
    unfold AI in *. cbn [fst snd] in *.
    destruct (fw_insert_LA (set_lookahead s2 (ds_lookahead s2 + n))) as [F1 F2]. rewrite F1, F2. dsred. rewrite E1s in R2, R3. lia.
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0]; [cbn [fst]; lia|].
    match goal with |- context [read_buf s (RB_window ?off) ?m] =>
      destruct (read_buf_LA s off m ltac:(unfold AI; lia) ltac:(apply wrap32_range)) as (R1 & R2 & R3);
      destruct (read_buf s (RB_window off) m) as [s2 n] end.
    unfold AI in *. cbn [fst snd] in *.
    destruct (fw_insert_LA (set_lookahead s2 (ds_lookahead s2 + n))) as [F1 F2]. rewrite F1, F2. dsred. lia.
Qed.

Lemma fill_window_loop_LA : forall f s ws, 0 <= AI s ->
  LA (fill_window_loop f s ws) = LA s /\ 0 <= AI (fill_window_loop f s ws) <= AI s.
Proof.
  induction f as [|f IH]; intros s ws Hai; cbn [fill_window_loop]; [lia|].
  destruct (fill_window_body_LA s ws Hai) as [B1 B2].
  destruct (fill_window_body s ws) as [s1 brk]. cbn [fst] in B1, B2.
  destruct brk; [lia|]. destruct (_ && _); [|lia].
  destruct (IH s1 ws ltac:(lia)) as [C1 C2]. lia.
Qed.

Lemma fill_window_high_LA : forall s, LA (fill_window_high s) = LA s /\ AI (fill_window_high s) = AI s.
Proof.
  intros s. unfold fill_window_high. cbv zeta.
  destruct (_ <? ds_window_size s); [|split; reflexivity].
  destruct (_ <? ds_strstart s + ds_lookahead s); [split; reflexivity|].
  destruct (_ <? _); split; reflexivity.
Qed.

Lemma fill_window_LA : forall s, 0 <= AI s ->
  LA (fill_window s) = LA s /\ 0 <= AI (fill_window s) <= AI s.
Proof.
  intros s Hai. unfold fill_window. cbv zeta.
  destruct (fill_window_high_LA (fill_window_loop 263 s (ds_w_size s))) as [A B]. rewrite A, B.
  apply fill_window_loop_LA. exact Hai.
Qed.






Definition sdput3 (s t : deflate_state) : deflate_state :=
  set_head (set_prev (set_ins_h s (ds_ins_h t)) (ds_prev t)) (ds_head t).

Lemma setdict_inner_eq : forall k s str n,
  fst (setdict_inner k s str n) = sdput3 s (fst (setdict_inner k s str n))
  /\ (k = Z.to_nat n -> 1 <= n -> snd (setdict_inner k s str n) = str + n).
Proof.
  induction k as [|k IH]; intros s str n; cbn [setdict_inner].
  - split; [destruct s; reflexivity | intros; lia].
  - cbv zeta. destruct (Z.eqb_spec (n - 1) 0) as [E|E]; cbn [negb fst snd].
    + split; [reflexivity | intros; lia].
    + match goal with |- fst (setdict_inner k ?t ?a ?b) = _ /\ _ => destruct (IH t a b) as [A B] end.
      split; [| intros; rewrite B; lia].
      rewrite A at 1. reflexivity.
Qed.

Lemma setdict_outer_S : forall f s,
  setdict_outer (S f) s =
  if MIN_MATCH <=? ds_lookahead s
  then let n := ds_lookahead s - (MIN_MATCH - 1) in
       let r := setdict_inner (Z.to_nat n) s (ds_strstart s) n in
       setdict_outer f (fill_window (set_lookahead (set_strstart (fst r) (snd r)) (MIN_MATCH - 1)))
  else s.
Proof.
  intros f s. cbn [setdict_outer]. destruct (_ <=? _); [|reflexivity].
  cbv zeta. destruct (setdict_inner _ _ _ _); reflexivity.
Qed.

Lemma setdict_outer_exit : forall f s, ds_lookahead s < MIN_MATCH -> setdict_outer f s = s.
Proof.
  intros f s H. destruct f; [reflexivity|]. rewrite setdict_outer_S.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s)); [lia | reflexivity].
Qed.






Definition csput0 (c d : cstrm) : cstrm :=
  mkCS (cs_input c) (cs_next_in d) (cs_avail_in d) (cs_out_rev c) (cs_avail_out c) (cs_total_in d)
       (cs_total_out c) (cs_msg c) (cs_data_type c) (cs_adler c).


Definition CSK0 (s t : deflate_state) : Prop := ds_strm t = csput0 (ds_strm s) (ds_strm t) /\ ds_wrap t = 0.

Lemma CSK0_refl : forall s, ds_wrap s = 0 -> CSK0 s s.
Proof. intros s H. split; [destruct s as [? ? ? ? ?]; cbn; destruct ds_strm; reflexivity | exact H]. Qed.
Lemma CSK0_trans : forall s t u, CSK0 s t -> CSK0 t u -> CSK0 s u.
Proof.
  intros s t u [A B] [C D]. split; [|exact D]. rewrite C, A. reflexivity.
Qed.

Lemma CSK0_same : forall s t u, CSK0 s t -> ds_strm u = ds_strm t -> ds_wrap u = ds_wrap t -> CSK0 s u.
Proof. intros s t u [A B] C D. split; [rewrite C; exact A | rewrite D; exact B]. Qed.

Lemma read_buf_CSK0 : forall s off more, ds_wrap s = 0 -> CSK0 s (fst (read_buf s (RB_window off) more)).
Proof.
  intros s off more W. unfold read_buf. cbv zeta.
  destruct (_ =? 0); [apply CSK0_refl; exact W|]. cbn [fst].
  unfold CSK0. dsred. rewrite W. cbn [Z.eqb]. split; reflexivity.
Qed.

Lemma fill_window_insert_CSK0 : forall n s str t, CSK0 t s -> CSK0 t (fill_window_insert n s str).
Proof.
  induction n as [|n IH]; intros s str t H; cbn [fill_window_insert]; [exact H|].
  destruct (negb _); [|exact H]. cbv zeta.
  destruct (_ <? _).
  - apply (CSK0_same t s); [exact H | reflexivity | reflexivity].
  - apply IH. apply (CSK0_same t s); [exact H | reflexivity | reflexivity].
Qed.

Lemma fw_slide_CSK0 : forall s ws m t, CSK0 t s -> CSK0 t (fw_slide s ws m).
Proof.
  intros s ws m t H. unfold fw_slide. cbv zeta.
  destruct (_ <? _); (apply (CSK0_same t s); [exact H | reflexivity | reflexivity]).
Qed.

Lemma fw_insert_CSK0 : forall s t, CSK0 t s -> CSK0 t (fw_insert s).
Proof.
  intros s t H. unfold fw_insert. cbv zeta. destruct (_ <=? _); [|exact H].
  apply fill_window_insert_CSK0. apply (CSK0_same t s); [exact H | reflexivity | reflexivity].
Qed.

Lemma fill_window_body_CSK0 : forall s ws t, CSK0 t s -> CSK0 t (fst (fill_window_body s ws)).
Proof.
  intros s ws t H. rewrite fill_window_body_eq.
  match goal with |- context [fw_slide s ws ?m] =>
    pose proof (fw_slide_CSK0 s ws m t H) as H1; revert H1; generalize (fw_slide s ws m) as s1; intros s1 H1 end.
  destruct (_ <=? ds_strstart s).
  - destruct (cs_avail_in _ =? 0); [cbn [fst]; exact H1|].
    match goal with |- context [read_buf s1 (RB_window ?off) ?m] =>
      pose proof (read_buf_CSK0 s1 off m (proj2 H1)) as H2; destruct (read_buf s1 (RB_window off) m) as [s2 k] end.
    cbn [fst snd] in *. apply fw_insert_CSK0. apply (CSK0_same t s2); [exact (CSK0_trans _ _ _ H1 H2) | reflexivity | reflexivity].
  - destruct (cs_avail_in _ =? 0); [cbn [fst]; exact H|].
    match goal with |- context [read_buf s (RB_window ?off) ?m] =>
      pose proof (read_buf_CSK0 s off m (proj2 H)) as H2; destruct (read_buf s (RB_window off) m) as [s2 k] end.
    cbn [fst snd] in *. apply fw_insert_CSK0. apply (CSK0_same t s2); [exact (CSK0_trans _ _ _ H H2) | reflexivity | reflexivity].
Qed.

Lemma fill_window_loop_CSK0 : forall f s ws t, CSK0 t s -> CSK0 t (fill_window_loop f s ws).
Proof.
  induction f as [|f IH]; intros s ws t H; cbn [fill_window_loop]; [exact H|].
  pose proof (fill_window_body_CSK0 s ws t H) as HB. destruct (fill_window_body s ws) as [s1 brk]. cbn [fst] in HB.
  destruct brk; [exact HB|]. destruct (_ && _); [apply IH; exact HB | exact HB].
Qed.

Lemma fill_window_high_CSK0 : forall s t, CSK0 t s -> CSK0 t (fill_window_high s).
Proof.
  intros s t H. unfold fill_window_high. cbv zeta.
  destruct (_ <? ds_window_size s); [|exact H].
  destruct (_ <? ds_strstart s + ds_lookahead s); [apply (CSK0_same t s); [exact H | reflexivity | reflexivity]|].
  destruct (_ <? _); [apply (CSK0_same t s); [exact H | reflexivity | reflexivity] | exact H].
Qed.

Lemma fill_window_CSK0 : forall s t, CSK0 t s -> CSK0 t (fill_window s).
Proof.
  intros s t H. unfold fill_window. cbv zeta. apply fill_window_high_CSK0. apply fill_window_loop_CSK0. exact H.
Qed.

Lemma setdict_outer_CSK0 : forall f s t, CSK0 t s -> CSK0 t (setdict_outer f s).
Proof.
  induction f as [|f IH]; intros s t H; [exact H|]. rewrite setdict_outer_S.
  destruct (_ <=? _); [|exact H]. cbv zeta. apply IH. apply fill_window_CSK0.
  pose proof (proj1 (setdict_inner_eq (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s) (ds_lookahead s - (MIN_MATCH - 1)))) as E.
  apply (CSK0_same t s); [exact H | |]; dsred; rewrite E; reflexivity.
Qed.
End RefDeflateDictM.

Module RefDeflateM.



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma put_byte_pending : forall s c, ds_pending (put_byte s c) = ds_pending s + 1.
Proof. intros s c. reflexivity. Qed.







Ltac is_ds_getter f := lazymatch f with ds_status => idtac | ds_pending_buf => idtac | ds_pending_buf_size => idtac | ds_pending_out => idtac | ds_pending => idtac | ds_wrap => idtac | ds_gzhead => idtac | ds_gzindex => idtac | ds_method => idtac | ds_last_flush => idtac | ds_w_size => idtac | ds_w_bits => idtac | ds_w_mask => idtac | ds_window => idtac | ds_window_size => idtac | ds_prev => idtac | ds_head => idtac | ds_ins_h => idtac | ds_hash_size => idtac | ds_hash_bits => idtac | ds_hash_mask => idtac | ds_hash_shift => idtac | ds_block_start => idtac | ds_match_length => idtac | ds_prev_match => idtac | ds_match_available => idtac | ds_strstart => idtac | ds_match_start => idtac | ds_lookahead => idtac | ds_prev_length => idtac | ds_max_chain_length => idtac | ds_max_lazy_match => idtac | ds_level => idtac | ds_strategy => idtac | ds_good_match => idtac | ds_nice_match => idtac | ds_dyn_ltree_fc => idtac | ds_dyn_ltree_dl => idtac | ds_dyn_dtree_fc => idtac | ds_dyn_dtree_dl => idtac | ds_bl_tree_fc => idtac | ds_bl_tree_dl => idtac | ds_l_max_code => idtac | ds_d_max_code => idtac | ds_bl_max_code => idtac | ds_bl_count => idtac | ds_heap => idtac | ds_heap_len => idtac | ds_heap_max => idtac | ds_depth => idtac | ds_lit_bufsize => idtac | ds_sym_next => idtac | ds_sym_end => idtac | ds_opt_len => idtac | ds_static_len => idtac | ds_matches => idtac | ds_insert => idtac | ds_bi_buf => idtac | ds_bi_valid => idtac | ds_high_water => idtac | ds_self_blk => idtac | ds_window_blk => idtac | ds_prev_blk => idtac | ds_head_blk => idtac | ds_pending_buf_blk => idtac | ds_strm => idtac end.
Ltac is_ds_setter f := lazymatch f with set_status => idtac | set_pending_buf => idtac | set_pending_buf_size => idtac | set_pending_out => idtac | set_pending => idtac | set_wrap => idtac | set_gzhead => idtac | set_gzindex => idtac | set_method => idtac | set_last_flush => idtac | set_w_size => idtac | set_w_bits => idtac | set_w_mask => idtac | set_window => idtac | set_window_size => idtac | set_prev => idtac | set_head => idtac | set_ins_h => idtac | set_hash_size => idtac | set_hash_bits => idtac | set_hash_mask => idtac | set_hash_shift => idtac | set_block_start => idtac | set_match_length => idtac | set_prev_match => idtac | set_match_available => idtac | set_strstart => idtac | set_match_start => idtac | set_lookahead => idtac | set_prev_length => idtac | set_max_chain_length => idtac | set_max_lazy_match => idtac | set_level => idtac | set_strategy => idtac | set_good_match => idtac | set_nice_match => idtac | set_dyn_ltree_fc => idtac | set_dyn_ltree_dl => idtac | set_dyn_dtree_fc => idtac | set_dyn_dtree_dl => idtac | set_bl_tree_fc => idtac | set_bl_tree_dl => idtac | set_l_max_code => idtac | set_d_max_code => idtac | set_bl_max_code => idtac | set_bl_count => idtac | set_heap => idtac | set_heap_len => idtac | set_heap_max => idtac | set_depth => idtac | set_lit_bufsize => idtac | set_sym_next => idtac | set_sym_end => idtac | set_opt_len => idtac | set_static_len => idtac | set_matches => idtac | set_insert => idtac | set_bi_buf => idtac | set_bi_valid => idtac | set_high_water => idtac | set_self_blk => idtac | set_window_blk => idtac | set_prev_blk => idtac | set_head_blk => idtac | set_pending_buf_blk => idtac | set_strm => idtac end.

Ltac gs_rw f st tac :=
  let E := fresh "GSE" in
  first [ assert (E : forall s' v', f (st s' v') = v') by (intros; reflexivity)
        | assert (E : forall s' v', f (st s' v') = f s') by (intros; reflexivity) ];
  tac E; clear E.
Ltac gs_pb f tac :=
  let E := fresh "GSE" in
  first [ assert (E : forall s' c', f (put_byte s' c') = f s') by (intros; reflexivity)
        | constr_eq f ds_pending; pose proof put_byte_pending as E ];
  tac E; clear E.
Ltac gs1 :=
  match goal with
  | |- context [?f (?st ?s ?v)] =>
      is_ds_getter f;
      first [ is_ds_setter st; gs_rw f st ltac:(fun E => rewrite !E)
            | constr_eq st put_byte; gs_pb f ltac:(fun E => rewrite !E) ]
  end.
Ltac gs := repeat gs1.
Ltac gs1_in H :=
  match type of H with
  | context [?f (?st ?s ?v)] =>
      is_ds_getter f;
      first [ is_ds_setter st; gs_rw f st ltac:(fun E => rewrite !E in H)
            | constr_eq st put_byte; gs_pb f ltac:(fun E => rewrite !E in H) ]
  end.
Ltac gs_in H := repeat (gs1_in H).






Definition mput (s : deflate_state) (i c pn : Z) : deflate_state :=
  set_pending_buf (set_pending s pn) (arr_set (ds_pending_buf s) i (wrap8 c)).

Lemma mput_put : forall s i c pn c',
  i = ds_pending s -> pn = ds_pending s + 1 -> wrap8 c = wrap8 c' -> mput s i c pn = put_byte s c'.
Proof. intros s i c pn c' -> -> E. unfold mput, put_byte. rewrite E. destruct s; reflexivity. Qed.


Lemma mput_strm : forall s i c pn, ds_strm (mput s i c pn) = ds_strm s.
Proof. intros. reflexivity. Qed.
Lemma mput_pending : forall s i c pn, ds_pending (mput s i c pn) = pn.
Proof. intros. reflexivity. Qed.


Definition mput2 (s : deflate_state) (i c pn : Z) : deflate_state :=
  set_pending_buf (set_pending s pn) (arr_set (ds_pending_buf (set_pending s pn)) i (wrap8 c)).

Lemma mput2_put : forall s i c pn c',
  i = ds_pending s -> pn = ds_pending s + 1 -> wrap8 c = wrap8 c' -> mput2 s i c pn = put_byte s c'.
Proof. intros s i c pn c' -> -> E. unfold mput2, put_byte. rewrite E. destruct s; reflexivity. Qed.

Fixpoint mputl2 (s : deflate_state) (l : list (Z * Z * Z)) : deflate_state :=
  match l with [] => s | (i, c, pn) :: l' => mputl2 (mput2 s i c pn) l' end.

Ltac mput_step c' :=
  match goal with
  | |- context [mput ?s ?i ?c ?pn] =>
      lazymatch s with
      | context [mput _ _ _ _] => fail
      | _ => rewrite (mput_put s i c pn c'); [| dsred; rewrite ?put_byte_pending; dsred; lia | dsred; rewrite ?put_byte_pending; dsred; lia | ]
      end
  end.
Ltac mput_steps cs :=
  lazymatch cs with
  | nil => idtac
  | ?c' :: ?rest => mput_step c'; [mput_steps rest | ]
  end.







Definition hfix (h : Z) : Z :=
  ((h - h * 138547333 / 2 ^ 32) mod 2 ^ 32 / 2 ^ 1 + h * 138547333 / 2 ^ 32) / 2 ^ 4 * 2 ^ 5
  - ((h - h * 138547333 / 2 ^ 32) mod 2 ^ 32 / 2 ^ 1 + h * 138547333 / 2 ^ 32) / 2 ^ 4 + 31.

Definition hdiv31 (h : Z) : Z := ((h - h * 138547333 / 2 ^ 32) mod 2 ^ 32 / 2 ^ 1 + h * 138547333 / 2 ^ 32) / 2 ^ 4.

Fixpoint hdiv31_chk (fuel : nat) (h : Z) : bool :=
  match fuel with O => true | S f => Z.eqb (hdiv31 h) (h / 31) && hdiv31_chk f (h + 1) end.


Lemma hdiv31_all : hdiv31_chk (Z.to_nat 65536) 0 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.

Lemma hdiv31_chk_ok : forall n h, hdiv31_chk n h = true -> forall k, h <= k < h + Z.of_nat n -> hdiv31 k = k / 31.
Proof.
  induction n as [|n IH]; intros h Hc k Hk; [lia|].
  cbn [hdiv31_chk] in Hc. apply andb_prop in Hc as [H1 H2].
  destruct (Z.eq_dec k h) as [->|Hne]; [apply Z.eqb_eq; exact H1|].
  apply (IH (h + 1) H2). lia.
Qed.

Lemma hdiv31_ok : forall h, 0 <= h < 65536 -> hdiv31 h = h / 31.
Proof. intros h Hh. apply (hdiv31_chk_ok (Z.to_nat 65536) 0 hdiv31_all). lia. Qed.

Lemma hfix_ok : forall h, 0 <= h < 65536 ->
  ((h - h * 138547333 / 2 ^ 32) mod 2 ^ 32 / 2 ^ 1 + h * 138547333 / 2 ^ 32) / 2 ^ 4 * 2 ^ 5
  - ((h - h * 138547333 / 2 ^ 32) mod 2 ^ 32 / 2 ^ 1 + h * 138547333 / 2 ^ 32) / 2 ^ 4 + 31
  = h + (31 - h mod 31).
Proof.
  intros h Hh. change (hdiv31 h * 2 ^ 5 - hdiv31 h + 31 = h + (31 - h mod 31)).
  rewrite hdiv31_ok by lia. pose proof (Z.div_mod h 31 ltac:(lia)). lia.
Qed.





Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma b8_hi32 : forall a, 0 <= a -> (a mod 2 ^ 32 / 2 ^ 8) mod 2 ^ 8 = (Z.land a 65535 / 2 ^ 8) mod 2 ^ 8.
Proof.
  intros a Ha. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  change (2 ^ 32) with 4294967296. change (2 ^ 16) with 65536. change (2 ^ 8) with 256. lia.
Qed.

Lemma b8_lo : forall a, 0 <= a -> a mod 2 ^ 8 = (Z.land (Z.land a 65535) 255) mod 2 ^ 8.
Proof.
  intros a Ha. change 65535 with (Z.ones 16). change 255 with (Z.ones 8). rewrite !Z.land_ones by lia.
  change (2 ^ 16) with 65536. change (2 ^ 8) with 256. lia.
Qed.

Lemma b8_land255 : forall a, (Z.land a 255) mod 2 ^ 8 = a mod 2 ^ 8.
Proof. intros a. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

Lemma b8_mod32 : forall a, (a mod 2 ^ 32) mod 2 ^ 8 = a mod 2 ^ 8.
Proof. intros a. change (2 ^ 32) with 4294967296. change (2 ^ 8) with 256. lia. Qed.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).






Definition zh_lf (X : deflate_state) : Z :=
  if Z.leb Z_HUFFMAN_ONLY (ds_strategy X) || Z.ltb (ds_level X) 2 then 0
  else if Z.ltb (ds_level X) 6 then 1 else if Z.eqb (ds_level X) 6 then 2 else 3.
Definition zh_h0 (X : deflate_state) : Z := Z.shiftl (Z_DEFLATED + Z.shiftl (ds_w_bits X - 8) 4) 8.
Definition zh_h1 (X : deflate_state) : Z := Z.lor (zh_h0 X) (Z.shiftl (zh_lf X) 6).

Definition zh_h2 (X : deflate_state) : Z := if ds_strstart X =? 0 then zh_h1 X else Z.lor (zh_h1 X) PRESET_DICT.

Definition zh_hdr (X : deflate_state) : Z := zh_h2 X + (31 - zh_h2 X mod 31).


Lemma zh_h1_val : forall wb lf fl, 9 <= wb <= 15 -> 0 <= lf <= 3 -> fl = lf * 64 ->
  Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (wb - 8) 4) 8) (Z.shiftl lf 6) = wb * 4096 - 30720 + lf * 64
  /\ Z.lor (wb * 4096 + -30720) fl = wb * 4096 - 30720 + lf * 64
  /\ Z.lor (wb * 4096 - 30720 + lf * 64) PRESET_DICT = wb * 4096 - 30720 + lf * 64 + 32.
Proof.
  intros wb lf fl Hwb Hlf ->.
  assert (Hw : wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15) by lia.
  assert (Hl : lf = 0 \/ lf = 1 \/ lf = 2 \/ lf = 3) by lia.
  destruct Hw as [-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]; destruct Hl as [-> |[-> |[-> | ->]]]; repeat split; reflexivity.
Qed.

Lemma zh_lf_range : forall X, 0 <= zh_lf X <= 3.
Proof. intros X. unfold zh_lf. repeat destruct (_ : bool); lia. Qed.

Lemma zh_h1_eq : forall X, 9 <= ds_w_bits X <= 15 -> zh_h1 X = ds_w_bits X * 4096 - 30720 + zh_lf X * 64.
Proof.
  intros X Hwb. unfold zh_h1, zh_h0.
  destruct (zh_h1_val (ds_w_bits X) (zh_lf X) (zh_lf X * 64) Hwb (zh_lf_range X) eq_refl) as (E1 & _ & _). exact E1.
Qed.

Lemma zh_h2_eq : forall X, 9 <= ds_w_bits X <= 15 ->
  zh_h2 X = zh_h1 X + (if ds_strstart X =? 0 then 0 else 32) /\ 0 <= zh_h2 X < 2 ^ 15.
Proof.
  intros X Hwb. pose proof (zh_h1_eq X Hwb) as E1. pose proof (zh_lf_range X) as Hl.
  destruct (zh_h1_val (ds_w_bits X) (zh_lf X) (zh_lf X * 64) Hwb Hl eq_refl) as (_ & _ & E3).
  unfold zh_h2. rewrite E1. destruct (ds_strstart X =? 0); [lia|]. rewrite E3. lia.
Qed.

Lemma zh_hdr_range : forall X, 9 <= ds_w_bits X <= 15 -> 0 <= zh_hdr X < 2 ^ 16.
Proof.
  intros X Hwb. destruct (zh_h2_eq X Hwb) as [_ H2]. unfold zh_hdr.
  pose proof (Z.mod_pos_bound (zh_h2 X) 31 ltac:(lia)). lia.
Qed.


Definition zh_st (X : deflate_state) : deflate_state :=
  let s := putShortMSB X (zh_hdr X) in
  if negb (ds_strstart X =? 0) then
    let adler := cs_adler (ds_strm s) in
    putShortMSB (putShortMSB s (wrap32 (Z.shiftr adler 16))) (Z.land adler 65535)
  else s.


Definition zh_stM (X : deflate_state) : deflate_state :=
  let p := ds_pending X in
  let h := hfix (zh_h2 X) in
  let ad := cs_adler (ds_strm X) in
  let s2 := mput (mput X p (h mod 2 ^ 32 / 2 ^ 8) (p + 1)) (p + 1) (szwrap 32 h) (p + 2) in
  if ds_strstart X =? 0 then s2
  else mput (mput (mput (mput s2 (p + 2) ((ad / 2 ^ 16) mod 2 ^ 32 / 2 ^ 8) (p + 3)) (p + 3) (ad / 2 ^ 16) (p + 4))
                  (p + 4) (ad mod 2 ^ 32 / 2 ^ 8) (p + 5)) (p + 5) ad (p + 6).

Lemma hfix_hdr : forall X, 9 <= ds_w_bits X <= 15 -> hfix (zh_h2 X) = zh_hdr X.
Proof.
  intros X Hwb. destruct (zh_h2_eq X Hwb) as [_ H2]. unfold hfix, zh_hdr. apply hfix_ok. lia.
Qed.

Lemma zh_stM_eq : forall X, 9 <= ds_w_bits X <= 15 -> 0 <= cs_adler (ds_strm X) -> zh_stM X = zh_st X.
Proof.
  intros X Hwb Had. pose proof (zh_hdr_range X Hwb) as Hr.
  unfold zh_stM, zh_st, putShortMSB. rewrite hfix_hdr by exact Hwb. cbv zeta.
  revert Hr. generalize (zh_hdr X) as hdr. intros hdr Hr.
  change (cs_adler (ds_strm (put_byte (put_byte X (Z.shiftr hdr 8)) (Z.land hdr 255)))) with (cs_adler (ds_strm X)).
  revert Had. generalize (cs_adler (ds_strm X)) as ad. intros ad Had.
  mput_step (Z.shiftr hdr 8).
  2:{ rewrite !wrap8_mod', Z.shiftr_div_pow2 by lia. rewrite (Z.mod_small hdr) by lia. reflexivity. }
  mput_step (Z.land hdr 255).
  2:{ rewrite !wrap8_mod', (szwrap_small 32) by lia. symmetry. apply b8_land255. }
  destruct (ds_strstart X =? 0); cbn [negb]; [reflexivity|].
  mput_step (Z.shiftr (wrap32 (Z.shiftr ad 16)) 8).
  2:{ rewrite !wrap8_mod', !Z.shiftr_div_pow2, wrap32_mod by lia. reflexivity. }
  mput_step (Z.land (wrap32 (Z.shiftr ad 16)) 255).
  2:{ rewrite !wrap8_mod', !Z.shiftr_div_pow2, wrap32_mod by lia. rewrite b8_land255, b8_mod32. reflexivity. }
  mput_step (Z.shiftr (Z.land ad 65535) 8).
  2:{ rewrite !wrap8_mod', !Z.shiftr_div_pow2 by lia. apply b8_hi32. exact Had. }
  mput_step (Z.land (Z.land ad 65535) 255).
  2:{ rewrite !wrap8_mod'. apply b8_lo. exact Had. }
  reflexivity.
Qed.


Lemma zh_st_pending : forall X, ds_pending (zh_st X) = ds_pending X + (if ds_strstart X =? 0 then 2 else 6).
Proof.
  intros X. unfold zh_st, putShortMSB. destruct (ds_strstart X =? 0); cbn [negb]; rewrite !put_byte_pending; lia.
Qed.
Lemma zh_st_strm : forall X, ds_strm (zh_st X) = ds_strm X.
Proof. intros X. unfold zh_st, putShortMSB. destruct (ds_strstart X =? 0); reflexivity. Qed.





Definition gz_xfl (X : deflate_state) : Z :=
  if Z.eqb (ds_level X) 9 then 2
  else if Z.leb Z_HUFFMAN_ONLY (ds_strategy X) || Z.ltb (ds_level X) 2 then 4 else 0.


Definition gz_st (X : deflate_state) : deflate_state :=
  let s := set_strm X (cset_adler (ds_strm X) crc32_init) in
  let s := put_byte s 31 in let s := put_byte s 139 in let s := put_byte s 8 in
  let s := put_byte s 0 in let s := put_byte s 0 in let s := put_byte s 0 in let s := put_byte s 0 in let s := put_byte s 0 in
  let s := put_byte s (gz_xfl X) in
  let s := put_byte s OS_CODE in
  set_status s BUSY_STATE.


Definition gz_xflM (X : deflate_state) : Z :=
  Z.lor (if 1 <? ds_strategy X then 1 else 0) (if ds_level X <? 2 then 1 else 0) * 2 ^ 2.

Definition gz_stM (X : deflate_state) (xfl : Z) : deflate_state :=
  let p := ds_pending X in
  let s := set_strm X (cset_adler (ds_strm X) 0) in
  let s := mput2 s p 31 (p + 1) in let s := mput2 s (p + 1) (-117) (p + 2) in let s := mput2 s (p + 2) 8 (p + 3) in
  let s := mput2 s (p + 3) 0 (p + 4) in let s := mput2 s (p + 4) 0 (p + 5) in let s := mput2 s (p + 5) 0 (p + 6) in
  let s := mput2 s (p + 6) 0 (p + 7) in let s := mput2 s (p + 7) 0 (p + 8) in
  let s := mput2 s (p + 8) xfl (p + 9) in
  let s := mput2 s (p + 9) 3 (p + 10) in
  set_status s 113.


Fixpoint mputl (s : deflate_state) (l : list (Z * Z * Z)) : deflate_state :=
  match l with [] => s | (i, c, pn) :: l' => mputl (mput s i c pn) l' end.
Fixpoint putl (s : deflate_state) (cs : list Z) : deflate_state :=
  match cs with [] => s | c :: cs' => putl (put_byte s c) cs' end.
Fixpoint MOK (p : Z) (l : list (Z * Z * Z)) (cs : list Z) : Prop :=
  match l, cs with
  | [], [] => True
  | (i, c, pn) :: l', c' :: cs' => i = p /\ pn = p + 1 /\ wrap8 c = wrap8 c' /\ MOK (p + 1) l' cs'
  | _, _ => False
  end.
Lemma mputl_putl : forall l cs s, MOK (ds_pending s) l cs -> mputl s l = putl s cs.
Proof.
  induction l as [|[[i c] pn] l IH]; intros [|c' cs] s H; cbn [MOK] in H; try contradiction; [reflexivity|].
  destruct H as (Hi & Hpn & Hc & H). cbn [mputl putl].
  rewrite (mput_put s i c pn c' Hi Hpn Hc). apply IH. rewrite put_byte_pending. exact H.
Qed.
Lemma mputl2_putl : forall l cs s, MOK (ds_pending s) l cs -> mputl2 s l = putl s cs.
Proof.
  induction l as [|[[i c] pn] l IH]; intros [|c' cs] s H; cbn [MOK] in H; try contradiction; [reflexivity|].
  destruct H as (Hi & Hpn & Hc & H). cbn [mputl2 putl].
  rewrite (mput2_put s i c pn c' Hi Hpn Hc). apply IH. rewrite put_byte_pending. exact H.
Qed.

Lemma gz_stM_eq : forall X xfl,
  wrap8 xfl = wrap8 (gz_xfl X) -> gz_stM X xfl = gz_st X.
Proof.
  intros X xfl Hx. unfold gz_stM, gz_st, crc32_init, OS_CODE, BUSY_STATE. cbv zeta.
  set (s0 := set_strm X (cset_adler (ds_strm X) 0)).
  set (p := ds_pending X).
  change (set_status (mputl2 s0 [(p, 31, p + 1); (p + 1, -117, p + 2); (p + 2, 8, p + 3); (p + 3, 0, p + 4);
                                (p + 4, 0, p + 5); (p + 5, 0, p + 6); (p + 6, 0, p + 7); (p + 7, 0, p + 8);
                                (p + 8, xfl, p + 9); (p + 9, 3, p + 10)]) 113
          = set_status (putl s0 [31; 139; 8; 0; 0; 0; 0; 0; gz_xfl X; 3]) 113).
  rewrite (mputl2_putl _ [31; 139; 8; 0; 0; 0; 0; 0; gz_xfl X; 3]); [reflexivity|].
  assert (Ep : ds_pending s0 = p) by reflexivity. rewrite Ep.
  cbn [MOK]. repeat split; first [exact Hx | lia].
Qed.

Lemma gz_xflM_ok : forall X, ds_level X <> 9 -> wrap8 (gz_xflM X) = wrap8 (gz_xfl X).
Proof.
  intros X H9. unfold gz_xflM, gz_xfl, Z_HUFFMAN_ONLY. replace (ds_level X =? 9) with false by (symmetry; apply Z.eqb_neq; exact H9).
  destruct (Z.ltb_spec 1 (ds_strategy X)); destruct (Z.leb_spec 2 (ds_strategy X)); try lia;
    destruct (ds_level X <? 2); reflexivity.
Qed.

Lemma gz_xfl9 : forall X, ds_level X = 9 -> wrap8 2 = wrap8 (gz_xfl X).
Proof. intros X H9. unfold gz_xfl. rewrite (proj2 (Z.eqb_eq _ _) H9). reflexivity. Qed.


Lemma putl_pending : forall cs s, ds_pending (putl s cs) = ds_pending s + Z.of_nat (length cs).
Proof.
  induction cs as [|c cs IH]; intros s; cbn [putl length]; [lia|].
  rewrite IH, put_byte_pending. lia.
Qed.
Lemma putl_keeps : forall {A} (g : deflate_state -> A) wi, keeps g true wi -> forall cs s, g (putl s cs) = g s.
Proof.
  intros A g wi K. induction cs as [|c cs IH]; intros s; cbn [putl]; [reflexivity|].
  rewrite IH. apply (k_put_byte g true wi K eq_refl).
Qed.

Lemma gz_st_putl : forall X,
  gz_st X = set_status (putl (set_strm X (cset_adler (ds_strm X) crc32_init)) [31; 139; 8; 0; 0; 0; 0; 0; gz_xfl X; OS_CODE]) BUSY_STATE.
Proof. intros X. reflexivity. Qed.

Lemma gz_st_facts : forall X,
  ds_pending (gz_st X) = ds_pending X + 10 /\ ds_strm (gz_st X) = cset_adler (ds_strm X) crc32_init /\ ds_status (gz_st X) = BUSY_STATE.
Proof.
  intros X. rewrite gz_st_putl.
  split; [|split].
  - gs. rewrite putl_pending. gs. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. reflexivity.
  - gs. rewrite (putl_keeps ds_strm true keeps_strm). gs. reflexivity.
  - gs. reflexivity.
Qed.
End RefDeflateM.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.






Definition bytes_okP (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.
Definition zstrm_okP (z : zstrm) : Prop :=
  0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ 0 <= zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31.

Definition dcall_wf (zc : ZCall) : Prop :=
  zstrm_okP (zc_strm zc) /\ 0 <= zc_avail_out zc < 2 ^ 32 /\ zlength (zc_input zc) < 2 ^ 32 /\ bytes_okP (zc_input zc).


Definition DCH : Type := list (option (blk * (Z -> Z))).
Definition dhooks : zhooks DCH :=
  mkHooks (fun _ _ => fun chs : DCH => match chs with
                                      | [] => MRet (None, [])
                                      | c :: chs' => MRet (c, chs')
                                      end)
          (fun _ => fun chs : DCH => MRet (tt, chs)).
Definition dpure {A} (m : SM DCH A) (chs : DCH) : option A :=
  match m chs with MRet p => Some (fst p) | _ => None end.

Inductive dreach : deflate_state -> Prop :=
| DR_init : forall zc level method wb memlevel strategy chs s zr,
    5 <= memlevel ->
    dpure (deflateInit2_m dhooks zc level method wb memlevel strategy) chs = Some (Some s, zr) -> dreach s
| DR_deflate : forall s zc flush s' zr,
    dreach s -> dcall_wf zc -> 0 <= flush < 16 ->
    deflate_m s zc flush = (s', zr) -> dreach s'
| DR_setdict : forall s zc dict s' zr,
    dreach s -> zstrm_okP (zc_strm zc) -> bytes_okP dict -> 0 < zlength dict < 2 ^ 32 ->
    deflateSetDictionary_m s zc dict = (s', zr) -> dreach s'.

Definition reach (ds : deflate_state) (zc : ZCall) (flush : Z) : Prop :=
  dreach ds /\ dcall_wf zc /\ 0 <= flush < 16.






Definition st4 (st : Z) : Prop := st = INIT_STATE \/ st = GZIP_STATE \/ st = BUSY_STATE \/ st = FINISH_STATE.

Section Obligations.
  
  Variable SAFEs : deflate_state -> Z -> Prop.
Variable SAFEf : deflate_state -> Z -> Prop.
Variable SAFEw : deflate_state -> Z -> Prop.
  Variable FB : deflate_state -> option Z -> Z -> Z -> Prop.
  Variable WF : deflate_state -> Prop.


Record DOK (X : deflate_state) : Prop := {
  ok_st : st4 (ds_status X);
  ok_wrap : - 2 <= ds_wrap X <= 2;
  ok_lf : - 2 ^ 31 <= ds_last_flush X < 2 ^ 31;
  ok_gzhead : ds_gzhead X = 0;
  ok_level : 0 <= ds_level X <= 9;
  ok_strategy : 0 <= ds_strategy X <= 4;
  ok_wbits : 9 <= ds_w_bits X <= 15;
  ok_pend : 0 <= ds_pending_out X /\ 0 <= ds_pending X /\ ds_pending_out X + ds_pending X <= ds_lit_bufsize X * 4;
  ok_bi : 0 <= ds_bi_valid X <= 16 /\ 0 <= ds_bi_buf X < 2 ^ 16;
  ok_strstart : 0 <= ds_strstart X < 2 ^ 32;
  ok_look : 0 <= ds_lookahead X < 2 ^ 32;
  ok_bs : - 2 ^ 63 <= ds_block_start X < 2 ^ 63;
  ok_ins : 0 <= ds_insert X < 2 ^ 32;
  ok_sn : 0 <= ds_sym_next X < 2 ^ 32;
  ok_ain : 0 <= cs_avail_in (ds_strm X) < 2 ^ 32;
  ok_aout : 0 <= cs_avail_out (ds_strm X) < 2 ^ 32;
  ok_nin : 0 <= cs_next_in (ds_strm X) /\ cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) = arr_len (cs_input (ds_strm X));
  ok_tin : 0 <= cs_total_in (ds_strm X) < 2 ^ 64;
  ok_tout : 0 <= cs_total_out (ds_strm X) < 2 ^ 64;
  ok_adler : 0 <= cs_adler (ds_strm X) < 2 ^ 64;
  ok_dt : - 2 ^ 31 <= cs_data_type (ds_strm X) < 2 ^ 31 }.


Definition fp_ok (X : deflate_state) : Prop :=
  let PBL := ds_lit_bufsize X * 4 in
  BINV PBL X
  /\ (let X1 := tr_flush_bits X in
      0 <= ds_pending X1 < 2 ^ 31 /\ ds_pending X1 <= PBL /\ 0 <= ds_pending_out X1 /\ ds_pending_out X1 + fp_len X1 <= PBL
      /\ 0 <= cs_total_out (ds_strm X1) < 2 ^ 64).


Definition lz_keeps (X X' : deflate_state) : Prop :=
  (ds_w_size X', ds_hash_size X', ds_lit_bufsize X') = (ds_w_size X, ds_hash_size X, ds_lit_bufsize X)
  /\ arr_len (ds_window X') = arr_len (ds_window X) /\ arr_len (ds_prev X') = arr_len (ds_prev X)
  /\ arr_len (ds_head X') = arr_len (ds_head X) /\ arr_len (ds_pending_buf X') = arr_len (ds_pending_buf X)
  /\ cs_input (ds_strm X') = cs_input (ds_strm X)
  /\ Z.of_nat (length (cs_out_rev (ds_strm X'))) + cs_avail_out (ds_strm X')
     = Z.of_nat (length (cs_out_rev (ds_strm X))) + cs_avail_out (ds_strm X)
  /\ 0 <= cs_avail_out (ds_strm X')
  /\ (length (cs_out_rev (ds_strm X)) <= length (cs_out_rev (ds_strm X')))%nat.


Definition fblk_ok (s : deflate_state) (last : Z) : Prop :=
  let PBL := ds_lit_bufsize s * 4 in
  let buf := if Z.leb 0 (ds_block_start s) then Some (wrap32 (ds_block_start s)) else None in
  let len := wrap64 (ds_strstart s - ds_block_start s) in
  FB s buf len last /\ BINV PBL s /\ 0 <= ds_strstart s - ds_block_start s < 2 ^ 32
  /\ - 2 ^ 63 <= ds_block_start s /\ 0 <= ds_strstart s <= 2 * ds_w_size s /\ 0 <= ds_lookahead s <= 2 * ds_w_size s
  /\ (forall j, 0 <= j < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) j < 256)
  /\ let s8 := tr_flush_block s buf len last in
     let s9 := set_block_start s8 (ds_strstart s8) in
     BINV PBL s9 /\ ds_pending (tr_flush_bits s9) <= PBL
     /\ let s10 := tr_flush_bits s9 in
        0 <= ds_pending s10 < 2 ^ 31 /\ 0 <= ds_pending_out s10 /\ ds_pending_out s10 + fp_len s10 <= PBL
        /\ 0 <= cs_total_out (ds_strm s10) < 2 ^ 64
        /\ 0 <= cs_avail_out (ds_strm (flush_block_only s last)) < 2 ^ 32
        /\ lz_keeps s (flush_block_only s last).






Definition hf_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if Z.eqb (ds_lookahead s) 0 then
    let s := fill_window s in
    if Z.eqb (ds_lookahead s) 0 then
      if Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more)) else (s, Some LBreak)
    else (s, None)
  else (s, None).


Definition hf_tally (s : deflate_state) : deflate_state * bool :=
  let s := set_match_length s 0 in
  let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
  let s := set_lookahead s (ds_lookahead s - 1) in
  let s := set_strstart s (ds_strstart s + 1) in
  (s, bflush).


Definition st_bflush0 (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  if bflush then
    let '(s, r) := flush_block s 0 in
    match r with Some bs => (s, LRet bs) | None => (s, LCont) end
  else (s, LCont).

Definition hf_body (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  let '(s1, e) := hf_fill s flush in
  match e with
  | Some o => (s1, o)
  | None => let '(s2, b) := hf_tally s1 in st_bflush0 s2 b
  end.


Definition hf_tally_ok (s1 : deflate_state) : Prop :=
  DOK s1 /\ 1 <= ds_lookahead s1 /\ ds_strstart s1 + ds_lookahead s1 <= 2 * ds_w_size s1
  /\ 0 <= ds_sym_next s1 /\ ds_sym_next s1 + 3 <= 3 * ds_lit_bufsize s1 /\ 0 <= ds_sym_end s1 < 2 ^ 32
  /\ (forall j, 0 <= j < 2 * ds_w_size s1 -> 0 <= arr_get (ds_window s1) j < 256)
  /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc s1) i < 65536)
  /\ (snd (hf_tally s1) = true -> fblk_ok (fst (hf_tally s1)) 0).

Definition hf_trip_ok (s : deflate_state) (flush : Z) : Prop :=
  DOK s
  /\ (ds_lookahead s = 0 -> fw_wf (ds_w_size s) (ds_hash_size s) s /\ DOK (fill_window s) /\ lz_keeps s (fill_window s))
  /\ (snd (hf_fill s flush) = None -> hf_tally_ok (fst (hf_fill s flush))).

Fixpoint hf_loop_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => False
  | S f => hf_trip_ok s flush
           /\ match snd (hf_body s flush) with
              | LCont => hf_loop_ok f (fst (hf_body s flush)) flush
              | _ => True
              end
  end.


Definition tail0 (s : deflate_state) (flush : Z) : deflate_state * block_state :=
  deflate_tail (set_insert s 0) flush.

Definition tail0_ok (s : deflate_state) (flush : Z) : Prop :=
  let s := set_insert s 0 in
  DOK s
  /\ (flush = Z_FINISH -> fblk_ok s 1)
  /\ (flush <> Z_FINISH -> ds_sym_next s <> 0 -> fblk_ok s 0).

Definition huff_ok (s : deflate_state) (flush : Z) : Prop :=
  hf_loop_ok (lz_fuel s) s flush
  /\ match snd (deflate_huff_loop (lz_fuel s) s flush) with
     | Some _ => True
     | None => tail0_ok (fst (deflate_huff_loop (lz_fuel s) s flush)) flush
     end
  /\ lz_keeps s (fst (deflate_huff s flush)) /\ DOK (fst (deflate_huff s flush)).






Definition rl_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if Z.leb (ds_lookahead s) MAX_MATCH then
    let s := fill_window s in
    if Z.leb (ds_lookahead s) MAX_MATCH && Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more))
    else if Z.eqb (ds_lookahead s) 0 then (s, Some LBreak)
    else (s, None)
  else (s, None).


Definition rl_run (s : deflate_state) : deflate_state :=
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


Definition rl_tally (s : deflate_state) : deflate_state * bool :=
  if Z.leb MIN_MATCH (ds_match_length s) then
    let '(s, bflush) := tr_tally_dist s 1 (ds_match_length s - MIN_MATCH) in
    let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
    let s := set_strstart s (ds_strstart s + ds_match_length s) in
    let s := set_match_length s 0 in
    (s, bflush)
  else
    let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
    let s := set_lookahead s (ds_lookahead s - 1) in
    let s := set_strstart s (ds_strstart s + 1) in
    (s, bflush).

Definition rl_body (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  let '(s1, e) := rl_fill s flush in
  match e with
  | Some o => (s1, o)
  | None => let '(s3, b) := rl_tally (rl_run s1) in st_bflush0 s3 b
  end.

Definition rl_tally_ok (s2 : deflate_state) : Prop :=
  DOK s2 /\ 1 <= ds_lookahead s2 /\ ds_strstart s2 + ds_lookahead s2 <= 2 * ds_w_size s2
  /\ 0 <= ds_match_length s2 <= ds_lookahead s2 /\ ds_match_length s2 <= MAX_MATCH
  /\ 0 <= ds_sym_next s2 /\ ds_sym_next s2 + 3 <= 3 * ds_lit_bufsize s2 /\ 0 <= ds_sym_end s2 < 2 ^ 32
  /\ (forall j, 0 <= j < 2 * ds_w_size s2 -> 0 <= arr_get (ds_window s2) j < 256)
  /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc s2) i < 65536)
  /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc s2) i < 65536)
  /\ (snd (rl_tally s2) = true -> fblk_ok (fst (rl_tally s2)) 0).


Definition rl_run_ok (s1 : deflate_state) : Prop :=
  DOK s1 /\ 1 <= ds_lookahead s1 /\ ds_strstart s1 + ds_lookahead s1 <= 2 * ds_w_size s1
  /\ (MIN_MATCH <= ds_lookahead s1 -> 0 < ds_strstart s1 -> ds_strstart s1 + MAX_MATCH < 2 * ds_w_size s1)
  /\ (forall j, 0 <= j < 2 * ds_w_size s1 -> 0 <= arr_get (ds_window s1) j < 256).

Definition rl_trip_ok (s : deflate_state) (flush : Z) : Prop :=
  DOK s
  /\ (ds_lookahead s <= MAX_MATCH -> fw_wf (ds_w_size s) (ds_hash_size s) s /\ DOK (fill_window s) /\ lz_keeps s (fill_window s))
  /\ (snd (rl_fill s flush) = None ->
      rl_run_ok (fst (rl_fill s flush)) /\ rl_tally_ok (rl_run (fst (rl_fill s flush)))).

Fixpoint rl_loop_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => False
  | S f => rl_trip_ok s flush
           /\ match snd (rl_body s flush) with
              | LCont => rl_loop_ok f (fst (rl_body s flush)) flush
              | _ => True
              end
  end.

Definition rle_ok (s : deflate_state) (flush : Z) : Prop :=
  rl_loop_ok (lz_fuel s) s flush
  /\ match snd (deflate_rle_loop (lz_fuel s) s flush) with
     | Some _ => True
     | None => tail0_ok (fst (deflate_rle_loop (lz_fuel s) s flush)) flush
     end
  /\ lz_keeps s (fst (deflate_rle s flush)) /\ DOK (fst (deflate_rle s flush)).






Definition blk_keeps (s0 s' : deflate_state) : Prop :=
  (ds_self_blk s', ds_window_blk s', ds_prev_blk s', ds_head_blk s', ds_pending_buf_blk s')
  = (ds_self_blk s0, ds_window_blk s0, ds_prev_blk s0, ds_head_blk s0, ds_pending_buf_blk s0)
  /\ lz_keeps s0 s'.


Definition dpost_ok (s0 s' : deflate_state) (rc : Z) : Prop :=
  let st0 := ds_strm s0 in let st := ds_strm s' in
  WF s' /\ DOK s' /\ blk_keeps s0 s'
  /\ 0 <= cs_next_in st <= arr_len (cs_input st0)
  /\ cs_next_in st + cs_avail_in st = arr_len (cs_input st0)
  /\ Z.of_nat (length (cs_out_rev st)) + cs_avail_out st = Z.of_nat (length (cs_out_rev st0)) + cs_avail_out st0
  /\ 0 <= cs_avail_out st
  /\ Forall (fun b => 0 <= b < 256) (cs_output st)
  /\ - 2 ^ 31 <= rc < 2 ^ 31
  /\ (cs_total_out st = wrap64 (cs_total_out st0 + Z.of_nat (length (cs_out_rev st)) - Z.of_nat (length (cs_out_rev st0)))
      \/ (rc = Z_MEM_ERROR /\ cs_total_out st = cs_total_out st0)).


Definition blocks_call_ok (s : deflate_state) (flush : Z) : Prop :=
  let s' := fst (run_compress_func s flush) in
  lz_keeps s s' /\ DOK s'
  /\ (if Z.eqb (ds_level s) 0 then SAFEs s flush
      else if Z.eqb (ds_strategy s) Z_HUFFMAN_ONLY then huff_ok s flush
      else if Z.eqb (ds_strategy s) Z_RLE then rle_ok s flush
      else if Z.leb (ds_level s) 3 then SAFEf s flush
      else SAFEw s flush).


Definition bdone_st (s : deflate_state) (flush : Z) : deflate_state :=
  if Z.eqb flush Z_PARTIAL_FLUSH then tr_align s
  else if negb (Z.eqb flush Z_BLOCK) then
    let s := tr_stored_block s None 0 0 in
    if Z.eqb flush Z_FULL_FLUSH then
      let s := clear_hash s in
      if Z.eqb (ds_lookahead s) 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s
    else s
  else s.

Definition bdone_ok (s : deflate_state) (flush : Z) : Prop :=
  let PBL := ds_lit_bufsize s * 4 in
  DOK s /\ BINV PBL s
  /\ (flush = Z_PARTIAL_FLUSH -> ds_pending (tr_align s) <= PBL)
  /\ (flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> ds_pending (tr_stored_block s None 0 0) <= PBL)
  /\ DOK (bdone_st s flush) /\ fp_ok (bdone_st s flush)
  /\ DOK (flush_pending (bdone_st s flush)).


Definition blocks_ok (s0 s : deflate_state) (flush : Z) : Prop :=
  DOK s
  /\ (negb (Z.eqb (cs_avail_in (ds_strm s)) 0) || negb (Z.eqb (ds_lookahead s) 0)
      || (negb (Z.eqb flush Z_NO_FLUSH) && negb (Z.eqb (ds_status s) FINISH_STATE)) = true ->
      blocks_call_ok s flush
      /\ let '(s1, bstate) := run_compress_func s flush in
         let s2 := if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done
                   then set_status s1 FINISH_STATE else s1 in
         DOK s2
         /\ (block_state_eqb bstate need_more || block_state_eqb bstate finish_started = true ->
             dpost_ok s0 (if Z.eqb (cs_avail_out (ds_strm s2)) 0 then set_last_flush s2 (-1) else s2) Z_OK)
         /\ (bstate = block_done ->
             bdone_ok s2 flush
             /\ (Z.eqb (cs_avail_out (ds_strm (flush_pending (bdone_st s2 flush)))) 0 = true ->
                 dpost_ok s0 (set_last_flush (flush_pending (bdone_st s2 flush)) (-1)) Z_OK))).


Definition trailer_st (s : deflate_state) : deflate_state :=
  let st := ds_strm s in
  if Z.eqb (ds_wrap s) 2 then
    let a := cs_adler st in let t := cs_total_in st in
    let s := put_byte s (Z.land a 255) in
    let s := put_byte s (Z.land (Z.shiftr a 8) 255) in
    let s := put_byte s (Z.land (Z.shiftr a 16) 255) in
    let s := put_byte s (Z.land (Z.shiftr a 24) 255) in
    let s := put_byte s (Z.land t 255) in
    let s := put_byte s (Z.land (Z.shiftr t 8) 255) in
    let s := put_byte s (Z.land (Z.shiftr t 16) 255) in
    put_byte s (Z.land (Z.shiftr t 24) 255)
  else
    let a := cs_adler st in
    putShortMSB (putShortMSB s (wrap32 (Z.shiftr a 16))) (Z.land a 65535).

Definition trailer_ok (s0 s : deflate_state) : Prop :=
  let PBL := ds_lit_bufsize s * 4 in
  DOK s /\ 0 < ds_wrap s
  /\ ds_pending s + (if Z.eqb (ds_wrap s) 2 then 8 else 4) <= PBL
  /\ DOK (trailer_st s) /\ fp_ok (trailer_st s)
  /\ let s2 := flush_pending (trailer_st s) in
     DOK s2 /\ 0 <= ds_pending s2 < 2 ^ 64 /\ 0 < ds_wrap s2
     /\ dpost_ok s0 (set_wrap s2 (- ds_wrap s2)) (if negb (Z.eqb (ds_pending s2) 0) then Z_OK else Z_STREAM_END).


Definition zhdr_st (s : deflate_state) : deflate_state :=
  let header := Z.shiftl (Z_DEFLATED + Z.shiftl (ds_w_bits s - 8) 4) 8 in
  let level_flags :=
    if Z.leb Z_HUFFMAN_ONLY (ds_strategy s) || Z.ltb (ds_level s) 2 then 0
    else if Z.ltb (ds_level s) 6 then 1
    else if Z.eqb (ds_level s) 6 then 2
    else 3 in
  let header := Z.lor header (Z.shiftl level_flags 6) in
  let header := if negb (Z.eqb (ds_strstart s) 0) then Z.lor header PRESET_DICT else header in
  let header := header + (31 - header mod 31) in
  let s := putShortMSB s header in
  let s :=
    if negb (Z.eqb (ds_strstart s) 0) then
      let adler := cs_adler (ds_strm s) in
      let s := putShortMSB s (wrap32 (Z.shiftr adler 16)) in
      putShortMSB s (Z.land adler 65535)
    else s in
  let s := set_strm s (cset_adler (ds_strm s) adler32_init) in
  set_status s BUSY_STATE.

Definition gzhdr_st (s : deflate_state) : deflate_state :=
  let s := set_strm s (cset_adler (ds_strm s) crc32_init) in
  let s := put_byte s 31 in
  let s := put_byte s 139 in
  let s := put_byte s 8 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s (if Z.eqb (ds_level s) 9 then 2
                       else if Z.leb Z_HUFFMAN_ONLY (ds_strategy s) || Z.ltb (ds_level s) 2 then 4
                       else 0) in
  let s := put_byte s OS_CODE in
  set_status s BUSY_STATE.


Definition hdr_ok (s0 s : deflate_state) (hst : deflate_state) (room : Z) : Prop :=
  DOK s /\ ds_pending s + room <= ds_lit_bufsize s * 4
  /\ DOK hst /\ fp_ok hst
  /\ let s2 := flush_pending hst in
     DOK s2 /\ 0 <= ds_pending s2 < 2 ^ 64
     /\ (ds_pending s2 <> 0 -> dpost_ok s0 (set_last_flush s2 (-1)) Z_OK).


Definition finish_ok (s0 s : deflate_state) (flush : Z) : Prop :=
  DOK s
  /\ (flush <> Z_FINISH -> dpost_ok s0 s Z_OK)
  /\ (flush = Z_FINISH -> ds_wrap s <= 0 -> dpost_ok s0 s Z_STREAM_END)
  /\ (flush = Z_FINISH -> 0 < ds_wrap s -> trailer_ok s0 s).


Definition body_ok (s0 s : deflate_state) (flush : Z) : Prop :=
  DOK s
  /\ (ds_status s = FINISH_STATE /\ cs_avail_in (ds_strm s) <> 0 ->
      dpost_ok s0 (fst (err_return s Z_BUF_ERROR)) Z_BUF_ERROR)
  /\ (~ (ds_status s = FINISH_STATE /\ cs_avail_in (ds_strm s) <> 0) ->
      let s4 := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
      DOK s4
      /\ (ds_status s4 = INIT_STATE -> hdr_ok s0 s4 (zhdr_st s4) 6)
      /\ let s5 := if Z.eqb (ds_status s4) INIT_STATE then flush_pending (zhdr_st s4) else s4 in
         ((ds_status s4 = INIT_STATE -> ds_pending s5 = 0) ->
          (ds_status s5 = GZIP_STATE -> hdr_ok s0 s5 (gzhdr_st s5) 10)
          /\ let s6 := if Z.eqb (ds_status s5) GZIP_STATE then flush_pending (gzhdr_st s5) else s5 in
             ((ds_status s5 = GZIP_STATE -> ds_pending s6 = 0) ->
              blocks_ok s0 s6 flush
              /\ (snd (deflate_blocks s6 flush) = None -> finish_ok s0 (fst (deflate_blocks s6 flush)) flush)))).


Definition rank_err (s0 : deflate_state) (flush : Z) : Prop :=
  cs_avail_in (ds_strm s0) = 0 /\ RANK flush <= RANK (ds_last_flush s0) /\ flush <> Z_FINISH.

Definition deflate_safe (ds : deflate_state) (zc : ZCall) (flush : Z) : Prop :=
  let s0 := set_strm ds (cstrm_of_call zc) in
  DOK s0 /\ deflateStateCheck s0 = false /\ - 2 <= ds_last_flush s0 <= 5
  /\ 
     dpost_ok s0 s0 Z_STREAM_ERROR
  /\ dpost_ok s0 (fst (err_return s0 Z_STREAM_ERROR)) Z_STREAM_ERROR
  /\ dpost_ok s0 (fst (err_return s0 Z_BUF_ERROR)) Z_BUF_ERROR
  /\ (flush <= 5 -> ~ (ds_status s0 = FINISH_STATE /\ flush <> Z_FINISH) -> cs_avail_out (ds_strm s0) <> 0 ->
      let s1 := set_last_flush s0 flush in
      DOK s1
      /\ (ds_pending s1 <> 0 ->
          fp_ok s1
          /\ let s2 := flush_pending s1 in
             DOK s2
             /\ (cs_avail_out (ds_strm s2) = 0 -> dpost_ok s0 (set_last_flush s2 (-1)) Z_OK)
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_ok s0 s2 flush))
      /\ (ds_pending s1 = 0 ->
          (rank_err s0 flush -> dpost_ok s0 (fst (err_return s1 Z_BUF_ERROR)) Z_BUF_ERROR)
          /\ (~ rank_err s0 flush -> body_ok s0 s1 flush))).

End Obligations.





Lemma hf_body_eq : forall s flush, deflate_huff_body s flush = hf_body s flush.
Proof.
  intros s flush. unfold deflate_huff_body, hf_body, hf_fill, hf_tally, st_bflush0.
  destruct (ds_lookahead s =? 0).
  - destruct (ds_lookahead (fill_window s) =? 0); [destruct (flush =? Z_NO_FLUSH); reflexivity|].
    destruct (tr_tally_lit _ _) as [s2 b]. reflexivity.
  - destruct (tr_tally_lit _ _) as [s2 b]. reflexivity.
Qed.

Lemma rl_body_eq : forall s flush, deflate_rle_body s flush = rl_body s flush.
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSafe ()) [] "p%1p%2p'2g0000S10g001TS11g0022S12g00IYS13f1O1g03biS14O2g007iS15Q15g01>@S16g00:MS17Q10g03dGS18O2S19Q17Q10g03edS1:Q18O1Q19Q15Q17Q10Q1:Q18O1O2S1;f0Q15Q1;g03fFS1<Q12Q13g03fdS1=f3O1O1S1>Q14O2g00Q=S1?f2g03hAS1@O2O2g00:mS1AQ10Q1:Q18O1Q1=f3O1g03iZS1BQ18g03j<S1Cg03kYS1DO1O2S1EO4Q15Q1;Q1?Q1>g00FCS1FO2S1GQ1AQ10Q1:Q18O1Q1=f3O1Q1BQ18g03m8S1HO2S1IO4Q1AQ10Q1:Q18O1Q1=f3O1g03ZmS1JQ18O1O4n0100000020000n0100000020000Q1AQ10Q1:Q18O1f3Q1JQ18O1O4n0100000020100S1KQ1:Q18Q19f0Q1AQ10Q18f2f0O4S1LQ17Q10Q15Q19Q15Q17Q10Q15O2S1MQ12g00WjS1Ng03nUS1OQ15Q10Q1<Q12Q1NQ13g039bS1Pf1Q1FO2S1QO1O2g00<iS1RQ1Fg006IS1SQ1QO1S1TO2O2Q17Q11Q15Q10g0409S1Ug02R_S1VQ1VQ1Vg024AO1O1O1S1Wg00DeS1XQ1QO1S1Yg00^LS1ZQ11Q1Yg002lS1[Q1Tg00b\S1\g00c:S1]O1O2S1^O3Q1^O4Q15Q10f0Q15Q10Q1RQ13Q1PQ1Pf3Q1FO2S1_Q1[Q14Q1[g002OS1`Q1SQ1_O1S1aQ14O2S1bg041TS1cQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1VQ1WO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1dQ1XQ1_O1S1eQ1ZQ11Q1eQ1[Q1aQ1\Q1]O1O2O3f1Q1bO5O2O2O2S1fO1S1gQ1OQ1fO1O2Q1PQ1fQ1gO2Q1fn0100000020101Q1_i202okn0112000020100i211xi224scann2001121000121122120Q1Qn0100000020100S1hO1S1iO2Q17Q10Q15Q1Mg0433S1jQ1hQ1\Q1]O1Q1[Q1iQ1NO2O3Q1AQ10Q15Q1Pg00>jS1kg00YHS1lf1Q1[Q13f1O1Q1Of1O1O2O2S1mQ1`Q1SQ1mO1Q1OQ1mO1O2O2Q1FO2S1nf0O4S1oi231si246bflushn2001121000120123124Q17Q10Q15Q1Mg044NS1pQ1hQ1ZQ11Q1XQ1hO1Q1SQ1hO1O3O2Q1AQ10Q15Q1kQ1lf1Q1[Q13f1O1Q1\Q1]O1O2O2S1qQ1`Q1SQ1qO1Q1\Q1]O1O2O2S1rf0O4S1sn2001121000120123124n0100000020101S1tQ15Q19f0Q17Q10Q1:g045hS1uO1Q19g047GS1vf1Q1FO2Q1:Q1uQ19f0Q1AQ10Q18f2Q1Cf0O1O4Q1AQ10Q18f1g048eS1wO4S1xi251ri262bsn10112500021012600S1yn2001121000120123125Q1xn0112400020000S1zn2001121000120123124i275earlyi281on10112700021012801S1{n2001121000121123127Q17Q10Q1:Q18O1Q19Q1KQ1:Q18Q19f0Q1LQ17Q10Q15Q19Q1tQ1zi292s3i2:1bn200112100012012912:i2;1en10112;00021012801S1|i2<2s1n200112100012112<12;O3f0Q1<Q12Q13Q1=f2O1O1Q14O2Q1?f1Q1@O2O2Q15Q15Q16Q19Q17Q10Q1:Q18O1Q19Q15Q1;f0Q1AQ10Q1:Q18O1Q1=f4O1Q1EO4Q15Q1;Q1?Q13Q1=f4O1O1Q1FO2Q1AQ10Q1:Q18O1Q1=f4O1Q1IO4Q1AQ10Q1:Q18O1Q1=f4O1Q1JQ18O1O4n0100000020000n0100000020000S1}Q1{n2001121000121123127Q17Q10Q1:Q18O1Q19Q1}Q1|n200112100012112<12;O3f0g01Z7S1~Q19Q1AQ10Q18Q1=f3O1Q1CQ1DO1O4O2Q1GQ15Q15Q16Q19Q17Q10Q1:Q18O1Q19Q15Q1;f0Q1AQ10Q1:Q18O1Q1=f5O1Q1IO4Q1AQ10Q1:Q18O1Q1=f5O1Q1JQ18O1O4n0100000020000S20Q1{n2001121000121123127Q17Q10Q1:Q18O1Q19Q20Q1|n200112100012112<12;O3f0Q1~Q19Q1AQ10Q18Q1=f4O1Q1HO4O2Q1PQ1=f4O1Q1FO2Q10Q1<Q12Q1NQ13f0O1O2Q1RQ1FQ1Sf0O1O2O2Q15Q15Q16Q19Q17Q10Q15Q19Q15Q1MQ12Q1NQ1OQ15Q10f0Q17Q11Q15Q10Q1UQ1WQ1Xf2O1Q1ZQ11Q1Xf2O1Q1[Q1Sf2O1Q1\Q1]O1O2S21O3Q21O4Q15Q10f0Q15Q10Q1RQ13Q1Pf4Q1[Q14Q1[Q1`Q1Sf4O1Q14O2S22Q1cQ1dQ1Xf4O1Q1ZQ11Q1Xf4O1Q1[Q1Sf4O1Q1\Q1]O1O2O3f1Q22O5O2O2O2S23O1S24Q1OQ23O1O2Q1PQ23Q24O2Q23n0100000020101f4n0112000020100n2001121000121122120f2n0100000020100S25O1S26O2Q17Q10Q15Q1MQ1jQ25Q1\Q1]O1Q1[Q26Q1NO2O3Q1on2001121000120123124Q17Q10Q15Q1MQ1pQ25Q1ZQ11Q1XQ25O1Q1SQ25O1O3O2Q1sn2001121000120123124n0100000020101S27Q1zn2001121000120123124Q17Q10Q15Q19Q27Q1zn200112100012012912:O3f0Q1UQ1WQ1Xf1O1Q1ZQ11Q1Xf1O1Q1[Q1Sf1O1Q1\Q1]O1O2S28O3Q28O4Q17Q11Q15O2Q17Q11Q15Q16Q19Q17Q10Q15Q19Q15Q1MQ12Q1NQ1OQ17Q11Q15Q10f0Q15Q10f0Q15Q10Q1RQ13Q1Pf5Q1[Q14Q1[Q1`Q1Sf5O1Q14O2S29Q1cQ1dQ1Xf5O1Q1ZQ11Q1Xf5O1Q1[Q1Sf5O1Q1\Q1]O1O2O3f1Q29O5O2O2O2S2:O1S2;Q1OQ2:O1O2Q1PQ2:Q2;O2Q2:n0100000020101f5n0112000020100n2001121000121122120S2<O1S2=O2Q17Q10Q15Q1MQ1jQ2<Q1\Q1]O1Q1[Q2=Q1NO2O3Q1on2001121000120123124Q17Q10Q15Q1MQ1pQ2<Q1ZQ11Q1XQ2<O1Q1SQ2<O1O3O2Q1sn2001121000120123124n0100000020101S2>Q1zn2001121000120123124Q17Q10Q15Q19Q2>Q1zn200112100012012912:O3f0Q11Q15Q15Q16Q19Q17Q10Q15Q19Q15Q1MQ12Q1NQ1OQ15Q10f0Q15Q10Q1RQ13Q1Pf7Q1[Q14Q1[Q1`Q1Sf7O1Q14O2S2?Q1cQ1dQ1Xf7O1Q1ZQ11Q1Xf7O1Q1[Q1Sf7O1Q1\Q1]O1O2O3f2Q2?O5O2O2O2S2@O1S2AQ1OQ2@O1O2Q1PQ2@Q2AO2Q2@n0100000020101S2Bf7n0112000020100S2CO1S2DO2Q17Q10Q15Q1MQ1jQ2CQ1\Q1]O1Q1[Q2DQ1NO2O3Q1on2001121000120123124Q17Q10Q15Q1MQ1pQ2CQ1ZQ11Q1XQ2CO1Q1SQ2CO1O3O2Q1sn2001121000120123124n0100000020101S2EQ1zn2001121000120123124Q17Q10Q15Q19Q2EQ1zn200112100012012912:O3f0Q12Q1NQ1OQ15Q10Q1RQ13Q1Pf6Q1[Q14Q1[Q1`Q1Sf6O1Q14O2S2FQ1cQ1dQ1Xf6O1Q1ZQ11Q1Xf6O1Q1[Q1Sf6O1Q1\Q1]O1O2O3f1Q2FO5O2O2O2S2GO1S2HQ1OQ2GO1O2Q1PQ2GQ2HO2Q2Gn0100000020101O1O2Q15Q15Q16Q19Q17Q10Q15Q19Q15Q1Mf0Q17Q10Q15Q1MQ1jQ15Q10Q1RQ13Q1Pf8Q1[Q14Q1[Q1`Q1Sf8O1Q14O2S2IQ1cQ1dQ1Xf8O1Q1ZQ11Q1Xf8O1Q1[Q1Sf8O1Q1\Q1]O1O2O3f3Q2IO5O2O2O2S2JO1S2KQ1OQ2JO1O2Q1PQ2JQ2KO2Q2Jn0100000020101S2LQ1\Q1]O1Q1[Q1OQ2LO1Q1NO2O3Q1on2001121000120123124Q17Q10Q15Q1MQ1pQ2LQ1ZQ11Q1XQ2LO1Q1SQ2LO1O3O2Q1sn2001121000120123124n0100000020101S2MQ1zn2001121000120123124Q17Q10Q15Q19Q2MQ1zn200112100012012912:O3f0Q1jQ2BQ1\Q1]O1Q1[Q1OQ2BO1Q1NO2O3Q1MQ17Q10Q15Q16Q19Q17Q10Q15Q19Q17Q10Q15Q1Mf0Q1on2001121000120123124S2NQ1zn2001121000120123124Q17Q10Q15Q19Q2NQ1zn200112100012012912:O3f0Q10Q15Q1~Q19Q15Q19f0Q17Q10Q1:Q1uO1Q19Q1vQ1nQ1FO2Q1yn2001121000120123125Q1AQ10Q18Q1nQ1wO4n0112400020100O2pB012:pB0129f1f0O2i2=1pi2>1dn200112=01012112>12:S2OpB212=Q1pQ2BQ1ZQ11Q1XQ2BO1Q1SQ2BO1O3O2Q1MQ17Q10Q15Q16Q19Q17Q10Q15Q19Q17Q10Q15Q1Mf0Q1sn2001121000120123124S2PQ1zn2001121000120123124Q17Q10Q15Q19Q2PQ1zn200112100012012912:O3f0Q10Q15Q1~Q19Q15Q19f0Q17Q10Q1:Q1uO1Q19Q1vQ1rQ1FO2Q1yn2001121000120123125Q1AQ10Q18Q1rQ1wO4n0112400020100O2pB012:pB0129f1f0O2n200112=01012112>12:S2QpB212=n0112:01020101pB212:Q12Q1NQ1Of6O1O2Q15Q15Q16Q19Q17Q10Q15Q19Q15Q1Mf0Q17Q10Q15Q1MQ1jf8Q1\Q1]O1Q1[Q1Of8O1Q1NO2O3Q1on2001121000120123124Q17Q10Q15Q1MQ1pf8Q1ZQ11Q1Xf8O1Q1Sf8O1O3O2Q1sn2001121000120123124n0100000020100S2RQ1zn2001121000120123124Q17Q10Q15Q19Q2RQ1zn200112100012012912:O3f0Q1jf7Q1\Q1]O1Q1[Q1Of7O1Q1NO2O3Q1MQ2OpB212=Q1pf7Q1ZQ11Q1Xf7O1Q1Sf7O1O3O2Q1MQ2QpB212=n0112:01020101pB212:n0112:01020101pB0120i2?2scpB012?f1f0O2i2@1zn200112=01012112@12:pB212=Q12Q1NQ1Of1O1O2Q15Q15Q16Q19Q17Q10Q15Q19Q15Q1Mf0Q17Q10Q15Q1MQ1jf3Q1\Q1]O1Q1[Q1Of3O1Q1NO2O3Q1on2001121000120123124Q17Q10Q15Q1MQ1pf3Q1ZQ11Q1Xf3O1Q1Sf3O1O3O2Q1sn2001121000120123124n0100000020100S2SQ1zn2001121000120123124Q17Q10Q15Q19Q2SQ1zn200112100012012912:O3f0Q1jf2Q1\Q1]O1Q1[Q1Of2O1Q1NO2O3Q1MQ2OpB212=Q1pf2Q1ZQ11Q1Xf2O1Q1Sf2O1O3O2Q1MQ2QpB212=n0112:01020101pB212:n0112:01020101pB212:S2TpB212<n0112:01020001pB212:n0112:01020001pB212:Q1Pf2Q1FO2Q10Q2TpB212<n0112:01020101pB212:Q16Q19g04:Bf1f0O2g04;ef1f0O2O3ei2A5flushpB012ApB0123o").
Qed.

Lemma deflate_huff_tail0 : forall s flush,
  deflate_huff s flush = match deflate_huff_loop (lz_fuel s) s flush with
                         | (s', Some bs) => (s', bs)
                         | (s', None) => tail0 s' flush
                         end.
Proof. intros s flush. unfold deflate_huff, tail0. destruct (deflate_huff_loop _ _ _) as [s' [bs|]]; reflexivity. Qed.

Lemma deflate_rle_tail0 : forall s flush,
  deflate_rle s flush = match deflate_rle_loop (lz_fuel s) s flush with
                        | (s', Some bs) => (s', bs)
                        | (s', None) => tail0 s' flush
                        end.
Proof. intros s flush. unfold deflate_rle, tail0. destruct (deflate_rle_loop _ _ _) as [s' [bs|]]; reflexivity. Qed.

Lemma deflate_zlib_header_eq : forall s,
  deflate_zlib_header s =
  (let s2 := flush_pending (zhdr_st s) in
   if negb (Z.eqb (ds_pending s2) 0) then (set_last_flush s2 (-1), Some Z_OK) else (s2, None)).
Proof. intros s. reflexivity. Qed.

Lemma deflate_gzip_header_eq : forall s,
  deflate_gzip_header s =
  (let s2 := flush_pending (gzhdr_st s) in
   if negb (Z.eqb (ds_pending s2) 0) then (set_last_flush s2 (-1), Some Z_OK) else (s2, None)).
Proof. intros s. reflexivity. Qed.

Lemma deflate_trailer_eq : forall s,
  deflate_trailer s =
  (let s2 := flush_pending (trailer_st s) in
   let s3 := if Z.ltb 0 (ds_wrap s2) then set_wrap s2 (- ds_wrap s2) else s2 in
   (s3, if negb (Z.eqb (ds_pending s3) 0) then Z_OK else Z_STREAM_END)).
Proof. intros s. reflexivity. Qed.

Lemma hf_loop_ok_S : forall FB f s flush,
  hf_loop_ok FB (S f) s flush
  = (hf_trip_ok FB s flush /\ match snd (hf_body s flush) with LCont => hf_loop_ok FB f (fst (hf_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.
Lemma rl_loop_ok_S : forall FB f s flush,
  rl_loop_ok FB (S f) s flush
  = (rl_trip_ok FB s flush /\ match snd (rl_body s flush) with LCont => rl_loop_ok FB f (fst (rl_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.
