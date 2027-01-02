(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeI3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeI3 () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI28dx_core2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_wrapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_statusC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_statusC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<FINISH_STATEC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_lookaheadI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI12DX00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_good_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateAds_max_lazy_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_nice_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateCds_max_chain_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLzCconfiguration_tableC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_levelI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_ins_hK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_match_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9MAX_MATCHC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_prev_lengthI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateBds_match_availableC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_prev_matchC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_matchesC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>DeflateOverlay4nsymC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI15dmodeK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9MIN_MATCHC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=MIN_LOOKAHEADC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_sym_nextC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>DeflateOverlay7sym_okbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>DeflateOverlay9freq_histC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_static_lenI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_depthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bl_countC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeL15CHAINK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI12DX01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateCds_pending_buf_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_gzheadC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_gzindexC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_methodC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_last_flushC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_maskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_maskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_hash_shiftC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_l_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_d_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_bl_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_maxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_self_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_window_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_prev_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_head_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateBds_pending_buf_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC56Stdlib6ZArith6BinInt1Z3divI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface>Z_HUFFMAN_ONLYC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5Z_RLEC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI2=DX_core2_sameC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;sym_buf_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI18dx_pout0C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI16dx_biv".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma DX_status_wrap : forall s s',
  dx_core2 s' = dx_core2 (set_wrap (set_status s (ds_status s')) (ds_wrap s')) ->
  ds_pending s' = ds_pending s -> ds_pending_out s' = ds_pending_out s -> ds_bi_valid s' = ds_bi_valid s ->
  ds_pending_buf s' = ds_pending_buf s -> ds_lit_bufsize s' = ds_lit_bufsize s ->
  (ds_wrap s' < 0 -> ds_status s' = FINISH_STATE) ->
  (ds_status s' = FINISH_STATE -> ds_lookahead s = 0) ->
  DX s -> DX s'.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflSafeI3 ()) [] "p%1p%2p%3p'2g0000S10Q10g001US11g001oS12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12g002OS13Q13O2S14Q13O2S15Q13O2S16Q13O2Q13O2Q13O2Q13O2Q13O2Q13O2Q13O2Q13O2Q13O2Q13O2Q13O2Q13O2Q13O2Q13O2Q13O2Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q16g002mS17O2Q17O2Q17O2Q17O2Q17O2Q17O2Q17O2Q17O2Q13O2Q13O2Q17O2Q17O2Q13O2Q13O2Q13O2O2g004@S18f0O1Q18g005_S19g007=S1:f1g008]S1;f0O1O2g00:<S1<f0O1O2O1O3Q11Q13g00;YS1=f1O1Q1=f2O1O3Q11Q13g00=9S1>f2O1Q1>f3O1O3Q11Q13g00>]S1?f3O1Q1?f4O1O3Q11Q17g00@>S1@f4O1Q1@f5O1O3Q11Q13g00AbS1Af5O1Q1Af6O1O3g00CFS1BQ1<f6O1g00CbS1CO2Q11Q13Q1;f7O1g00D@S1DO3S1EpB1000Q1EQ11Q13g00EbS1Ff9O1Q1CO3pB1000g00GDS1Gf9O1Q19Q1:f:Q1;f9O1O2Q1<f9O1O2Q10Q1Gf;Q1GQ19Q1:f<Q1;f;O1O2Q1<f;O1O2O1f1Q11Q16g00H_S1HQ15Q13Q1HQ14Q13Q1HQ13Q13g00I?S1IfXO1g00JbS1JfXO1O4g00LIS1KfXO1O4g00MlS1LfXO1O4g00OUS1Mg00Q;S1NfXO1O1O3g00RYS1Og00S4S1PQ1Cg00SPS1QfYO1O2Q1BQ1QfYO1g00TnS1Rg00ULS1SQ1SQ1SQ1SQ1SQ1SQ1SQ1SQ1SQ1SQ1SQ1SQ1SQ1SQ1SQ1Sg00V1S1TO1O1S1UO1O1S1VO1S1WO1S1XO1O1S1YO1O1O1O1O1O1O1O1O1S1ZO2O2Q1Pg00VVS1[fZO1g00X5S1\fZO1O2Q1OQ1PQ1Cg00YTS1]f[O1O2Q1PQ1]f[O1g00[9S1^O2O2Q1OQ1PQ1Cg00\XS1_f\O1O2Q1PQ1_f\O1Q1^O2O2g00^<S1`Q11Q13g00^VS1af]O1Q1CO3Q11Q13Q1af]O1Q1RQ1TO1O3O2Q1OQ1PQ1Cg00`>S1bf^O1O2Q1BQ1bf^O1g00aaQ1RQ1SQ1TO1O1S1cQ1RQ1WO1O2S1dO2O2Q1OQ1PQ1Cg00b>S1ef_O1O2Q1PQ1ef_O1g00c^S1fg00d;S1gf_O1Q1cO2O2O2Q1Pg00eWS1hf`O1g00g:S1if`O1O2Q11Q13g00h^S1jfaO1Q1Rg00j:S1kQ1TO1O1S1lO3Q1OQ11Q13Q1_fbO1Q1cO3Q1BQ1]fbO1g00j_S1mO2O2pB1000g00l>S1nQ11Q13Q1jfbO1Q1RQ1UO1S1oO3O1Q11Q13Q1afcO1Q1CO3pB1000Q11Q13Q1jfcO1Q1oO3Q1OQ1PQ1cQ1]fdO1O2Q1OQ11Q13Q1afdO1Q1RQ1TO1O3Q1PQ1RQ1TO1g00lWS1pfeO1O2S1qpB1000Q1PQ1mQ1]fdO1O2Q1OQ1PQ1]feO1Q1fQ1FfeO1Q1RQ1TO1O2O2Q1OQ1qQ1OQ1PQ1cg00n8S1rg00oNS1sQ1pfeO1g00okS1tfeO1O2O1S1uO2Q1PQ1uQ1fQ1sQ1\feO1g011OS1vO2Q1RQ1TO1O2O2O2O2O2pB1000O2O2pB1000Q11Q13Q1jfdO1Q1CO3Q1OQ11Q13Q1FfeO1Q1CO3Q1OQ1OQ1PQ1Cg0132S1wfeO1O2Q1PQ1wfeO1Q1pfeO1O2O2Q1OQ11Q13g014VS1xfeO1Q1CO3Q1PQ1efeO1Q1cO2O2O2O2pB1000Q1BQ1<feO1Q1CO2Q11Q13Q1;ffO1Q1DO3S1ypB1000Q1yQ11Q13Q1FfgO1Q1CO3pB1000Q11Q13Q1xfgO1g0167S1zQ1lQ1gfgO1O2O3Q1OQ1PQ1CQ1gfhO1O2Q1PQ1gfhO1Q1sQ1AfhO1Q1cO2O2O2Q13Q1OQ1PQ1Cf0O2S1{Q1Bf0Q1gfjO1O2O2g016TS1|fkf1O2pB1000i201jpB1120g0183S1}fjO1Q11Q13g019TS1~fkO1Q1CO3Q11Q13g01;4S20flO1Q1CO3Q1nQ11Q13Q1jfmO1Q1CO3O1Q1OQ1PQ1CQ1sQ1pfnO1Q1wfnO1O2S21O2Q1PQ21Q1fQ1zQ1RQ1SQ1kQ1XO1O1O1S22Q1gfnO1O2Q1afnO1O2O2O2pB1000g01<WS23Q13Q1OQ1PQ1Cg01>6S24Q13g01?MS25fpf1O2f0O3S26O2Q1BQ26Q1ZO2O2i211ipB1121i221tpB1122Q23Q13Q1OQ1PQ1CQ24Q13g01@jS27fqf1O2f0O3S28O2Q1BQ28Q1ZO2O2pB1121pB1122Q13Q1OQ1PQ1CQ24Q13g01BGS29fqO1f0O3S2:O2Q1BQ2:Q1RQ1YO1S2;O2O2pB1121Q13Q1OQ1{Q1Bf0Q1RQ1VO1O2O2S2<Q1OQ1PQ1CQ24Q13g01CeS2=fsO1f1O3S2>O2Q1BQ2>Q1ZO2O2pB1000pB1121Q1nQ11Q13Q1jfrO1Q1CO3O1g01EFS2?fsQ1sQ1pfsO1Q1RQ1TO1O2S2@Q2@O3pB1000Q11Q13Q1=fsO1Q1CO3Q11Q13Q1>ftO1Q1CO3pB1000Q1PQ1?ftO1Q1RQ1kQ1kQ1TO1O1O1S2AO2g01FbQ19Q1:fuQ1;ftO1O2Q1<ftO1O2S2BfLQ11Q16Q1HQ15Q13Q1HQ14Q13Q1HQ13Q13Q1Ig01H=S2CQ1;Q2CQ1;ftO1Q1@fuO1g01IbS2DfuO1Q1>fuO1Q1=fuO1Q1<fuO1g01KKS2EfuO1g01LjS2FfuO1g01NJS2GfuO1g01OiS2HfuO1Q1\fuO1g01QLS2IfuO1g01RkS2JfuO1g01TJS2KfuO1Q1ifuO1g01UiS2LfuO1g01WFS2MfuO1Q1QfuO1g01XcS2NfuO1g01ZES2OfuO1g01[gS2PfuO1g01]IS2QfuO1Q1wfuO1Q1]fuO1Q1bfuO1Q1afuO1Q1pfuO1Q1tfuO1Q1FfuO1Q1_fuO1Q1LfuO1Q1JfuO1Q1NfuO1g01^lS2RfuO1Q1IfuO1Q1KfuO1g01`MS2SfuO1g01b2S2TfuO1g01cWS2UfuO1g01e<S2VfuO1g01faS2WfuO1g01hDS2XfuO1g01igS2YfuO1g01kJS2ZfuO1g01lmS2[fuO1Q2=fuO1g01nQS2\fuO1g01onS2]fuO1g021OS2^fuO1Q29fuO1Q1AfuO1Q1xfuO1g0230S2_fuO1Q1~fuO1Q20fuO1Q1efuO1Q1[fuO1g024PS2`fuO1Q1?fuO1Q1hfuO1g025oS2afuO1g027PS2bfuO1g0293S2cfuO1g02:TS2dfuO1g02<5S2efuO1g02=]S2ffuO1OrS2gO1Q1@Q2gO1Q2DQ2gO1Q1>Q2gO1Q1=Q2gO1Q1<ftO1Q2EQ2gO1Q2FQ2gO1Q2GQ2gO1Q2HQ2gO1Q1\Q2gO1Q2IQ2gO1Q2JQ2gO1Q2KQ2gO1Q1iQ2gO1Q2LQ2gO1Q2MQ2gO1Q1QQ2gO1Q2NQ2gO1Q2OQ2gO1Q2PQ2gO1Q2QQ2gO1Q1wQ2gO1Q1]Q2gO1Q1bQ2gO1Q1aQ2gO1Q1pQ2gO1Q1tQ2gO1Q1FQ2gO1Q1_Q2gO1Q1LQ2gO1Q1JQ2gO1Q1NQ2gO1Q2RQ2gO1Q1IQ2gO1Q1KQ2gO1Q2SQ2gO1Q2TQ2gO1Q2UQ2gO1Q2VQ2gO1Q2WQ2gO1Q2XQ2gO1Q2YQ2gO1Q2ZQ2gO1Q2[Q2gO1Q2=Q2gO1Q2\Q2gO1Q2]Q2gO1Q2^Q2gO1Q29Q2gO1Q1AQ2gO1Q1xQ2gO1Q2_Q2gO1Q1~Q2gO1Q20Q2gO1Q1eQ2gO1Q1[Q2gO1Q2`Q2gO1Q1?Q2gO1Q1hQ2gO1Q2aQ2gO1Q2bQ2gO1Q2cQ2gO1Q2dQ2gO1Q2eQ2gO1Q2fQ2gO1OrS2hO1Q1JQ2hO1O4Q1KQ2hO1O4Q1LQ2hO1O4Q1MQ1NQ2hO1S2iO1O3eQ11Q16Q1HQ15Q13Q1HQ14Q13Q1HQ13Q13Q1IQ2BO1Q1JQ2BO1O4Q1KQ2BO1O4Q1LQ2BO1O4Q1MQ1NQ2BO1O1O3efKQ1OQ1PQ1CQ1QQ2hO1S2jO2Q1BQ2jQ1ZO2O2eQ1OQ1PQ1CQ1QQ2BO1S2kO2Q1BQ2kQ1ZO2O2efJQ1PQ1[Q2hO1Q1\Q2hO1O2eQ1PQ1[Q2BO1Q1\Q2BO1O2efIQ1OQ1PQ1CQ1]Q2hO1S2lO2Q1PQ2lQ1^O2O2eQ1OQ1PQ1CQ1]Q2BO1S2mO2Q1PQ2mQ1^O2O2efHQ1OQ1PQ1CQ1_Q2hO1S2nO2Q1PQ2nQ1^O2O2eQ1OQ1PQ1CQ1_Q2BO1S2oO2Q1PQ2oQ1^O2O2efGQ1`Q11Q13Q1aQ2hO1S2pQ1CO3Q11Q13Q2pQ1RQ1TO1O3O2eQ1`Q11Q13Q1aQ2BO1S2qQ1CO3Q11Q13Q2qQ1RQ1TO1O3O2efFQ1OQ1PQ1CQ1bQ2hO1S2rO2Q1BQ2rQ1dO2O2eQ1OQ1PQ1CQ1bQ2BO1S2sO2Q1BQ2sQ1dO2O2efEQ1OQ1PQ1CQ1eQ2hO1S2tO2Q1PQ2tQ1fg02?:S2uQ1xQ2hO1S2vQ1lO2S2wQ1cO2O2O2eQ1OQ1PQ1CQ1eQ2BO1S2xO2Q1PQ2xQ1fQ1gQ2BO1S2yQ1cO2O2O2efDQ1PQ1hQ2hO1Q1iQ2hO1O2eQ1PQ1hQ2BO1Q1iQ2BO1O2efCQ11Q13g02?WS2zQ13g02@7S2{Q2iQ1CO2Q1CQ2zQ13Q2{Q2RQ2hO1S2|g02@TO2Q1RQ1TO1Q2zQ13Q2{Q2|g02B2O2Q1cQ2zQ13g02CGQ2iQ1lO2Q1lQ1on0100000020000n0100000020001n0100000020001n0100000020001S2}Q1lO3Q1OQ11Q13Q1_Q2CQ1;Q2CQ1;fuO1Q1@fvO1Q2DfvO1Q1>fvO1Q1=fvO1Q1<fvO1Q2EfvO1Q2FfvO1Q2GfvO1Q2HfvO1Q1\fvO1Q2IfvO1Q2JfvO1Q2KfvO1Q1ifvO1Q2LfvO1Q2MfvO1Q1QfvO1Q2NfvO1Q2OfvO1Q2PfvO1Q2QfvO1Q1wfvO1Q1]fvO1Q1bfvO1Q1afvO1Q1pfvO1Q1tfvO1Q1FfvO1Q1_fvO1Q1LfvO1Q1JfvO1Q1NfvO1Q2RfvO1Q1IfvO1Q1KfvO1Q2SfvO1Q2TfvO1Q2UfvO1Q2VfvO1Q2WfvO1Q2XfvO1Q2YfvO1Q2ZfvO1Q2[fvO1Q2=fvO1Q2\fvO1Q2]fvO1Q2^fvO1Q29fvO1Q1AfvO1Q1xfvO1Q2_fvO1Q1~fvO1Q20fvO1Q1efvO1Q1[fvO1Q2`fvO1Q1?fvO1Q1hfvO1Q2afvO1Q2bfvO1Q2cfvO1Q2dfvO1Q2efvO1Q2ffvO1OrS2~O1Q1@Q2~O1Q2DQ2~O1Q1>Q2~O1Q1=Q2~O1Q1<fuO1Q2EQ2~O1Q2FQ2~O1Q2GQ2~O1Q2HQ2~O1Q1\Q2~O1Q2IQ2~O1Q2JQ2~O1Q2KQ2~O1Q1iQ2~O1Q2LQ2~O1Q2MQ2~O1Q1QQ2~O1Q2NQ2~O1Q2OQ2~O1Q2PQ2~O1Q2QQ2~O1Q1wQ2~O1Q1]Q2~O1Q1bQ2~O1Q1aQ2~O1Q1pQ2~O1Q1tQ2~O1Q1FQ2~O1Q1_Q2~O1Q1LQ2~O1Q1JQ2~O1Q1NQ2~O1Q2RQ2~O1Q1IQ2~O1Q1KQ2~O1Q2SQ2~O1Q2TQ2~O1Q2UQ2~O1Q2VQ2~O1Q2WQ2~O1Q2XQ2~O1Q2YQ2~O1Q2ZQ2~O1Q2[Q2~O1Q2=Q2~O1Q2\Q2~O1Q2]Q2~O1Q2^Q2~O1Q29Q2~O1Q1AQ2~O1Q1xQ2~O1Q2_Q2~O1Q1~Q2~O1Q20Q2~O1Q1eQ2~O1Q1[Q2~O1Q2`Q2~O1Q1?Q2~O1Q1hQ2~O1Q2aQ2~O1Q2bQ2~O1Q2cQ2~O1Q2dQ2~O1Q2eQ2~O1Q2fQ2~O1OrS30O1Q1cO3Q1BQ1]Q30O1S31Q1mO2O2pB1000eQ11Q13Q1jQ2BO1S32Q1lO3Q1OQ11Q13Q1_Q19Q1:fvQ1;fuO1O2Q1<fuO1O2S33O1Q1cO3Q1BQ1]Q33O1S34Q1mO2O2pB1000efBQ1nQ11Q13Q2}Q1oO3S35O1Q11Q13Q1aQ30O1S36Q1CO3pB1000eQ1nQ11Q13Q32Q1oO3S37O1Q11Q13Q1aQ33O1S38Q1CO3pB1000efAQ35Q1OQ1PQ1cQ31O2Q1OQ11Q13Q36Q1RQ1TO1O3Q1PQ1RQ1TO1Q1pQ2CQ1;Q2CQ1;fvO1Q1@fwO1Q2DfwO1Q1>fwO1Q1=fwO1Q1<fwO1Q2EfwO1Q2FfwO1Q2GfwO1Q2HfwO1Q1\fwO1Q2IfwO1Q2JfwO1Q2KfwO1Q1ifwO1Q2LfwO1Q2MfwO1Q1QfwO1Q2NfwO1Q2OfwO1Q2PfwO1Q2QfwO1Q1wfwO1Q1]fwO1Q1bfwO1Q1afwO1Q1pfwO1Q1tfwO1Q1FfwO1Q1_fwO1Q1LfwO1Q1JfwO1Q1NfwO1Q2RfwO1Q1IfwO1Q1KfwO1Q2SfwO1Q2TfwO1Q2UfwO1Q2VfwO1Q2WfwO1Q2XfwO1Q2YfwO1Q2ZfwO1Q2[fwO1Q2=fwO1Q2\fwO1Q2]fwO1Q2^fwO1Q29fwO1Q1AfwO1Q1xfwO1Q2_fwO1Q1~fwO1Q20fwO1Q1efwO1Q1[fwO1Q2`fwO1Q1?fwO1Q1hfwO1Q2afwO1Q2bfwO1Q2cfwO1Q2dfwO1Q2efwO1Q2ffwO1OrS39O1Q1@Q39O1Q2DQ39O1Q1>Q39O1Q1=Q39O1Q1<fvO1Q2EQ39O1Q2FQ39O1Q2GQ39O1Q2HQ39O1Q1\Q39O1Q2IQ39O1Q2JQ39O1Q2KQ39O1Q1iQ39O1Q2LQ39O1Q2MQ39O1Q1QQ39O1Q2NQ39O1Q2OQ39O1Q2PQ39O1Q2QQ39O1Q1wQ39O1Q1]Q39O1Q1bQ39O1Q1aQ39O1Q1pQ39O1Q1tQ39O1Q1FQ39O1Q1_Q39O1Q1LQ39O1Q1JQ39O1Q1NQ39O1Q2RQ39O1Q1IQ39O1Q1KQ39O1Q2SQ39O1Q2TQ39O1Q2UQ39O1Q2VQ39O1Q2WQ39O1Q2XQ39O1Q2YQ39O1Q2ZQ39O1Q2[Q39O1Q2=Q39O1Q2\Q39O1Q2]Q39O1Q2^Q39O1Q29Q39O1Q1AQ39O1Q1xQ39O1Q2_Q39O1Q1~Q39O1Q20Q39O1Q1eQ39O1Q1[Q39O1Q2`Q39O1Q1?Q39O1Q1hQ39O1Q2aQ39O1Q2bQ39O1Q2cQ39O1Q2dQ39O1Q2eQ39O1Q2fQ39O1OrS3:O1S3;O2S3<pB1000Q1PQ1mQ31O2Q1OQ1PQ1]Q3:O1Q1fQ1FQ3:O1Q1RQ1TO1O2O2Q1OQ3<Q1OQ1PQ1cQ1rQ1sQ3;Q1tQ3:O1O2O1S3=O2Q1PQ3=Q1fQ1sQ1\Q3:O1Q1vO2Q1RQ1TO1O2O2O2O2O2pB1000O2O2pB1000eQ37Q1OQ1PQ1cQ34O2Q1OQ11Q13Q38Q1RQ1TO1O3Q1PQ1RQ1TO1Q1pQ19Q1:fwQ1;fvO1O2Q1<fvO1O2S3>O1S3?O2S3@pB1000Q1PQ1mQ34O2Q1OQ1PQ1]Q3>O1Q1fQ1FQ3>O1Q1RQ1TO1O2O2Q1OQ3@Q1OQ1PQ1cQ1rQ1sQ3?Q1tQ3>O1O2O1S3AO2Q1PQ3AQ1fQ1sQ1\Q3>O1Q1vO2Q1RQ1TO1O2O2O2O2O2pB1000O2O2pB1000ef@Q11Q13Q2}Q1CO3S3BQ1OQ11Q13Q1FQ30O1Q1CO3S3CQ1OQ1OQ1PQ1CQ1wQ30O1S3DO2Q1PQ3DQ1pQ30O1S3EO2O2Q1OQ11Q13Q1xQ30O1S3FQ1CO3Q1PQ1eQ30O1Q1cO2O2O2O2pB1000eQ11Q13Q32Q1CO3S3GQ1OQ11Q13Q1FQ33O1Q1CO3S3HQ1OQ1OQ1PQ1CQ1wQ33O1S3IO2Q1PQ3IQ1pQ33O1S3JO2O2Q1OQ11Q13Q1xQ33O1Q1CO3Q1PQ1eQ33O1Q1cO2O2O2O2pB1000efmQ1BQ1<Q2hO1Q1CO2Q11Q13Q1;Q30O1Q1DO3pB1000eQ1BQ1<Q2BO1Q1CO2Q11Q13Q1;Q33O1Q1DO3pB1000eflQ11Q13Q1;Q2hO1Q1DO3Q3CpB1000eQ11Q13Q1;Q2BO1Q1DO3Q3HpB1000ef=Q11Q13Q2vQ1zQ1lQ2wO2O3eQ11Q13Q1xQ2BO1Q1zQ1lQ2yO2O3ef<Q1OQ1PQ1CQ2wO2Q1PQ2wQ1sQ1AQ2hO1Q1cO2O2O2eQ1OQ1PQ1CQ2yO2Q1PQ2yQ1sQ1AQ2BO1Q1cO2O2O2ef;Q13Q1OQ1{Q1Bf0Q2uQ3FQ1lO2S3KO2O2Q1|Q3:f1O2pB1000pB1120eQ13Q1OQ1{Q1Bf0Q1gQ33O1S3LO2O2Q1|Q3>f1O2pB1000pB1120ef:Q1}Q2hO1eQ1}Q2BO1ef9Q11Q13Q1~Q2hO1Q1CO3eQ11Q13Q1~Q2BO1Q1CO3ef8Q11Q13Q20Q2hO1Q1CO3eQ11Q13Q20Q2BO1Q1CO3ef7Q1nQ3BO1S3MQ1OQ1PQ1CQ1sQ3EQ3DO2S3NO2Q1PQ3NQ1fQ1zQ22Q3KO2Q36O2O2O2pB1000eQ1nQ3GO1S3OQ1OQ1PQ1CQ1sQ3JQ3IO2S3PO2Q1PQ3PQ1fQ1zQ22Q3LO2Q38O2O2O2pB1000ef6Q23Q13Q1OQ1PQ1CQ24Q13Q25Q3:f1O2f0O3S3QO2Q1BQ3QQ1ZO2O2pB1121pB1122eQ23Q13Q1OQ1PQ1CQ24Q13Q25Q3>f1O2f0O3S3RO2Q1BQ3RQ1ZO2O2pB1121pB1122ef5Q23Q13Q1OQ1PQ1CQ24Q13Q27Q3:f1O2f0O3S3SO2Q1BQ3SQ1ZO2O2pB1121pB1122eQ23Q13Q1OQ1PQ1CQ24Q13Q27Q3>f1O2f0O3S3TO2Q1BQ3TQ1ZO2O2pB1121pB1122ef4Q13Q1OQ1PQ1CQ24Q13Q29Q30O1f0O3S3UO2Q1BQ3UQ2;O2O2pB1121eQ13Q1OQ1PQ1CQ24Q13Q29Q33O1f0O3S3VO2Q1BQ3VQ2;O2O2pB1121ef3Q13Q2<Q1OQ1PQ1CQ24Q13Q2=Q3:O1f1O3S3WO2Q1BQ3WQ1ZO2O2pB1000pB1121eQ13Q2<Q1OQ1PQ1CQ24Q13Q2=Q3>O1f1O3S3XO2Q1BQ3XQ1ZO2O2pB1000pB1121ef2Q3MQ2?Q30Q1sQ3EQ1RQ1TO1O2S3YQ3YO3pB1000eQ3OQ2?Q33Q1sQ3JQ1RQ1TO1O2S3ZQ3ZO3pB1000ef1Q11Q13Q1=Q2hO1Q1CO3Q11Q13Q1>Q30O1Q1CO3pB1000eQ11Q13Q1=Q2BO1Q1CO3Q11Q13Q1>Q33O1Q1CO3pB1000ef0Q1PQ1?Q2hO1Q2AO2eQ1PQ1?Q2BO1Q2AO2eONi236dx_bivpB0123i248dx_pout0pB0124i258dx_chainpB0125i266dx_blcpB0126i278dx_depthpB0127i286dx_tdlpB0128i296dx_tfcpB0129i2:6dx_extpB012:i2;7dx_statpB012;i2<6dx_optpB012<i2=7dx_histpB012=i2>7dx_symspB012>i2?7dx_nsympB012?i2@5dx_snpB012@i2A6dx_finpB012Ai2B:dx_wrapnegpB012Bi2C6dx_st0pB012Ci2D7dx_slowpB012Di2E:dx_notslowpB012Ei2F7dx_fastpB012Fi2G5dx_hwpB012Gi2H:dx_matchespB012Hi2I5dx_pmpB012Ii2J5dx_mapB012Ji2K5dx_plpB012Ki2L5dx_mlpB012Li2M6dx_inspB012Mi2N7dx_inshpB012Ni2O6dx_cfgpB012OfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OMn1010000001M112O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123Q1Gf0O1g02Cdf1f;f:Q13Q1{g02EHS3[Q17Q1@f>O1Q17Q11Q13Q24Q13f0Q1fQ1Af>O1f2O2O3Q24Q13Q1@f?O1Q1fQ1Af?O1f2O2O3S3\O3i2P1apB012PQ3[Q13Q1Af>O1Q13Q11Q13Q24Q13Q1@f?O1Q1ff0f2O2O3Q3\O3i2Q1zpB012Qg02EfQ13Q24Q13Q1@f>O1Q1fQ1Af>O1f1O2O3O2Q1Af=O1f7O6Q1@f=O1f8O6Q11Q13Q24Q13Q1@f=O1Q1fQ1Af=O1f1O2O3S3]Q24Q13Q1@Q2CQ1;Q2CQ1;f=O1Q1@f>O1Q2Df>O1Q1>f>O1Q1=f>O1Q1<f>O1Q2Ef>O1Q2Ff>O1Q2Gf>O1Q2Hf>O1Q1\f>O1Q2If>O1Q2Jf>O1Q2Kf>O1Q1if>O1Q2Lf>O1Q2Mf>O1Q1Qf>O1Q2Nf>O1Q2Of>O1Q2Pf>O1Q2Qf>O1Q1wf>O1Q1]f>O1Q1bf>O1Q1af>O1Q1pf>O1Q1tf>O1Q1Ff>O1Q1_f>O1Q1Lf>O1Q1Jf>O1Q1Nf>O1Q2Rf>O1Q1If>O1Q1Kf>O1Q2Sf>O1Q2Tf>O1Q2Uf>O1Q2Vf>O1Q2Wf>O1Q2Xf>O1Q2Yf>O1Q2Zf>O1Q2[f>O1Q2=f>O1Q2\f>O1Q2]f>O1Q2^f>O1Q29f>O1Q1Af>O1Q1xf>O1Q2_f>O1Q1~f>O1Q20f>O1Q1ef>O1Q1[f>O1Q2`f>O1Q1?f>O1Q1hf>O1Q2af>O1Q2bf>O1Q2cf>O1Q2df>O1Q2ef>O1Q2ff>O1OrS3^O1Q1@Q3^O1Q2DQ3^O1Q1>Q3^O1Q1=Q3^O1Q1<f=O1Q2EQ3^O1Q2FQ3^O1Q2GQ3^O1Q2HQ3^O1Q1\Q3^O1Q2IQ3^O1Q2JQ3^O1Q2KQ3^O1Q1iQ3^O1Q2LQ3^O1Q2MQ3^O1Q1QQ3^O1Q2NQ3^O1Q2OQ3^O1Q2PQ3^O1Q2QQ3^O1Q1wQ3^O1Q1]Q3^O1Q1bQ3^O1Q1aQ3^O1Q1pQ3^O1Q1tQ3^O1Q1FQ3^O1Q1_Q3^O1Q1LQ3^O1Q1JQ3^O1Q1NQ3^O1Q2RQ3^O1Q1IQ3^O1Q1KQ3^O1Q2SQ3^O1Q2TQ3^O1Q2UQ3^O1Q2VQ3^O1Q2WQ3^O1Q2XQ3^O1Q2YQ3^O1Q2ZQ3^O1Q2[Q3^O1Q2=Q3^O1Q2\Q3^O1Q2]Q3^O1Q2^Q3^O1Q29Q3^O1Q1AQ3^O1Q1xQ3^O1Q2_Q3^O1Q1~Q3^O1Q20Q3^O1Q1eQ3^O1Q1[Q3^O1Q2`Q3^O1Q1?Q3^O1Q1hQ3^O1Q2aQ3^O1Q2bQ3^O1Q2cQ3^O1Q2dQ3^O1Q2eQ3^O1Q2fQ3^O1OrS3_O1Q1fQ1AQ3_O1f1O2O3O3eQ11Q13Q3]Q24Q13Q1@Q19Q1:f>Q1;f=O1O2Q1<f=O1O2S3`O1Q1fQ1AQ3`O1f1O2O3O3eQ11Q13g02F@S3af=f1O2Q3af3f1O2O3ei2R2HipB012RpB0121Q3[Q13Q1=f<O1Q13Q11Q13f0Q1CO3Q11Q13Q1>f=O1Q1CO3pB1000pB012QQ3[Q13Q1>f<O1Q13Q11Q13Q1=f=O1Q1CO3Q11Q13f1Q1CO3pB1000pB012Qg02Gaf<f2O2Q1>f;O1f8O6Q1=f;O1f9O6Q11Q13Q1=f;O1Q1CO3Q11Q13Q1>f<O1Q1CO3pB1000S3beQ3beQ3[Q13Q1?f<O1Q13Q1Pf0Q2AO2pB012Qg02I@f<f2O2Q1?f;O1f7O6Q1PQ1?f;O1Q2AO2S3ceQ3cef0O7i2S2XtpB212SpB2122i2T1XpB012Ti2U2HfpB012Ui2V2HwpB012Vi2W4ElbspB012Wi2X3EpbpB012Xi2Y3EbvpB012Yi2Z3EpopB012Zi2[2EppB012[i2\1EpB012\i2]2s'pB012]i2^1spB012^o").
Qed.

Lemma DC_set_status : forall c0 s st,
  DC c0 s -> (st = 42 \/ st = 57 \/ st = 113 \/ st = 666) ->
  (ds_wrap s < 0 -> st = FINISH_STATE) -> (st = FINISH_STATE -> ds_lookahead s = 0) ->
  DC c0 (set_status s st) /\ KV (set_status s st) = KV s /\ ds_strm (set_status s st) = ds_strm s.
Proof.
  intros c0 s st [[D X] V] Hst Hw Hf. split; [| split; reflexivity].
  split; [split|].
  - destruct D; constructor; unfold set_status; dsred; try assumption.
    unfold deflateStateCheck. dsred. unfold INIT_STATE, GZIP_STATE, BUSY_STATE, FINISH_STATE.
    destruct Hst as [-> | [-> | [-> | ->]]]; reflexivity.
  - apply (DX_status_wrap s (set_status s st)); unfold set_status, set_wrap; dsred.
    all: first [exact X | exact Hw | exact Hf | reflexivity | (destruct s; reflexivity)].
  - apply (SV_strm c0 s); [reflexivity | exact V].
Qed.

Lemma DC_set_wrap_neg : forall c0 s w,
  DC c0 s -> - 2 <= w <= 2 -> ds_status s = FINISH_STATE ->
  DC c0 (set_wrap s w) /\ KV (set_wrap s w) = KV s /\ ds_strm (set_wrap s w) = ds_strm s.
Proof.
  intros c0 s w [[D X] V] Hw Hst. split; [| split; reflexivity].
  split; [split|].
  - destruct D; constructor; unfold set_wrap; dsred; try assumption.
  - pose proof (dx_fin _ X) as Hf.
    assert (Hw' : w < 0 -> ds_status s = FINISH_STATE) by (intros _; exact Hst).
    apply (DX_status_wrap s (set_wrap s w)); unfold set_status, set_wrap; dsred.
    all: first [exact X | exact Hw' | exact Hf | reflexivity | (destruct s; reflexivity)].
  - apply (SV_strm c0 s); [reflexivity | exact V].
Qed.

Lemma DC_set_adler : forall c0 s a, DC c0 s -> 0 <= a < 2 ^ 64 ->
  DC c0 (set_strm s (cset_adler (ds_strm s) a)) /\ KV (set_strm s (cset_adler (ds_strm s) a)) = KV s.
Proof.
  intros c0 s a [DDs V] Ha. split; [| reflexivity]. split; [apply DD_set_strm; exact DDs|].
  destruct V; constructor; unfold set_strm, cset_adler; dsred; cbn; assumption.
Qed.

Lemma put_byte_status : forall s b, ds_status (put_byte s b) = ds_status s. Proof. reflexivity. Qed.
Lemma put_byte_wrap : forall s b, ds_wrap (put_byte s b) = ds_wrap s. Proof. reflexivity. Qed.
Lemma put_byte_lookahead : forall s b, ds_lookahead (put_byte s b) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma putShortMSB_status : forall s b, ds_status (putShortMSB s b) = ds_status s. Proof. reflexivity. Qed.
Lemma putShortMSB_wrap : forall s b, ds_wrap (putShortMSB s b) = ds_wrap s. Proof. reflexivity. Qed.
Lemma putShortMSB_lookahead : forall s b, ds_lookahead (putShortMSB s b) = ds_lookahead s. Proof. reflexivity. Qed.

Definition PW (c0 : cstrm) (s : deflate_state) (n : Z) : Prop :=
  DC c0 s /\ ds_pending_out s = 0 /\ 0 <= ds_pending s <= n.

Lemma PW_put_byte : forall c0 s n b, PW c0 s n -> n + 1 <= 128 ->
  PW c0 (put_byte s b) (n + 1) /\ KV (put_byte s b) = KV s /\ ds_strm (put_byte s b) = ds_strm s.
Proof.
  intros c0 s n b (HDC & Hpo & Hp) Hn. pose proof HDC as [[D X] V]. pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  destruct (DC_put_byte c0 s b HDC ltac:(lia) ltac:(lia)) as (HDC' & E1 & E2 & E3 & E4 & E5).
  split; [| split; [exact E3 | exact E4]]. split; [exact HDC'|]. rewrite E1, E2. lia.
Qed.

Lemma PW_putShortMSB : forall c0 s n b, PW c0 s n -> n + 2 <= 128 ->
  PW c0 (putShortMSB s b) (n + 2) /\ KV (putShortMSB s b) = KV s /\ ds_strm (putShortMSB s b) = ds_strm s.
Proof.
  intros c0 s n b H Hn. unfold putShortMSB.
  destruct (PW_put_byte c0 s n (Z.shiftr b 8) H ltac:(lia)) as (H1 & K1 & S1).
  destruct (PW_put_byte c0 _ (n + 1) (Z.land b 255) H1 ltac:(lia)) as (H2 & K2 & S2).
  replace (n + 2) with (n + 1 + 1) by lia. split; [exact H2|]. rewrite K2, S2, K1, S1. split; reflexivity.
Qed.

Lemma PW_weaken : forall c0 s n m, PW c0 s n -> n <= m -> PW c0 s m.
Proof. intros c0 s n m (A & B & C) H. split; [exact A|]. split; [exact B | lia]. Qed.

Lemma PW_set_adler : forall c0 s n a, PW c0 s n -> 0 <= a < 2 ^ 64 ->
  PW c0 (set_strm s (cset_adler (ds_strm s) a)) n /\ KV (set_strm s (cset_adler (ds_strm s) a)) = KV s.
Proof.
  intros c0 s n a (A & B & C) Ha. destruct (DC_set_adler c0 s a A Ha) as [A' K]. split; [| exact K].
  split; [exact A'|]. unfold set_strm; dsred. split; [exact B | exact C].
Qed.

Lemma PW_set_status_busy : forall c0 s n, PW c0 s n -> ds_status s <> FINISH_STATE ->
  PW c0 (set_status s BUSY_STATE) n /\ KV (set_status s BUSY_STATE) = KV s.
Proof.
  intros c0 s n (A & B & C) Hst. pose proof A as [[D X] V].
  destruct (DC_set_status c0 s BUSY_STATE A ltac:(unfold BUSY_STATE; lia)
              ltac:(intros Hw; exfalso; exact (Hst (dx_wrapneg _ X Hw))) ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (A' & K & _).
  split; [| exact K]. split; [exact A'|]. unfold set_status; dsred. split; [exact B | exact C].
Qed.

Lemma adler32_init_range : 0 <= adler32_init < 2 ^ 64. Proof. unfold adler32_init. cbn. lia. Qed.
Lemma crc32_init_range : 0 <= crc32_init < 2 ^ 64. Proof. unfold crc32_init. cbn. lia. Qed.

Lemma zhdr_facts : forall c0 s, DC c0 s -> ds_pending s = 0 -> ds_status s = INIT_STATE ->
  let h := zhdr_st s in
  PW c0 h 6 /\ KV h = KV s /\ OUTLE s h /\ ds_status h = BUSY_STATE
  /\ cs_avail_in (ds_strm h) = cs_avail_in (ds_strm s) /\ ds_lookahead h = ds_lookahead s /\ ds_wrap h = ds_wrap s.
Proof.
  intros c0 s HDC Hp Hst h. subst h. pose proof HDC as [[D X] V].
  assert (P0 : PW c0 s 0) by (split; [exact HDC|]; split; [exact (dx_pout0 _ X Hp) | lia]).
  unfold zhdr_st. cbv zeta.
  match goal with |- context [putShortMSB s ?hd] => set (hdr := hd) end.
  destruct (PW_putShortMSB c0 s 0 hdr P0 ltac:(lia)) as (P1 & K1 & S1).
  set (s1 := putShortMSB s hdr) in *.
  assert (Hst1 : ds_status s1 = INIT_STATE) by (unfold s1; rewrite putShortMSB_status; exact Hst).
  set (s2 := if negb (ds_strstart s1 =? 0) then putShortMSB (putShortMSB s1 (wrap32 (Z.shiftr (cs_adler (ds_strm s1)) 16))) (Z.land (cs_adler (ds_strm s1)) 65535) else s1).
  assert (Hl1 : ds_lookahead s1 = ds_lookahead s /\ ds_wrap s1 = ds_wrap s) by (unfold s1; rewrite putShortMSB_lookahead, putShortMSB_wrap; split; reflexivity).
  assert (H2 : PW c0 s2 6 /\ KV s2 = KV s /\ ds_strm s2 = ds_strm s /\ ds_status s2 = INIT_STATE /\ ds_lookahead s2 = ds_lookahead s /\ ds_wrap s2 = ds_wrap s).
  { subst s2. destruct (negb (ds_strstart s1 =? 0)).
    - destruct (PW_putShortMSB c0 s1 2 (wrap32 (Z.shiftr (cs_adler (ds_strm s1)) 16)) P1 ltac:(lia)) as (P2 & K2 & S2).
      destruct (PW_putShortMSB c0 _ 4 (Z.land (cs_adler (ds_strm s1)) 65535) P2 ltac:(lia)) as (P3 & K3 & S3).
      split; [exact P3|]. rewrite K3, S3, K2, S2, K1, S1. split; [reflexivity|]. split; [reflexivity|].
      rewrite !putShortMSB_status, !putShortMSB_lookahead, !putShortMSB_wrap. split; [exact Hst1 | exact Hl1].
    - split; [apply (PW_weaken c0 s1 2 6 P1); lia|]. rewrite K1, S1. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hst1 | exact Hl1]. }
  clearbody s2. destruct H2 as (P2 & K2 & S2 & Hst2 & Hl2 & Hw2).
  destruct (PW_set_adler c0 s2 6 adler32_init P2 adler32_init_range) as (P3 & K3).
  destruct (PW_set_status_busy c0 _ 6 P3 ltac:(unfold set_strm; dsred; rewrite Hst2; unfold INIT_STATE, FINISH_STATE; lia)) as (P4 & K4).
  split; [exact P4|]. split; [rewrite K4, K3, K2; reflexivity|].
  split; [unfold OUTLE, set_status, set_strm, cset_adler; dsred; cbn [cs_out_rev]; rewrite S2; exists nil; reflexivity|].
  split; [reflexivity|].
  unfold set_status, set_strm, cset_adler; dsred. cbn [cs_avail_in]. rewrite S2. split; [reflexivity|]. split; [exact Hl2 | exact Hw2].
Qed.

Lemma gzhdr_facts : forall c0 s, DC c0 s -> ds_pending s = 0 -> ds_status s = GZIP_STATE ->
  let h := gzhdr_st s in
  PW c0 h 10 /\ KV h = KV s /\ OUTLE s h /\ ds_status h = BUSY_STATE
  /\ cs_avail_in (ds_strm h) = cs_avail_in (ds_strm s) /\ ds_lookahead h = ds_lookahead s /\ ds_wrap h = ds_wrap s.
Proof.
  intros c0 s HDC Hp Hst h. subst h. pose proof HDC as [[D X] V].
  assert (P0 : PW c0 s 0) by (split; [exact HDC|]; split; [exact (dx_pout0 _ X Hp) | lia]).
  unfold gzhdr_st. cbv zeta.
  destruct (PW_set_adler c0 s 0 crc32_init P0 crc32_init_range) as (Q0 & J0).
  set (t0 := set_strm s (cset_adler (ds_strm s) crc32_init)) in *.
  set (t1 := put_byte t0 31). set (t2 := put_byte t1 139). set (t3 := put_byte t2 8). set (t4 := put_byte t3 0).
  set (t5 := put_byte t4 0). set (t6 := put_byte t5 0). set (t7 := put_byte t6 0). set (t8 := put_byte t7 0).
  match goal with |- context [put_byte t8 ?x] => set (xflv := x) end.
  set (t9 := put_byte t8 xflv). set (t10 := put_byte t9 OS_CODE).
  destruct (PW_put_byte c0 t0 0 31 Q0 ltac:(lia)) as (Q1 & J1 & S1). fold t1 in Q1, J1, S1.
  destruct (PW_put_byte c0 t1 1 139 Q1 ltac:(lia)) as (Q2 & J2 & S2). fold t2 in Q2, J2, S2.
  destruct (PW_put_byte c0 t2 2 8 Q2 ltac:(lia)) as (Q3 & J3 & S3). fold t3 in Q3, J3, S3.
  destruct (PW_put_byte c0 t3 3 0 Q3 ltac:(lia)) as (Q4 & J4 & S4). fold t4 in Q4, J4, S4.
  destruct (PW_put_byte c0 t4 4 0 Q4 ltac:(lia)) as (Q5 & J5 & S5). fold t5 in Q5, J5, S5.
  destruct (PW_put_byte c0 t5 5 0 Q5 ltac:(lia)) as (Q6 & J6 & S6). fold t6 in Q6, J6, S6.
  destruct (PW_put_byte c0 t6 6 0 Q6 ltac:(lia)) as (Q7 & J7 & S7). fold t7 in Q7, J7, S7.
  destruct (PW_put_byte c0 t7 7 0 Q7 ltac:(lia)) as (Q8 & J8 & S8). fold t8 in Q8, J8, S8.
  destruct (PW_put_byte c0 t8 8 xflv Q8 ltac:(lia)) as (Q9 & J9 & S9). fold t9 in Q9, J9, S9.
  destruct (PW_put_byte c0 t9 9 OS_CODE Q9 ltac:(lia)) as (Q10 & J10 & S10). fold t10 in Q10, J10, S10.
  assert (St10 : ds_status t10 = GZIP_STATE /\ ds_lookahead t10 = ds_lookahead s /\ ds_wrap t10 = ds_wrap s).
  { unfold t10. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap. unfold t9. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap.
    unfold t8. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap. unfold t7. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap.
    unfold t6. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap. unfold t5. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap.
    unfold t4. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap. unfold t3. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap.
    unfold t2. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap. unfold t1. rewrite put_byte_status, put_byte_lookahead, put_byte_wrap.
    unfold t0. unfold set_strm; dsred. split; [exact Hst | split; reflexivity]. }
  destruct St10 as (St10 & Lk10 & Wr10).
  destruct (PW_set_status_busy c0 t10 10 Q10 ltac:(rewrite St10; unfold GZIP_STATE, FINISH_STATE; lia)) as (Q11 & J11).
  split; [exact Q11|].
  split; [rewrite J11, J10, J9, J8, J7, J6, J5, J4, J3, J2, J1, J0; reflexivity|].
  split; [unfold OUTLE; unfold set_status; dsred; rewrite S10, S9, S8, S7, S6, S5, S4, S3, S2, S1; unfold t0, set_strm, cset_adler; dsred; cbn [cs_out_rev]; exists nil; reflexivity|].
  split; [reflexivity|].
  unfold set_status; dsred. rewrite S10, S9, S8, S7, S6, S5, S4, S3, S2, S1. split; [unfold t0, set_strm, cset_adler; dsred; reflexivity|].
  split; [exact Lk10 | exact Wr10].
Qed.

Lemma trailer_facts : forall c0 s, DC c0 s -> ds_pending s = 0 ->
  let h := trailer_st s in
  PW c0 h 8 /\ KV h = KV s /\ OUTLE s h /\ ds_status h = ds_status s /\ ds_wrap h = ds_wrap s /\ ds_lookahead h = ds_lookahead s.
Proof.
  intros c0 s HDC Hp h. subst h. pose proof HDC as [[D X] V].
  assert (P0 : PW c0 s 0) by (split; [exact HDC|]; split; [exact (dx_pout0 _ X Hp) | lia]).
  unfold trailer_st. cbv zeta.
  destruct (ds_wrap s =? 2).
  - set (a := cs_adler (ds_strm s)). set (t := cs_total_in (ds_strm s)).
    set (t1 := put_byte s (Z.land a 255)). set (t2 := put_byte t1 (Z.land (Z.shiftr a 8) 255)).
    set (t3 := put_byte t2 (Z.land (Z.shiftr a 16) 255)). set (t4 := put_byte t3 (Z.land (Z.shiftr a 24) 255)).
    set (t5 := put_byte t4 (Z.land t 255)). set (t6 := put_byte t5 (Z.land (Z.shiftr t 8) 255)).
    set (t7 := put_byte t6 (Z.land (Z.shiftr t 16) 255)). set (t8 := put_byte t7 (Z.land (Z.shiftr t 24) 255)).
    destruct (PW_put_byte c0 s 0 (Z.land a 255) P0 ltac:(lia)) as (Q1 & J1 & S1). fold t1 in Q1, J1, S1.
    destruct (PW_put_byte c0 t1 1 (Z.land (Z.shiftr a 8) 255) Q1 ltac:(lia)) as (Q2 & J2 & S2). fold t2 in Q2, J2, S2.
    destruct (PW_put_byte c0 t2 2 (Z.land (Z.shiftr a 16) 255) Q2 ltac:(lia)) as (Q3 & J3 & S3). fold t3 in Q3, J3, S3.
    destruct (PW_put_byte c0 t3 3 (Z.land (Z.shiftr a 24) 255) Q3 ltac:(lia)) as (Q4 & J4 & S4). fold t4 in Q4, J4, S4.
    destruct (PW_put_byte c0 t4 4 (Z.land t 255) Q4 ltac:(lia)) as (Q5 & J5 & S5). fold t5 in Q5, J5, S5.
    destruct (PW_put_byte c0 t5 5 (Z.land (Z.shiftr t 8) 255) Q5 ltac:(lia)) as (Q6 & J6 & S6). fold t6 in Q6, J6, S6.
    destruct (PW_put_byte c0 t6 6 (Z.land (Z.shiftr t 16) 255) Q6 ltac:(lia)) as (Q7 & J7 & S7). fold t7 in Q7, J7, S7.
    destruct (PW_put_byte c0 t7 7 (Z.land (Z.shiftr t 24) 255) Q7 ltac:(lia)) as (Q8 & J8 & S8). fold t8 in Q8, J8, S8.
    split; [exact Q8|].
    split; [rewrite J8, J7, J6, J5, J4, J3, J2, J1; reflexivity|].
    split; [unfold OUTLE; rewrite S8, S7, S6, S5, S4, S3, S2, S1; exists nil; reflexivity|].
    unfold t8. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead. unfold t7. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead.
    unfold t6. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead. unfold t5. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead.
    unfold t4. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead. unfold t3. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead.
    unfold t2. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead. unfold t1. rewrite put_byte_status, put_byte_wrap, put_byte_lookahead.
    repeat split; reflexivity.
  - set (a := cs_adler (ds_strm s)).
    set (t1 := putShortMSB s (wrap32 (Z.shiftr a 16))). set (t2 := putShortMSB t1 (Z.land a 65535)).
    destruct (PW_putShortMSB c0 s 0 (wrap32 (Z.shiftr a 16)) P0 ltac:(lia)) as (Q1 & J1 & S1). fold t1 in Q1, J1, S1.
    destruct (PW_putShortMSB c0 t1 2 (Z.land a 65535) Q1 ltac:(lia)) as (Q2 & J2 & S2). fold t2 in Q2, J2, S2.
    split; [apply (PW_weaken _ _ _ 8 Q2); lia|].
    split; [rewrite J2, J1; reflexivity|].
    split; [unfold OUTLE; rewrite S2, S1; exists nil; reflexivity|].
    unfold t2. rewrite putShortMSB_status, putShortMSB_wrap, putShortMSB_lookahead.
    unfold t1. rewrite putShortMSB_status, putShortMSB_wrap, putShortMSB_lookahead. repeat split; reflexivity.
Qed.

Lemma DC_upd4 : forall c0 s A P B V,
  DC c0 s -> ds_pending_out s = 0 ->
  arr_len A = arr_len (ds_pending_buf s) ->
  (forall i, 0 <= i < ds_lit_bufsize s * 4 -> 0 <= arr_get A i < 256) ->
  (forall i, ds_lit_bufsize s <= i -> arr_get A i = arr_get (ds_pending_buf s) i) ->
  0 <= P <= ds_lit_bufsize s -> 0 <= V <= 7 -> 0 <= B < 2 ^ 16 ->
  DC c0 (upd4 s A P B V) /\ KV (upd4 s A P B V) = KV s /\ ds_strm (upd4 s A P B V) = ds_strm s.
Proof.
  intros c0 s A P B V [[D X] Vs] Hpo HlenA HbA HhiA HP HV HB. pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  split; [| split; reflexivity].
  split; [split|].
  - destruct D; constructor; unfold upd4; dsred; try assumption; try lia.
  - apply (DX_core2_same s); [reflexivity | | | | exact X]; unfold upd4; dsred.
    + intros i Hi. unfold sym_buf_get; dsred. apply HhiA. lia.
    + intros _. exact Hpo.
    + lia.
  - apply (SV_strm c0 s); [reflexivity | exact Vs].
Qed.

Lemma arr_get_set_other' : forall (a : arr) i j v, i <> j -> arr_get (arr_set a i v) j = arr_get a j.
Proof. intros a i j v H. rewrite arr_get_set. destruct (Z.eqb_spec i j); [lia|]. cbn [andb]. reflexivity. Qed.

Local Ltac bytes_tac Hbb :=
  intros i Hi; rewrite !arr_get_set;
  repeat (destruct (_ && _); [apply wrap8_range|]); apply Hbb; exact Hi.

Lemma tr_align_facts : forall c0 s, DC c0 s -> ds_pending s = 0 ->
  let h := tr_align s in
  DC c0 h /\ KV h = KV s /\ ds_strm h = ds_strm s /\ 0 <= ds_pending h <= 3 /\ ds_pending_out h = 0 /\ dx_core2 h = dx_core2 s.
Proof.
  intros c0 s HDC Hp h. subst h. pose proof HDC as [[D X] V]. pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  pose proof (df_bi _ D) as [Hbv Hbb]. pose proof (dx_biv _ X) as Hbv7. pose proof (dx_pout0 _ X Hp) as Hpo.
  pose proof (df_bb _ D) as Hbytes. pose proof (df_bl _ D) as Hbl.
  pose proof (sb_nb_range s 2) as Hnb.
  assert (Hnb8 : 0 <= Z.shiftr (sb_nb s 2) 8 < 2 ^ 16).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  destruct (Z_lt_le_dec (ds_bi_valid s) 6) as [C1|C1]; [| destruct (Z.eq_dec (ds_bi_valid s) 6) as [C2|C2]].
  - rewrite (tr_align_eq1 s Hbb) by lia.
    destruct (DC_upd4 c0 s (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (sb_nb s 2))) (ds_pending s + 1) (Z.shiftr (sb_nb s 2) 8) (ds_bi_valid s + 2)
                HDC Hpo ltac:(rewrite arr_len_set; reflexivity) ltac:(bytes_tac Hbytes)
                ltac:(intros i Hi; apply arr_get_set_other'; lia) ltac:(lia) ltac:(lia) Hnb8) as (A1 & A2 & A3).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. unfold upd4; dsred. repeat split; try lia; reflexivity.
  - rewrite (tr_align_eq2 s Hbb C2).
    destruct (DC_upd4 c0 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                (ds_pending s + 1 + 1) 0 0
                HDC Hpo ltac:(rewrite !arr_len_set; reflexivity) ltac:(bytes_tac Hbytes)
                ltac:(intros i Hi; rewrite !arr_get_set_other' by lia; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2 & A3).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. unfold upd4; dsred. repeat split; try lia; reflexivity.
  - rewrite (tr_align_eq3 s Hbb) by lia.
    destruct (DC_upd4 c0 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                (ds_pending s + 1 + 1) 0 (ds_bi_valid s - 6)
                HDC Hpo ltac:(rewrite !arr_len_set; reflexivity) ltac:(bytes_tac Hbytes)
                ltac:(intros i Hi; rewrite !arr_get_set_other' by lia; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2 & A3).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. unfold upd4; dsred. repeat split; try lia; reflexivity.
Qed.

Lemma tsb0_facts : forall c0 s, DC c0 s -> ds_pending s = 0 ->
  let h := tr_stored_block s None 0 0 in
  DC c0 h /\ KV h = KV s /\ ds_strm h = ds_strm s /\ 0 <= ds_pending h <= 7 /\ ds_pending_out h = 0 /\ dx_core2 h = dx_core2 s
  /\ ds_bi_valid h = 0.
Proof.
  intros c0 s HDC Hp h. subst h. pose proof HDC as [[D X] V]. pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  pose proof (df_bi _ D) as [Hbv Hbb]. pose proof (dx_pout0 _ X Hp) as Hpo.
  pose proof (df_bb _ D) as Hbytes.
  rewrite (tr_stored_block_eq s None 0 0 Hbv Hbb). unfold tsb_tail. cbn [negb Z.eqb].
  pose proof (tsb_hP_range s) as HP.
  assert (HA : forall i, ds_pending s + 3 <= i -> arr_get (tsb_hA s 0) i = arr_get (ds_pending_buf s) i).
  { intros i Hi. unfold tsb_hA. destruct (_ <=? 5); [| destruct (_ <=? 13)]; rewrite !arr_get_set_other' by lia; reflexivity. }
  assert (HAb : forall i, 0 <= i < ds_lit_bufsize s * 4 -> 0 <= arr_get (tsb_hA s 0) i < 256).
  { unfold tsb_hA. destruct (_ <=? 5); [| destruct (_ <=? 13)]; bytes_tac Hbytes. }
  destruct (DC_upd4 c0 s (tsb_lenA (tsb_hA s 0) (tsb_hP s) 0) (tsb_hP s + 1 + 1 + 1 + 1 + 0) 0 0 HDC Hpo
              ltac:(unfold tsb_lenA; rewrite !arr_len_set; apply tsb_hA_len)
              ltac:(unfold tsb_lenA; bytes_tac HAb)
              ltac:(intros i Hi; unfold tsb_lenA; rewrite !arr_get_set_other' by lia; apply HA; lia)
              ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2 & A3).
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. unfold upd4; dsred. repeat split; try lia; reflexivity.
Qed.

Lemma clear_hash_eq : forall s,
  clear_hash s = set_head s (arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0).
Proof. intros s. unfold clear_hash. dsred. reflexivity. Qed.

Lemma DC_clear_hash : forall c0 s, DC c0 s ->
  DC c0 (clear_hash s) /\ KV (clear_hash s) = KV s /\ ds_strm (clear_hash s) = ds_strm s
  /\ (forall h, 0 <= h < ds_hash_size s -> arr_get (ds_head (clear_hash s)) h = 0)
  /\ ds_pending (clear_hash s) = ds_pending s /\ ds_pending_out (clear_hash s) = ds_pending_out s
  /\ ds_lookahead (clear_hash s) = ds_lookahead s /\ ds_bi_valid (clear_hash s) = ds_bi_valid s
  /\ ds_match_available (clear_hash s) = ds_match_available s.
Proof.
  intros c0 s [[D X] V]. pose proof (dwf_sizes s D) as (_ & Sh & _). pose proof (df_hl _ D) as Hhl.
  assert (H0 : forall h, 0 <= h < ds_hash_size s -> arr_get (ds_head (clear_hash s)) h = 0).
  { intros h Hh. rewrite clear_hash_eq. dsred. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, Hhl.
    destruct (Z_lt_le_dec h (ds_hash_size s - 1)).
    - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with true
        by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
    - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with false
        by (symmetry; apply andb_false_iff; left; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      replace h with (ds_hash_size s - 1) by lia. rewrite arr_get_set_same by (rewrite Hhl; lia). reflexivity. }
  rewrite clear_hash_eq in H0 |- *. unfold set_head in H0. cbn [ds_head] in H0. dsred.
  split; [| repeat split; reflexivity || (intros; apply H0; assumption)].
  split; [split|].
  - destruct D; constructor; dsred; try assumption.
    + rewrite arr_len_fill, arr_len_set. assumption.
    + intros i Hi. rewrite (H0 i Hi). lia.
  - destruct X; constructor; dsred; try assumption.
    intros Hm. apply CHAIN_heads0. dsred. exact H0.
  - apply (SV_strm c0 s); [reflexivity | exact V].
Qed.

Lemma DC_reset0 : forall c0 s, DC c0 s -> ds_lookahead s = 0 -> ds_match_available s = 0 ->
  (forall h, 0 <= h < ds_hash_size s -> arr_get (ds_head s) h = 0) ->
  let s' := set_insert (set_block_start (set_strstart s 0) 0) 0 in
  DC c0 s' /\ KV s' = KV s /\ ds_strm s' = ds_strm s /\ ds_pending s' = ds_pending s /\ ds_pending_out s' = ds_pending_out s
  /\ ds_lookahead s' = 0 /\ ds_bi_valid s' = ds_bi_valid s.
Proof.
  intros c0 s [[D X] V] Hl Hma0 H0 s'. subst s'.
  split; [| dsred; repeat split; try reflexivity; exact Hl].
  split; [split|].
  - destruct D; constructor; dsred; try assumption; try lia.
  - pose proof (dx_nsym _ X) as Xns. pose proof (dx_ma _ X) as Xma. pose proof (dwf_sizes s D) as (Sw & _).

    destruct X as [Xcfg Xinsh Xins Xml Xpl Xma' Xpm Xmatches Xhw Xfast Xnotslow Xslow Xst0 Xwrapneg Xfin Xsn Xnsym Xsyms Xhist Xopt
                   Xstat Xext Xtfc Xtdl Xdepth Xblc Xchain Xpout0 Xbiv];
      constructor; unfold dmode, nsym in *; dsred; try assumption;
      [ first [ solve [ clear - Sw; lia ] | lia ]
      | first [ solve [ clear - Xslow Hl Hma0; lia ] | lia ]
      | first [ solve [ clear - Xst0 Hl; lia ] | lia ]
      | first [ solve [ clear - Xns Xma; lia ] | lia ]
      | intros Hm; apply CHAIN_heads0; dsred; exact H0 ].
  - apply (SV_strm c0 s); [reflexivity | exact V].
Qed.

Lemma bdone_facts : forall c0 s flush, DC c0 s -> ds_pending s = 0 -> ds_match_available s = 0 ->
  let h := bdone_st s flush in
  DC c0 h /\ KV h = KV s /\ ds_strm h = ds_strm s /\ 0 <= ds_pending h <= 7 /\ ds_pending_out h = 0
  /\ (flush = Z_PARTIAL_FLUSH -> ds_pending (tr_align s) <= ds_lit_bufsize s * 4)
  /\ (flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> ds_pending (tr_stored_block s None 0 0) <= ds_lit_bufsize s * 4).
Proof.
  intros c0 s flush HDC Hp Hma0 h. subst h. pose proof HDC as [[D X] V]. pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  pose proof (dx_pout0 _ X Hp) as Hpo.
  destruct (tr_align_facts c0 s HDC Hp) as (A1 & A2 & A3 & A4 & A5 & A6).
  destruct (tsb0_facts c0 s HDC Hp) as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  assert (R1 : flush = Z_PARTIAL_FLUSH -> ds_pending (tr_align s) <= ds_lit_bufsize s * 4) by (intros; lia).
  assert (R2 : flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> ds_pending (tr_stored_block s None 0 0) <= ds_lit_bufsize s * 4) by (intros; lia).
  unfold bdone_st.
  destruct (Z.eqb_spec flush Z_PARTIAL_FLUSH) as [Ef|Ef].
  { split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [lia|]. split; [exact A5|]. split; [exact R1 | exact R2]. }
  destruct (negb (flush =? Z_BLOCK)) eqn:Eb.
  2:{ split; [exact HDC|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [exact Hpo|]. split; [exact R1 | exact R2]. }
  set (t := tr_stored_block s None 0 0) in *.
  destruct (flush =? Z_FULL_FLUSH).
  2:{ split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|]. split; [exact R1 | exact R2]. }
  destruct (DC_clear_hash c0 t B1) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9).
  destruct (Z.eqb_spec (ds_lookahead (clear_hash t)) 0) as [El|El].
  - pose proof (KV_fields t (clear_hash t) C2) as (_ & Eh & _).
    pose proof (dx_core2_fields _ _ B6) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ema & _).
    destruct (DC_reset0 c0 (clear_hash t) C1 El ltac:(rewrite C9, Ema; exact Hma0) ltac:(rewrite Eh; exact C4)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
    split; [exact E1|]. split; [rewrite E2, C2; exact B2|]. split; [rewrite E3, C3; exact B3|].
    split; [rewrite E4, C5; exact B4|]. split; [rewrite E5, C6; exact B5|]. split; [exact R1 | exact R2].
  - split; [exact C1|]. split; [rewrite C2; exact B2|]. split; [rewrite C3; exact B3|].
    split; [rewrite C5; exact B4|]. split; [rewrite C6; exact B5|]. split; [exact R1 | exact R2].
Qed.
