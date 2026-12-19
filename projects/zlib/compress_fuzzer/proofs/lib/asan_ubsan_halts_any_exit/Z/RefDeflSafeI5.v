(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeI5.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflateDictM.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeW.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeFBT.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeLW.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeLW0.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeI5 () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI12DDI47Corelib4Init5Logic3and00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflateRel3dwf00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeI12DX00C47Corelib4Init9Datatypes3fstI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface4ZRet00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?RefDeflateDictM6sd_finC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflateRel7df_wrapC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z03K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_wrapK47Corelib7Numbers7BinNums1Z02C47Corelib4Init5Logic8eq_ind_rI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel6wf_wsrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?RefDeflateDictM3SDKC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z?RefDeflateDictM5sdputC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_wrapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateCset_match_availableC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState@set_match_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_prev_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=set_lookaheadC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_strstartC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_lookaheadK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9MIN_MATCHC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cset_inputC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cset_next_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=cset_avail_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8cs_inputI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z7DeflateAdeflateStateCheckK47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic3notI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5ZProg3blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_window_blkK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_prev_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_head_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateBds_pending_buf_blkK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_bitsC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_maskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_window_sizeC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_maskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_hash_shiftC56Stdlib6ZArith6BinInt1Z3divC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateCds_pending_buf_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9TreeModel9tree_lensC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_gzheadC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_methodC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface:Z_DEFLATEDC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7Z_FIXEDC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_ins_hC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_statusC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_last_flushC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel5fw_wf00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_total_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8cs_adlerK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflateRel3dwf01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_gzindexC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_match_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_prev_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateBds_match_availableC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_prev_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateCds_max_chain_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateAds_max_lazy_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_good_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_nice_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_l_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_d_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_bl_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bl_countC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_maxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_depthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_self_blkC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:zret_of_csC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface4Z_OK".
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
    ltac2:(KReplay.run1 (kr_t_RefDeflSafeI5 ()) [] "p%1p%2p%3p%4p%5p'2p'3p,3HDDg0000p,1sO1g001IS10g001dS11p,1sO1g003@S12p,1sO1Q11g004[S13g0058S14g006]S15g0083p,4wrapp,5savedp,1TO3O3O1S16f0Q11p,1sO1Q12p,1sO1g009Rp,1sf1O2Q10g00;0S17g00;Lg00;jS18g00<OS19O1O1S1:g00=4S1;p,1sO1O2Q17Q1;p,1sO1g00>QS1<Q18Q19O1O1S1=O2O2S1>g00>oS1?g00?MS1@Q1;p,1sO1Q1@Q10Q17Q1:f0O2Q17f0Q1=O2O2i201zpB0120f0p,4wrapp,5HwrapO6Q10Q17Q1:p,4wrapO2Q17p,4wrapQ1=O2O2g00?kg00AGS1Ap,1sO1g00BfS1Bp,1sO1p,1Tp,2HWO4Q10Q17Q1<Q18Q18Q18Q18Q18Q18Q18Q18Q18Q19O1O1S1CO1O1S1DO1S1EO1S1FO1O1S1GO1S1HO1Q1Ap,1sO1O2S1IQ17Q1Ap,1sO1Q1<Q18Q18Q18Q18Q18Q18Q1HO1O1O1O1O1O1S1JO1S1KO2O2S1Lp,2Hkg00DHp,1sp,1TO2Q1?Q14g00Edp,1sp,1TO2S1MQ14Q11g00GBS1Ng00H`S1Og00J>S1Pg00KgS1Qg00MMS1Rg00O2S1Sg00PUS1Tg00R5S1Ug00SZS1Vf0g00U<S1Wg00UYS1Xf0O1g00W:S1Yf0O1O2O2S1ZQ1XQ1ZO1O2S1[Q1YQ1[O1O2g00X\S1\O2g00Y:S1]g00YWS1^Q1<Q19O1O2S1_O2Q1_O2Q1\O2S1`g00[6S1ag00\VS1bg00^8S1cg00_[S1dQ1`O1g00a8S1ep,5savedO1O2g00bYS1fp,5savedO1O2g00d9S1gp,5savedO1O2O2p,4wrapO2O1i211TpB0121Q11p,1sQ11Q1NQ1OQ1PQ1QQ1RQ1SQ1TQ1UQ1VQ1MQ1WQ1XQ1MO1Q1YQ1MO1O2O2S1hQ1XQ1hO1O2S1iQ1YQ1iO1O2Q1\O2Q1_O2Q1_O2Q1\O2S1jQ1aQ1bQ1cQ1dQ1jO1Q1ep,5savedO1O2Q1fp,5savedO1O2Q1gp,5savedO1O2O2p,4wrapO2S1kO1S1lf5g00eWS1mg00f1S1ng00fQS1op,1sO1g00h3S1pO3g00hSS1qQ1mg00hlS1rg00iNS1sO1g00j`S1tp,1sO1g00lCS1uQ1sO1O3O1Q1qQ1mQ1rQ1sO1g00leS1vp,1sO1Q1uQ1sO1O3O1Q1qQ1mQ1rQ1sO1g00nFS1wp,1sO1Q1uQ1sO1O3O1Q1qQ1mQ1rQ1sO1g00ogS1xp,1sO1Q1uQ1sO1O3O1Q10Q17Q1<g011OS1yQ1CO1O1S1zg0124S1{p,1sO1O2Q17Q1{p,1sO1Q1<Q1yQ1yQ1yQ19O1O1S1|O1S1}O1S1~O2S20O2Q1mQ1@Q1Ap,1sO1g013SS21Q1=Q1{p,1sO1O2S22O3Q1mQ1@g0140S23p,1sO1Q1]Q1Ap,1sO1Q1<Q19O1O2S24O3Q1mQ1@g015OS25p,1sO1g0173S26Q1=Q1Ap,1sO1O2S27O3Q10Q17Q1<Q18Q18Q1yQ19O1O1S28O1O1S29g017PS2:p,1sO1O2Q17Q2:p,1sO1Q1<Q1DO1S2;O2S2<O2Q1mQ1@Q1Bp,1sO1Q21Q1=Q2:p,1sO1O2S2=O3Q1mQ1@g0192S2>p,1sO1Q1]Q1Bp,1sO1Q1<Q19O1O2S2?O3Q1mQ1@g01:TS2@p,1sO1g01<7S2AQ1]Q1WQ2:p,1sO1Q1^O2Q1<Q19O1O2S2BQ1^O2S2CO3Q1mQ1@g01<TS2Dp,1sO1Q21Q1=Q1]Q2:p,1sO1Q1<Q19O1O2S2EO2S2FO3Q1mQ1@g01>8S2Gp,1sO1Q26Q2Dp,1sO1Q1<Q1CO1S2HO2S2IO3Q1mQ1@g01?aS2Jp,1sO1Q26Q1]Q2Dp,1sO1Q1<Q19O1O2Q1<Q1yQ19O1O1S2KO2O3Q1mQ1@g01AAS2LQ1@g01BXS2Mp,1sO1O2Q27O3Q1mQ1@Q2LQ1@g01D7S2Np,1sO1O2Q1Ap,1sO1O3Q1mQ1@Q2LQ1@g01ETS2Op,1sO1O2Q1Bp,1sO1O3Q1mQ1@Q2LQ1@g01G1S2Pp,1sO1O2Q2IO3g01HUS2Qp,1sO1Q1mQ1@g01J1S2Rp,1sO1Q1\O3Q1mQ1@g01KPS2Sp,1sO1g01LoS2TO3Q10Q17Q1\g01NIS2Up,1sO1O2Q17Q2Up,1sO1Q1zO2O2Q10Q17Q1\g01OgS2Vp,1sO1O2Q17Q2Vp,1sO1g01QHS2WO2O2Q1>Q10Q17Q1\Q1Xp,1sO1O2g01R_S2XQ1Xp,1sO1Q21Q1=Q1<Q1EO1S2YO2S2ZO2O2Q10Q17Q1\g01S;S2[p,1sO1O2Q17Q2[p,1sO1Q1Xp,1sO1O2O2Q17Q1\Q1Yp,1sO1O2Q17Q1WQ1Xp,1sO1Q1Yp,1sO1O2Q27O2Q10Q17Q1\g01TZS2\p,1sO1O2Q2XQ2\p,1sO1Q2ZO2O2Q10Q17Q1\g01V>S2]p,1sO1O2Q2XQ2]p,1sO1Q2ZO2O2Q10Q17Q1\g01W\S2^p,1sO1O2Q2XQ2^p,1sO1Q21Q1=Q1<Q1FO1S2_O2S2`O2O2Q1@Q10Q17Q1\f0O2S2aQ2Xf0Q27O2O2S2bQ10Q17Q1\g01Y?S2cQ1@Q2Mp,1sO1f1O3S2dO2Q2XQ2dQ1<Q1GO1S2eO2O2pB1000i221ipB1122Q1@Q10Q2aQ2Xf0Q1Ap,1sO1O2O2S2fQ10Q17Q1\Q2cQ1@Q2Np,1sO1f1O3S2gO2Q2XQ2gQ1<Q18Q1JO1O1S2hO2O2pB1000pB1122Q1@Q10Q2aQ2Xf0Q1Bp,1sO1O2O2S2iQ10Q17Q1\Q2cQ1@Q2Op,1sO1f1O3S2jO2Q2XQ2jQ2hO2O2pB1000pB1122Q1@Q10Q2aQ2Xf0Q2IO2O2Q10Q17Q1\Q2cQ1@Q2Pp,1sO1f1O3S2kO2Q2XQ2kQ2eO2O2pB1000pB1122g01ZVS2lQ1mQ1@g01[0S2mp,1sO1Q1<Q18Q1yQ18Q1yQ18Q19O1O1S2nO1S2oO1O1O1S2pO3Q2lQ1mQ1@Q2mp,1sO1Q1<Q1yQ18Q18Q1|O1O1S2qO1O1S2rO3Q2lQ1mQ1@Q2mp,1sO1Q1<Q1yQ18Q2qO1O1O1S2sO3Q1mQ1@Q2mp,1sO1Q1<Q18Q1yQ18Q1yQ1yQ18Q2oO1O1O1O1O1O1O1S2tO3O2O2O2Q10Q17Q1:g01\OS2up,1sO1O2Q17Q2up,1sO1Q1<Q2nO1S2vO2O2Q10Q17Q1\g01^2S2wp,1sO1O2Q10Q17Q1\g01_VS2xp,1sO1O2Q17Q1WQ2wp,1sO1Q2xp,1sO1O2Q2IO2O2O2Q10Q10Q17Q1\g01a6S2yp,1sO1O2Q17Q2yp,1sO1Q2;O2O2Q10Q17Q1\g01bWS2zp,1sO1O2Q2XQ2zp,1sO1Q21Q1=Q2;O2S2{O2O2O2p,2HWg01d6S2|Q1Ap,1sO1Q1Bp,1sO1p,1TO3Q2|Q1Ap,1sO1Q1Bp,1sO1p,1TQ1lf0Q1mQ1@Q1Ap,1TO1Q1Ap,1sO1O3Q1LQ1mQ1@Q2LQ1@Q2Mp,1TO1O2Q27O3Q1mQ1@Q25p,1TO1Q27O3Q1mQ1@Q2LQ1@Q2Np,1TO1O2Q1Ap,1sO1O3Q1mQ1@Q23p,1TO1Q24O3Q1mQ1@Q1Bp,1TO1Q1Bp,1sO1O3Q10Q17Q1<Q19O1Q1Bp,1sO1O2Q17Q1Bp,1sO1Q2hO2O2Q1mQ1@Q2LQ1@Q2Op,1TO1O2Q1Bp,1sO1O3Q1mQ1@Q2>p,1TO1Q2?O3Q10Q17Q1\Q2@p,1TO1O2Q2XQ2@p,1TO1Q2YO2O2Q10Q17Q1\Q2[p,1TO1O2Q17Q2[p,1TO1Q1Xp,1TO1O2O2Q17Q1\Q1Yp,1TO1O2S2}Q17Q1WQ1Xp,1TO1Q1Yp,1TO1O2S2~Q27O2Q10Q17Q1\Q2\p,1TO1O2Q2XQ2\p,1TO1Q2ZO2O2Q10Q17Q1\Q2]p,1TO1O2Q2XQ2]p,1TO1Q2ZO2O2Q10Q17Q1\Q2^p,1TO1O2Q2XQ2^p,1TO1Q2`O2O2Q17Q1\Q1fQ1dp,1TO1O1S30O2Q10Q17Q1\Q1eQ1dp,1TO1O1S31O2Q2XQ31Q2ZO2O2Q17Q1WQ30Q31O2Q2LQ1@Q1gQ1dp,1TO1O1S32O2S33O2Q10Q17Q1\g01eSQ1dp,1TO1O1S34O2Q2XQ34Q2`O2O2Q10Q17Q1\Q1;p,1TO1O2S35Q17Q1;p,1TO1Q1=O2O2Q1mQ1@Q1;p,1TO1Q1<Q19O1O3Q10Q17Q1\g01g4Q1dp,1TO1O1S36O2Q2XQ36Q2`O2O2S37pB1000Q1mQ1@Q1;p,1TO1Q1=O3Q37pB1000Q1@Q2bQ10Q17Q1\Q2cQ1@Q2Mp,1TO1f1O3S38O2Q2XQ38Q2eO2O2pB1000pB1122Q1@Q2fQ10Q17Q1\Q2cQ1@Q2Np,1TO1f1O3S39O2Q2XQ39Q2hO2O2pB1000pB1122Q1@Q2iQ10Q17Q1\Q2cQ1@Q2Op,1TO1f1O3S3:O2Q2XQ3:Q2hO2O2pB1000pB1122Q1@Q10Q2aQ2Xf0Q33O2O2Q10Q17Q1\Q2cQ1@Q32f1O3S3;O2Q2XQ3;Q2eO2O2pB1000pB1122g01hRQ1kp+01RQ1mQ1nQ1oQ1NQ1OQ1PQ1QQ1RQ1SQ1TQ1UQ1Vg01inQ2mp,1sO1Q2Pp,1sO1Q2Gp,1sO1Q2wp,1sO1Q2xp,1sO1Q1;p,1TO1Q2Rp,1sO1g01kSp,1sO1Q2Sp,1sO1Q2up,1sO1Q1Ap,1sO1Q1{p,1sO1Q23p,1sO1Q2Mp,1TO1Q25p,1sO1Q2Np,1TO1Q2Op,1TO1Q2]p,1TO1Q1Bp,1sO1Q2:p,1sO1Q2>p,1sO1Q2@p,1sO1g01m3p,1TO1g01nWp,1TO1g020<p,1sO1g021_p,1TO1Q1Xp,1TO1Q2\p,1TO1Q1Yp,1TO1g023Gp,1TO1g024kp,1sO1g026Tp,1sO1Q2Up,1sO1Q2Vp,1sO1g028;p,1sO1g029^p,1sO1g02;Ap,1sO1g02<fp,1sO1g02>Kp,1sO1g02@0p,1sO1g02AUp,1sO1g02C8p,1sO1g02D[p,1sO1g02F>p,1sO1g02Gap,1sO1g02IEp,1sO1g02Jfp,1sO1g02LCp,1sO1g02Mdp,1sO1g02OEp,1sO1Q2Dp,1sO1g02Pcp,1sO1Q2Jp,1sO1g02RDp,1sO1g02Sdp,1sO1g02UGp,1sO1Q2[p,1TO1Q2zp,1sO1Q2yp,1sO1Q2^p,1TO1g02Vgp,1sO1Q1tp,1sO1Q1vp,1sO1Q1wp,1sO1Q1xp,1sO1Q1dp,1TO1OrS3<Q1WQ1XQ3<O1Q1YQ3<O1O2O2S3=Q1XQ3=O1O2S3>Q1YQ3>O1O2Q1\O2Q1_O2Q1_O2Q1\O2S3?Q1aQ1bQ1cQ1dQ3?O1Q1ep,5savedO1O2Q1fp,5savedO1O2Q1gp,5savedO1O2O2p,4wrapO2S3@O1Q1pO3eQ1mQ1nQ1oQ1kO1Q1pO3ep+01QQ1qQ1mQ1rQ1sO1Q1tQ3@O1Q1uQ1sO1O3O1eQ1qQ1mQ1rQ1sO1Q1tQ1kO1Q1uQ1sO1O3O1ep+01PQ1qQ1mQ1rQ1sO1Q1vQ3@O1Q1uQ1sO1O3O1eQ1qQ1mQ1rQ1sO1Q1vQ1kO1Q1uQ1sO1O3O1ep+01OQ1qQ1mQ1rQ1sO1Q1wQ3@O1Q1uQ1sO1O3O1eQ1qQ1mQ1rQ1sO1Q1wQ1kO1Q1uQ1sO1O3O1ep+01NQ1qQ1mQ1rQ1sO1Q1xQ3@O1Q1uQ1sO1O3O1eQ1qQ1mQ1rQ1sO1Q1xQ1kO1Q1uQ1sO1O3O1ep+01MQ10Q17Q1zQ1{Q3@O1S3AO2Q17Q3AQ1~O2O2eQ10Q17Q1zQ1{Q1kO1S3BO2Q17Q3BQ1~O2O2ep+01LQ1mQ1@Q1AQ3@O1S3CQ21Q1=Q3AO2O3eQ1mQ1@Q1AQ1kO1S3DQ21Q1=Q3BO2O3ep+01KQ1mQ1@Q23Q3@O1Q1]Q3CQ1<Q19O1O2O3eQ1mQ1@Q23Q1kO1Q1]Q3DQ1<Q19O1O2O3ep+01JQ1mQ1@Q25Q3@O1Q26Q1=Q3CO2S3EO3eQ1mQ1@Q25Q1kO1Q26Q1=Q3DO2S3FO3ep+01IQ10Q17Q29Q2:Q3@O1S3GO2Q17Q3GQ2;O2O2eQ10Q17Q29Q2:Q1kO1S3HO2Q17Q3HQ2;O2O2ep+01HQ1mQ1@Q1BQ3@O1S3IQ21Q1=Q3GO2O3eQ1mQ1@Q1BQ1kO1S3JQ21Q1=Q3HO2O3ep+01GQ1mQ1@Q2>Q3@O1Q1]Q3IQ1<Q19O1O2O3eQ1mQ1@Q2>Q1kO1Q1]Q3JQ1<Q19O1O2O3ep+01FQ1mQ1@Q2@Q3@O1Q2AQ1]Q1WQ3GQ1^O2Q1<Q19O1O2Q1^O2O3eQ1mQ1@Q2@Q1kO1Q2AQ1]Q1WQ3HQ1^O2Q1<Q19O1O2Q1^O2O3ep+01EQ1mQ1@Q2DQ3@O1S3KQ21Q1=Q1]Q3GQ1<Q19O1O2O2O3eQ1mQ1@Q2DQ1kO1S3LQ21Q1=Q1]Q3HQ1<Q19O1O2O2O3ep+01DQ1mQ1@Q2GQ3@O1Q26Q3KQ2HO2S3MO3eQ1mQ1@Q2GQ1kO1Q26Q3LQ2HO2S3NO3ep+01CQ1mQ1@Q2JQ3@O1Q26Q1]Q3KQ1<Q19O1O2Q2KO2O3eQ1mQ1@Q2JQ1kO1Q26Q1]Q3LQ1<Q19O1O2Q2KO2O3efIQ1mQ1@Q2LQ1@Q2MQ3@O1S3OO2Q3EO3eQ1mQ1@Q2LQ1@Q2MQ1kO1S3PO2Q3FO3efGQ1mQ1@Q2LQ1@Q2NQ3@O1S3QO2Q3CO3eQ1mQ1@Q2LQ1@Q2NQ1kO1S3RO2Q3DO3efCQ1mQ1@Q2LQ1@Q2OQ3@O1S3SO2Q3IO3eQ1mQ1@Q2LQ1@Q2OQ1kO1S3TO2Q3JO3ef~Q1mQ1@Q2LQ1@Q2PQ3@O1S3UO2Q3MO3eQ1mQ1@Q2LQ1@Q2PQ1kO1S3VO2Q3NO3ef}Q2QQ3@O1eQ2QQ1kO1ef|Q1mQ1@Q2RQ3@O1Q1\O3eQ1mQ1@Q2RQ1kO1Q1\O3ef{Q1mQ1@Q2SQ3@O1Q2TO3eQ1mQ1@Q2SQ1kO1Q2TO3efzQ10Q17Q1\Q2UQ3@O1S3WO2Q17Q3WQ1zO2O2eQ10Q17Q1\Q2UQ1kO1S3XO2Q17Q3XQ1zO2O2efyQ10Q17Q1\Q2VQ3@O1S3YO2Q17Q3YQ2WO2O2eQ10Q17Q1\Q2VQ1kO1S3ZO2Q17Q3ZQ2WO2O2ep+02>Q10Q17Q1:Q1;Q3@O1S3[O2Q17Q3[Q1=O2O2eQ10Q17Q1:Q1;Q1kO1S3\O2Q17Q3\Q1=O2O2eg02XHS3]Q1=Q1{p,1sO1O2S3^Q2XQ1\Q1=O2S3_Q17Q1\Q1{p,1sO1O2Q2XQ1\Q22O2pB1000pB1000S3`Q17Q1\Q1=O2S3ag02Y0S3bg02YLS3cQ1=Q1{p,1sO1f1O3pB0000i232HapB0123S3dQ3aQ3bQ17Q1\Q22O2pB1000pB1123S3eQ3]Q1=Q2YO2S3fQ3_Q17Q1\Q2YO2Q2XQ1\Q2ZO2pB1000pB1000S3gQ3aQ3bQ3cQ1=Q2Yf1O3pB0000pB0123S3hQ3aQ3bQ17Q1\Q2ZO2pB1000pB1123S3iQ3]Q1=Q2_O2S3jQ3_Q17Q1\Q2_O2Q2XQ1\Q2`O2pB1000pB1000S3kQ3aQ3bQ3cQ1=Q2_f1O3pB0000pB0123S3lQ3aQ3bQ17Q1\Q2`O2pB1000pB1123S3mQ3]Q1=Q2;O2S3nQ3_Q17Q1\Q2;O2Q2XQ1\Q2{O2pB1000pB1000S3oQ3aQ3bQ3cQ1=Q2;f1O3pB0000pB0123S3pQ3aQ3bQ17Q1\Q2{O2pB1000pB1123S3qQ3]Q1=Q2EO2S3rQ3_Q17Q1\Q2EO2Q2XQ1\Q2FO2pB1000pB1000S3sQ3aQ3bQ3cQ1=Q2Ef1O3pB0000pB0123S3tQ3aQ3bQ17Q1\Q2FO2pB1000pB1123S3ug02Z0Q2BQ1^O2S3vQ17Q1\Q2BO2Q17Q1\Q1^O2Q17Q1\Q2CO2pB1000pB1000S3wQ3]Q1=Q2:p,1sO1O2S3xQ3_Q17Q1\Q2:p,1sO1O2Q2XQ1\Q2=O2pB1000pB1000S3yQ3aQ3bQ3cQ1=Q2:p,1sO1f1O3pB0000pB0123S3zQ3aQ3bQ17Q1\Q2=O2pB1000pB1123S3{p-0p-0p-0p-0Q1@Q1@Q1@Q1@Q1@Q1@Q1@g02ZaS3|g02[AS3}g02[mS3~g02\YS40Q1@g02]BS41Q1@g02]kS42Q42Q42Q42Q42Q42Q42g02^JS43O1O1O1S44O1S45O1S46O1S47O1O2Q40Q1@g02^iQ1@g02_RQ1@Q1=O2Q41Q1@Q44O2S48O3Q41Q1@Q43O2S49O3O3g02`;S4:O2Q3|Q3}Q3~Q40Q1@Q41Q1@Q47O2Q40Q1@Q41Q1@Q46O2Q40Q1@Q41Q1@Q45O2S4;Q49O3O3O3Q4:O2g02`gS4<Q3}O1O3O3g02aGS4=Q3}O1g02agS4>Q1@Q4>Q1@Q4>Q1@g02bES4?Q1@O1f7Q4>Q1@Q4>Q1@Q4?Q1@O1f7g02bcS4@Q1@f6O2S4AO4f7Q4>Q1@Q4?Q1@O1f7Q4@Q1@f7O2O4O4O4f2Q4@Q1@f3O2S4BO4f1Q4>Q1@Q4?Q1@O1f7Q4>Q1@Q4@Q1@f5O2S4Cf4Q4?Q1@O1O4O4O4g02cAS4DQ1@O1g02c_S4Eg02dCS4FQ1@O1g02dnS4Gg02eMS4HQ4Hg02emS4Ig02fMS4JQ4FQ1@O1Q4GQ4HQ4HQ4Ig02g1S4KQ4FQ1@O1Q4GQ4HQ4HQ4If9O6S4Lg02gUS4MQ4FQ1@O1Q4GQ4HQ4HQ4Ig02h9S4NQ1@g02hdS4OQ1@Q18Q18Q1}O1O1O2g02iGS4Pg02inS4QQ1@Q1=O2S4RO4g02jQS4SO7S4TO7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@g02k1S4UQ1@Q4OQ1@Q19O2S4VQ4OQ1@Q18Q19O1O2S4WO3S4XQ4Pg02kTS4YQ1@Q4RQ4OQ1@Q1|O2S4ZO3O4Q4SO7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4QQ1@Q1\O2S4[Q4PQ4WO4Q4SO7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4[Q4PQ4OQ1@Q18Q18Q1yQ28O1O1O1O2S4\O4Q4SO7S4]Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4\Q4PQ4VO4Q4SO7O7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4KQ4FQ1@O1Q4GQ4HQ4HQ4If:O6S4^Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4ZQ4PQ4QQ1@Q1KO2O4Q4SO7O7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4QQ1@Q29O2Q4PQ4OQ1@Q1yQ2nO1O2O4Q4SO7S4_Q4KQ4FQ1@O1Q4GQ4HQ4HQ4If;O6O7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4QQ1@Q1zO2Q4PQ4OQ1@Q28O2O4Q4SO7S4`Q4KQ4FQ1@O1Q4GQ4HQ4HQ4If<O6O7Q1uQ4HO1Q4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4[Q4PQ4XO4Q4SO7Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4Xg02l7g02l^Q1@Q4Rg02mAQ1EO1O3O4Q4SO7O7O8O8O8O8O8O8O8g02m_Q4FQ1@O1Q4IO2S4ag02nAf0f2g02o3Q1ng02oMS4bO2Q1mQ1ng02omf0f2O2Q4bO3dg030YQ1@Q1\f1O3O4S4ci244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__x2pB0128i294__x3pB0129i2:4__x4pB012:i2;4__x5pB012;i2<4__x6pB012<i2=4__x7pB012=i2>4__p1pB012>i2?4__p2pB012?i2@4__p3pB012@i2A4__p4pB012Ap-0p-0p-0p-0Q1@Q1@Q1@Q1@Q1@Q1@Q1@Q10f7Q17f6Q1=O2O2Q17Q1Wf1f2O2S4dQ26Q1=f4O2O2Q17Q1\f3O2Q10Q17Q1\f8O2Q17f8f3O2O2Q10f<Q17f7Q1KO2O2Q10Q17Q29f9O2f>O2Q10Q17Q1zf8O2f@O2Q10Q17Q1\Q1Wf7f8O2S4eO2Q2XQ4eQ2ZO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112:pB112;pB112<pB112=pB112>pB112?pB112@pB112Af0Q20Q2<Q1IQ35Q1;p,1TO1Q2[p,1TO1Q2:p,1sO1Q1Ap,1sO1Q1{p,1sO1Q1Yp,1TO1Q1Xp,1TO1fDfLfMfNfXp+01Wp+01[OBi2B7__arithpB212Bi2C6__sat5pB212Ci2D6__sat6pB212Di2E6__sat7pB212Ei2F6__sat8pB212Fi2G6__sat9pB212Gi2H7__sat10pB212Hi2I7__sat11pB212Ii2J7__sat12pB212Ji2K7__sat13pB212Ki2L7__sat14pB212Li2M7__sat15pB212Mi2N7__sat16pB212Ni2O7__sat17pB212OQ10Q17Q1\Q2~O2Q2XQ2~Q2ZO2O2eQ10Q17Q1\Q1XQ3@O1S4fO2Q2XQ4fQ2ZO2O2eQ10Q17Q1\Q1XQ1kO1S4gO2Q2XQ4gQ2ZO2O2eQ3^Q3`Q3dQ3eQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{p-0p-0p-0Q1@Q1@Q1@Q1@Q1@Q1@Q3|Q3}Q3~Q40Q1@Q4;Q40Q1@Q48Q49O3O3Q4:O2Q4<Q3}O1O3Q4=Q3}O1Q4>Q1@Q4>Q1@Q4>Q1@Q4?Q1@O1f6Q4>Q1@Q4>Q1@Q4?Q1@O1f6Q4CO4f6Q4>Q1@Q4?Q1@O1f6Q4AO4O4O4f2Q4BO4f1Q4>Q1@Q4?Q1@O1f6Q4>Q1@Q4@Q1@f4O2f6Q4?Q1@O1O4O4O4Q4DQ1@O1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4KQ4FQ1@O1Q4GQ4HQ4HQ4If8O6Q4TO7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4[Q4PQ4VO4Q4SO7S4hQ1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4]Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4\Q4PQ4WO4Q4SO7O7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4_Q4LO7Q1uQ4HO1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4`Q4^O7Q1uQ4HO1Q4JQ4FQ1@O1Q4GQ4HQ4HQ4IQ4hQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4VQ4PQ4UQ1@Q4WQ4VO3O4Q4SO7O7O8O8O8O8O8Q4aQ4cpB2124pB2125pB2126pB0127pB0128pB0129pB012:pB012;pB012<pB012>pB012?pB012@p-0p-0p-0Q1@Q1@Q1@Q1@Q1@Q1@Q10f6Q17f5Q1=O2O2Q17Q1\f1O2Q10Q17Q1\f6O2Q17f6f3O2O2Q10Q17Q29f6O2f:O2Q10Q17Q1zf6O2f<O2Q10Q17Q1\f5O2Q17f5Q1Wf6f5O2O2O2pB1000pB1000pB1000pB1000pB1000pB1127pB1128pB1129pB112:pB112;pB112<pB112>pB112?pB112@f0Q20Q2<Q35Q1;p,1TO1Q2[p,1TO1Q2:p,1sO1Q1{p,1sO1Q1Xp,1TO1Q1Yp,1TO1fDfMfNp+01Wp+01[O>pB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OQ10Q2}Q17Q1Yp,1TO1Q2~O2O2eQ10Q17Q1\Q2[Q3@O1S4iO2Q17Q4iQ4fO2O2eQ10Q17Q1\Q2[Q1kO1S4jO2Q17Q4jQ4gO2O2eQ3^Q3`Q3dQ3eQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q4<Q3}O1Q4=Q3}O1Q4?Q1@O1Q4DQ1@O1Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4[Q4PQ4[O4Q4SO7Q4aQ4cpB2124pB2125pB2126Q17Q1\Q1\O2S4kf0pB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OQ4keQ17Q1\Q1YQ3@O1S4lO2eQ17Q1\Q1YQ1kO1S4mO2eQ3^Q3`Q3dQ3eQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3qQ3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q1@Q1@Q1@Q4<Q3}O1Q4=Q3}O1Q4>Q1@Q4@Q1@f2O2f1Q4BO4Q4DQ1@O1Q4EQ4FQ1@O1Q4GQ4HQ4HQ4IQ4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4XQ4PQ4YQ1@Q4RQ4OQ1@Q1yQ19O1O2O3S4nO4Q4SO7Q1uQ4HO1Q4MQ4FQ1@O1Q4GQ4HQ4HQ4IQ4NQ1@Q4UQ1@Q4XQ4[O3Q4PQ4nO4Q4SO7O8Q4aQ4cpB2124pB2125pB2126pB0127pB0128pB0129Q1@Q1@Q1@Q17Q1Wf0f1O2Q26Q1=f2O2O2Q17Q1WQ4dQ1\O2Q26Q1=f3O2O2pB1000pB1127pB1128pB1129f0Q1Ap,1sO1Q1Yp,1TO1Q1Xp,1TO1fLO4pB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OQ17Q1WQ2~Q1\O2Q27O2eQ17Q1WQ4fQ4lO2Q3EO2eQ17Q1WQ4gQ4mO2Q3FO2ef=Q10Q17Q1\Q2\Q3@O1S4oO2Q2XQ4oQ2ZO2O2eQ10Q17Q1\Q2\Q1kO1S4pO2Q2XQ4pQ2ZO2O2ef<Q10Q17Q1\Q2]Q3@O1S4qO2Q2XQ4qQ2ZO2O2eQ10Q17Q1\Q2]Q1kO1S4rO2Q2XQ4rQ2ZO2O2ef;Q10Q17Q1\Q2^Q3@O1S4sO2Q2XQ4sQ2`O2O2eQ10Q17Q1\Q2^Q1kO1S4tO2Q2XQ4tQ2`O2O2ef3Q1@Q10Q2aQ2Xf0Q3EO2O2Q10Q17Q1\Q2cQ1@Q3Of1O3S4uO2Q2XQ4uQ2eO2O2pB1000pB1122eQ1@Q10Q2aQ2Xf0Q3FO2O2Q10Q17Q1\Q2cQ1@Q3Pf1O3S4vO2Q2XQ4vQ2eO2O2pB1000pB1122ef2Q1@Q10Q2aQ2Xf0Q3CO2O2Q10Q17Q1\Q2cQ1@Q3Qf1O3S4wO2Q2XQ4wQ2hO2O2pB1000pB1122eQ1@Q10Q2aQ2Xf0Q3DO2O2Q10Q17Q1\Q2cQ1@Q3Rf1O3S4xO2Q2XQ4xQ2hO2O2pB1000pB1122ef1Q1@Q10Q2aQ2Xf0Q3IO2O2Q10Q17Q1\Q2cQ1@Q3Sf1O3S4yO2Q2XQ4yQ2hO2O2pB1000pB1122eQ1@Q10Q2aQ2Xf0Q3JO2O2Q10Q17Q1\Q2cQ1@Q3Tf1O3S4zO2Q2XQ4zQ2hO2O2pB1000pB1122efmQ1@Q10Q2aQ2Xf0Q3MO2O2Q10Q17Q1\Q2cQ1@Q3Uf1O3S4{O2Q2XQ4{Q2eO2O2pB1000pB1122eQ1@Q10Q2aQ2Xf0Q3NO2O2Q10Q17Q1\Q2cQ1@Q3Vf1O3S4|O2Q2XQ4|Q2eO2O2pB1000pB1122eflQ2lQ1mQ1@Q2mQ3@O1S4}Q2pO3Q2lQ1mQ1@Q4}Q2rO3Q2lQ1mQ1@Q4}Q2sO3Q1mQ1@Q4}Q2tO3O2O2O2eQ2lQ1mQ1@Q2mQ1kO1S4~Q2pO3Q2lQ1mQ1@Q4~Q2rO3Q2lQ1mQ1@Q4~Q2sO3Q1mQ1@Q4~Q2tO3O2O2O2efkQ10Q17Q1:Q2uQ3@O1S50O2Q17Q50Q2vO2O2eQ10Q17Q1:Q2uQ1kO1S51O2Q17Q51Q2vO2O2efjQ10Q17Q1\Q2wQ3@O1S52O2Q10Q17Q1\Q2xQ3@O1S53O2Q17Q1WQ52Q53O2Q3MO2O2O2eQ10Q17Q1\Q2wQ1kO1S54O2Q10Q17Q1\Q2xQ1kO1S55O2Q17Q1WQ54Q55O2Q3NO2O2O2efiQ10Q10Q17Q1\Q2yQ3@O1S56O2Q17Q56Q2;O2O2Q10Q17Q1\Q2zQ3@O1S57O2Q2XQ57Q2{O2O2O2eQ10Q10Q17Q1\Q2yQ1kO1S58O2Q17Q58Q2;O2O2Q10Q17Q1\Q2zQ1kO1S59O2Q2XQ59Q2{O2O2O2eOZi2P5wf_ibpB012Pi2Q5wf_hbpB012Qi2R5wf_pbpB012Ri2S5wf_wbpB012Si2T6wf_ad2pB012Ti2U6wf_ad1pB012Ui2V7wf_wrappB012Vi2W5wf_tipB012Wi2X8wf_inlenpB012Xi2Y5wf_aipB012Yi2Z5wf_nipB012Zi2[5wf_hwpB012[i2\5wf_ihpB012\i2]5wf_mspB012]i2^5wf_slpB012^i2_7wf_lookpB012_i2`6wf_inspB012`i2a9wf_hshiftpB012ai2b8wf_hmaskpB012bi2c5wf_hlpB012ci2d6wf_hsrpB012di2e5wf_hspB012ei2f8wf_wmaskpB012fi2g5wf_plpB012gi2h6wf_wszpB012hi2i5wf_wlpB012ii2j6wf_wsrpB012ji2k5wf_wspB012kfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OLn300010000101L112k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12Pi2l1fpB212li2m5df_bipB012mi2n7df_pendpB012ni2o5df_lfpB012oi2p6df_st4pB012pi2q5df_bbpB012qi2r5df_hbpB012ri2s5df_pbpB012si2t5df_wbpB012ti2u5df_hwpB012ui2v5df_ihpB012vi2w5df_mspB012wi2x5df_slpB012xi2y7df_lookpB012yi2z6df_inspB012zi2{;df_strstartpB012{i2|7df_wrappB012|i2};df_strategypB012}i2~8df_levelpB012~i309df_methodpB0130i319df_gzheadpB0131i325df_tlpB0132i335df_blpB0133i345df_hlpB0134i355df_plpB0135i365df_wlpB0136i379df_symendpB0137i386df_pbspB0138i396df_lbspB0139i3:9df_hshiftpB013:i3;8df_hmaskpB013;i3<8df_hsizepB013<i3=8df_hbitspB013=i3>6df_wszpB013>i3?8df_wmaskpB013?i3@8df_wsizepB013@i3A8df_wbitspB013Ai3B7df_blkbpB013Bi3C7df_blkhpB013Ci3D7df_blkppB013Di3E7df_blkwpB013Ei3F9df_statuspB013FfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OYn1010000101Y113F13E13D13C13B13A13@13?13>13=13<13;13:13913813713613513413313213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12mp,1Tf0O6i3G3Hk'pB213GQ11Q13Q14Q15g0318Q14Q15Q1NQ1OQ1PQ1QQ1RQ1SQ1TQ1UQ1Vp,1TQ2~O2S5:Q1XQ5:O1O2S5;Q1YQ5;O1O2Q1\O2Q1_O2Q1_O2Q1\O2S5<Q1aQ1bQ1cQ1dQ5<O1Q1ep,5savedO1O2Q1fp,5savedO1O2Q1gp,5savedO1O2O2p,4wrapO2S5=g031XQ1dQ5=O1g0338O2O4O3O1S5>eQ5>eQ16ei3H3LwspB213Hi3I2HwpB213IpB213Ii3J1XpB013Ji3K1DpB013Kf1f0O2n2001000000121000000i3L1HpB213Lo").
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
