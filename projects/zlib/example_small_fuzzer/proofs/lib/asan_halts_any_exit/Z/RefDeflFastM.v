(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflFastM.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 326 lines of code is new or changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)




From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflFastM () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertI47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz?slide_hash_loopC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateCds_pending_buf_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_match_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_prev_lengthC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateBds_match_availableC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_statusI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_out_revC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<cs_total_outC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflFastM<RefDeflSafeW7fw_keepC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel8fw_slideC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>set_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_fillC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8WIN_INITC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz@fill_window_highC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4prod00C56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=MIN_LOOKAHEADK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel7fw_moreC56Stdlib6ZArith6BinInt1Z3eqbK47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz8read_bufK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz6rb_dst01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel9fw_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=set_lookaheadK47Corelib4Init9Datatypes4bool02C47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz@fill_window_bodyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModelCfill_window_body_eq".

Module RefDeflSafeW.



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Definition fw_keep (a b : deflate_state) : Prop :=
  ds_pending b = ds_pending a /\ ds_pending_out b = ds_pending_out a /\ ds_bi_valid b = ds_bi_valid a /\ ds_bi_buf b = ds_bi_buf a
  /\ ds_pending_buf b = ds_pending_buf a /\ ds_lit_bufsize b = ds_lit_bufsize a /\ ds_pending_buf_size b = ds_pending_buf_size a
  /\ ds_sym_next b = ds_sym_next a /\ ds_sym_end b = ds_sym_end a /\ ds_level b = ds_level a /\ ds_strategy b = ds_strategy a
  /\ ds_match_length b = ds_match_length a /\ ds_prev_length b = ds_prev_length a /\ ds_match_available b = ds_match_available a
  /\ ds_dyn_ltree_fc b = ds_dyn_ltree_fc a /\ ds_dyn_dtree_fc b = ds_dyn_dtree_fc a /\ ds_status b = ds_status a
  /\ cs_out_rev (ds_strm b) = cs_out_rev (ds_strm a) /\ cs_avail_out (ds_strm b) = cs_avail_out (ds_strm a)
  /\ cs_total_out (ds_strm b) = cs_total_out (ds_strm a)
  /\ ds_lookahead b + cs_avail_in (ds_strm b) = ds_lookahead a + cs_avail_in (ds_strm a).

Lemma fw_keep_refl : forall a, fw_keep a a.
Proof. intros a. repeat split; reflexivity. Qed.

Lemma fw_keep_trans : forall a b c, fw_keep a b -> fw_keep b c -> fw_keep a c.
Proof.
  intros a b c HA HB. unfold fw_keep in *.
  destruct HA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20 & A21).
  destruct HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21).
  rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20, B21.
  repeat split; assumption.
Qed.

Lemma fw_slide_keep : forall s ws more, fw_keep s (fw_slide s ws more).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflFastM ()) [] "p%1p%2p'2g0000S10g001TS11Q11g0022g002OS12g003oS13g005SS14g0074S15g008XS16f2g00:7S17Q11g00;NS18f2O1g00<lS19Q18f2O1f1g00=JS1:g00>_S1;f1f0O2O1O6O2S1<Q1:Q1;g00?<S1=Q1<O1f1O2O1O2S1>Q1;Q12Q1>O1f1O2O2S1?Q1;g00@_S1@Q1?O1f1O2O2S1AO1g00BBQ1AO1O2g00C`S1BQ1Bg00D@S1Cg00D[S1DQ11g00E5S1Eg00FTS1Fg00H1S1GQ1BQ10f0g00INS1HQ13Q14Q15Q16f4Q17Q11Q18f4O1Q19Q18f4O1f3Q1:Q1;f3f2O2O1O6O2S1IQ1:Q1;Q1=Q1IO1f3O2O1O2S1JQ1;Q12Q1JO1f3O2O2S1KQ1;Q1@Q1KO1f3O2O2S1LQ12Q1LO1O2Q1Ln0100000020101S1Mg00JmS1Ng00LNS1Og00LnS1PQ1MO1S1QO1g00NOS1RQ1MO1Q1Qg00OkS1SQ1MO1S1TO4O2S1UQ1NQ1OQ1TO1g00QIS1VQ1UO1Q1TQ1TO4O2S1WO1Q1Ef4O1O3Q1CQ1DQ11g00ReS1XQ1WO1Q1Xf4O1O3Q1CQ1DQ11g00THS1YQ1WO1Q1Yf4O1O3Q1CQ1DQ11g00UhS1ZQ1WO1Q1Zf4O1O3Q1CQ1Dg00WFS1[g00XXS1\Q1WO1Q1\f4O1O3Q1CQ1DQ11g00Z;S1]Q1WO1Q1]f4O1O3Q1CQ1DQ11g00[^S1^Q1WO1Q1^f4O1O3Q1CQ1DQ11g00]FS1_Q1WO1Q1_f4O1O3Q1CQ1DQ11g00^fS1`Q1WO1Q1`f4O1O3Q1CQ1DQ11g00`ES1aQ1WO1Q1af4O1O3Q1CQ1DQ11g00abS1bQ1WO1Q1bf4O1O3Q1CQ1DQ11g00cBS1cQ1WO1Q1cf4O1O3Q1CQ1DQ11g00dfS1dQ1WO1Q1df4O1O3Q1CQ1DQ11g00fIS1eQ1WO1Q1ef4O1O3Q1CQ1DQ1[g00h0S1fQ1WO1Q1ff4O1O3Q1CQ1DQ1[g00iTS1gQ1WO1Q1gf4O1O3Q1CQ1DQ11g00k8S1hQ1WO1Q1hf4O1O3Q1CQ1Dg00lVS1iQ11O1g00m6S1jg00nUS1kQ1WO1S1lO1Q1jQ1kf4O1O1O3Q1CQ1DQ11g0101S1mQ1lO1Q1mQ1kf4O1O1O3Q1CQ1DQ11g011RS1nQ1lO1Q1nQ1kf4O1O1O3Q1DQ11g0133S1og013PS1pQ1WO1g0151S1qQ1lO1O2Q1oQ1pf4O1Q1qQ1kf4O1O1O2O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2f0g016QS1rQ1DQ11Q1Ef3O1Q1Ef3O1O3Q1CQ1DQ11Q1Xf3O1Q1Xf3O1O3S1sQ1CQ1DQ11Q1Yf3O1Q1Yf3O1O3S1tQ1CQ1DQ11Q1Zf3O1Q1Zf3O1O3S1uQ1CQ1DQ1[Q1\f3O1Q1\f3O1O3S1vQ1CQ1DQ11Q1]f3O1Q1]f3O1O3S1wQ1CQ1DQ11Q1^f3O1Q1^f3O1O3S1xQ1CQ1DQ11Q1_f3O1Q1_f3O1O3S1yQ1CQ1DQ11Q1`f3O1Q1`f3O1O3S1zQ1CQ1DQ11Q1af3O1Q1af3O1O3S1{Q1CQ1DQ11Q1bf3O1Q1bf3O1O3S1|Q1CQ1DQ11Q1cf3O1Q1cf3O1O3S1}Q1CQ1DQ11Q1df3O1Q1df3O1O3S1~Q1CQ1DQ11Q1ef3O1Q1ef3O1O3S20Q1CQ1DQ1[Q1ff3O1Q1ff3O1O3S21Q1CQ1DQ1[Q1gf3O1Q1gf3O1O3S22Q1CQ1DQ11Q1hf3O1Q1hf3O1O3S23Q1CQ1DQ1iQ11O1Q1jQ1kf3O1O1S24Q24O3S25Q1CQ1DQ11Q1mQ1kf3O1O1S26Q26O3S27Q1CQ1DQ11Q1nQ1kf3O1O1S28Q28O3S29Q1DQ11Q1oQ1pf3O1Q1qQ1kf3O1O1O2S2:Q2:O3S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2g016lS2NQ11Q1Ef3O1O2Q1rQ1sQ2MQ2NQ11Q1Xf3O1O2Q1rQ1tQ2LQ2NQ11Q1Yf3O1O2Q1rQ1uQ2KQ2NQ11Q1Zf3O1O2Q1rQ1vQ2JQ2NQ1[Q1\f3O1O2Q1rQ1wQ2IQ2NQ11Q1]f3O1O2Q1rQ1xQ2HQ2NQ11Q1^f3O1O2Q1rQ1yQ2GQ2NQ11Q1_f3O1O2Q1rQ1zQ2FQ2NQ11Q1`f3O1O2Q1rQ1{Q2EQ2NQ11Q1af3O1O2Q1rQ1|Q2DQ2NQ11Q1bf3O1O2Q1rQ1}Q2CQ2NQ11Q1cf3O1O2Q1rQ1~Q2BQ2NQ11Q1df3O1O2Q1rQ20Q2AQ2NQ11Q1ef3O1O2Q1rQ21Q2@Q2NQ1[Q1ff3O1O2Q1rQ22Q2?Q2NQ1[Q1gf3O1O2Q1rQ23Q2>Q2NQ11Q1hf3O1O2Q1rQ25Q2=Q2NQ1iQ11O1Q24O2Q1rQ27Q2<Q2NQ11Q26O2Q1rQ29Q2;Q2NQ11Q28O2Q2NQ11Q2:O2O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4S2OQ1CQ1DQ11Q1EQ1FQ1GQ1HQ13Q14Q15Q16f3Q17Q11Q18f3O1Q19Q18f3O1f2Q1:Q1;f2f1O2O1O6O2S2PQ1:Q1;Q1=Q2PO1f2O2O1O2S2QQ1;Q12Q2QO1f2O2O2S2RQ1;Q1@Q2RO1f2O2O2S2SQ12Q2SO1O2S2TQ1NQ1OQ1PQ2TO1S2UO1Q1RQ2TO1Q2UQ1SQ2TO1S2VO4O2S2WQ1NQ1OQ2VO1Q1VQ2WO1Q2VQ2VO4O2S2XO1Q1Ef3O1O3Q1CQ1DQ11Q1XQ2XO1Q1Xf3O1O3Q1CQ1DQ11Q1YQ2XO1Q1Yf3O1O3Q1CQ1DQ11Q1ZQ2XO1Q1Zf3O1O3Q1CQ1DQ1[Q1\Q2XO1Q1\f3O1O3Q1CQ1DQ11Q1]Q2XO1Q1]f3O1O3Q1CQ1DQ11Q1^Q2XO1Q1^f3O1O3Q1CQ1DQ11Q1_Q2XO1Q1_f3O1O3Q1CQ1DQ11Q1`Q2XO1Q1`f3O1O3Q1CQ1DQ11Q1aQ2XO1Q1af3O1O3Q1CQ1DQ11Q1bQ2XO1Q1bf3O1O3Q1CQ1DQ11Q1cQ2XO1Q1cf3O1O3Q1CQ1DQ11Q1dQ2XO1Q1df3O1O3Q1CQ1DQ11Q1eQ2XO1Q1ef3O1O3Q1CQ1DQ1[Q1fQ2XO1Q1ff3O1O3Q1CQ1DQ1[Q1gQ2XO1Q1gf3O1O3Q1CQ1DQ11Q1hQ2XO1Q1hf3O1O3Q1CQ1DQ1iQ11O1Q1jQ1kQ2XO1S2YO1Q24O3Q1CQ1DQ11Q1mQ2YO1Q26O3Q1CQ1DQ11Q1nQ2YO1Q28O3Q1DQ11Q1oQ1pQ2XO1Q1qQ2YO1O2Q2:O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2eQ2OQ1CQ1DQ11Q1EQ1FQ1GQ2SQ1NQ1OQ1PQ2SO1S2ZO1Q1RQ2SO1Q2ZQ1SQ2SO1S2[O4O2S2\Q1NQ1OQ2[O1Q1VQ2\O1Q2[Q2[O4O2S2]O1Q1Ef3O1O3Q1CQ1DQ11Q1XQ2]O1Q1Xf3O1O3Q1CQ1DQ11Q1YQ2]O1Q1Yf3O1O3Q1CQ1DQ11Q1ZQ2]O1Q1Zf3O1O3Q1CQ1DQ1[Q1\Q2]O1Q1\f3O1O3Q1CQ1DQ11Q1]Q2]O1Q1]f3O1O3Q1CQ1DQ11Q1^Q2]O1Q1^f3O1O3Q1CQ1DQ11Q1_Q2]O1Q1_f3O1O3Q1CQ1DQ11Q1`Q2]O1Q1`f3O1O3Q1CQ1DQ11Q1aQ2]O1Q1af3O1O3Q1CQ1DQ11Q1bQ2]O1Q1bf3O1O3Q1CQ1DQ11Q1cQ2]O1Q1cf3O1O3Q1CQ1DQ11Q1dQ2]O1Q1df3O1O3Q1CQ1DQ11Q1eQ2]O1Q1ef3O1O3Q1CQ1DQ1[Q1fQ2]O1Q1ff3O1O3Q1CQ1DQ1[Q1gQ2]O1Q1gf3O1O3Q1CQ1DQ11Q1hQ2]O1Q1hf3O1O3Q1CQ1DQ1iQ11O1Q1jQ1kQ2]O1S2^O1Q24O3Q1CQ1DQ11Q1mQ2^O1Q26O3Q1CQ1DQ11Q1nQ2^O1Q28O3Q1DQ11Q1oQ1pQ2]O1Q1qQ2^O1O2Q2:O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2ei201bn0112001020101pB2120g017Ff2g018of2f1f0O3O2ei214morepB0121i222wspB0122i231spB0123o").
Qed.

Lemma read_buf_keep : forall s off more,
  let r := read_buf s (RB_window off) more in fw_keep s (set_lookahead (fst r) (ds_lookahead (fst r) + snd r)).
Proof.
  intros s off more r. subst r. unfold read_buf. cbv zeta.
  destruct (_ =? 0); cbv iota beta; unfold fw_keep; dsred; [repeat split; reflexivity || lia|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_insert_keep : forall n s str, fw_keep s (fill_window_insert n s str).
Proof.
  induction n as [|n IH]; intros s str; [apply fw_keep_refl|].
  cbn [fill_window_insert]. destruct (negb (ds_insert s =? 0)); [| apply fw_keep_refl]. cbv zeta.
  match goal with |- fw_keep s (if ?c then ?a else ?b) =>
    assert (K : fw_keep s a) by (unfold fw_keep; dsred; repeat split; reflexivity);
    destruct c; [exact K | exact (fw_keep_trans _ _ _ K (IH _ _))] end.
Qed.

Lemma fw_insert_keep : forall s, fw_keep s (fw_insert s).
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [| apply fw_keep_refl]. cbv zeta.
  eapply fw_keep_trans; [| apply fill_window_insert_keep]. unfold fw_keep. dsred. repeat split; reflexivity.
Qed.

Lemma fill_window_body_keep : forall s ws, fw_keep s (fst (fill_window_body s ws)).
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- fw_keep s (fst (let '(s1, more1) := ?p in _)) => destruct p as [s1 more1] eqn:Ep end.
  assert (K1 : fw_keep s s1).
  { destruct (_ <=? _); injection Ep as <- <-; [apply fw_slide_keep | apply fw_keep_refl]. }
  destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst]; [exact K1|].
  pose proof (read_buf_keep s1 (ds_strstart s1 + ds_lookahead s1) more1) as K2. cbv zeta in K2.
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [fst snd] in *.
  exact (fw_keep_trans _ _ _ K1 (fw_keep_trans _ _ _ K2 (fw_insert_keep _))).
Qed.

Lemma fill_window_loop_keep : forall n s ws, fw_keep s (fill_window_loop n s ws).
Proof.
  induction n as [|n IH]; intros s ws; [apply fw_keep_refl|].
  rewrite fill_window_loop_step. pose proof (fill_window_body_keep s ws) as K.
  destruct (fill_window_body s ws) as [s' brk]. cbn [fst] in K.
  destruct brk; [exact K|]. destruct (_ && _); [exact (fw_keep_trans _ _ _ K (IH _ _)) | exact K].
Qed.

Lemma fill_window_high_keep : forall s, fw_keep s (fill_window_high s)
  /\ ds_lookahead (fill_window_high s) = ds_lookahead s /\ ds_strstart (fill_window_high s) = ds_strstart s
  /\ cs_avail_in (ds_strm (fill_window_high s)) = cs_avail_in (ds_strm s) /\ ds_block_start (fill_window_high s) = ds_block_start s.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflFastM ()) [] "p%1p%2p%3p%4p'2g0000S10g0022S11g01:LS12f0O1g01;nS13f0O1O2g00C`S14Q14g00D@S15Q15g00D[S16g001TS17g00E5S18Q14Q10f0Q14Q10Q11Q12f2O1g0133S19g002OS1:f2O1g013PS1;f2O1O2S1<O2g01=QS1=g008XS1>f2g01?4S1?Q17g00;NS1@f2O1Q1<g00=JS1AQ14Q17Q11g01@KS1Bg00>_S1CQ13f2O1Q1<O2S1DO2Q1BQ1Dn0100000020000S1EO1g00<lS1FO5O2Q19Q1<Q1EO2O2S1GQ14Q10Q11Q12f2O1Q19Q1<Q1BO2S1HO2S1IQ1=Q1>f2Q1?Q17Q1@f2O1Q12f2O1Q1AQ14Q17Q11Q1CQ13f2O1Q12f2O1O2S1JQ1CQ1HQ12f2O1O2S1KO2Q1JQ1Kn0100000020000S1LO1Q1FO5O2S1MQ19Q12Q1MO1Q1LO2O2f2n0100000020100n0100000020101f2n0100000020100S1NO1Q18f2O1O3Q15Q16Q17g00ReS1OQ1NO1Q1Of2O1O3Q15Q16Q17g00THS1PQ1NO1Q1Pf2O1O3Q15Q16Q17g00UhS1QQ1NO1Q1Qf2O1O3Q15Q16g00WFS1Rg00XXS1SQ1NO1Q1Sf2O1O3Q15Q16Q17g00Z;S1TQ1NO1Q1Tf2O1O3Q15Q16Q17g00[^S1UQ1NO1Q1Uf2O1O3Q15Q16Q17g00]FS1VQ1NO1Q1Vf2O1O3Q15Q16Q17g00^fS1WQ1NO1Q1Wf2O1O3Q15Q16Q17g00`ES1XQ1NO1Q1Xf2O1O3Q15Q16Q17g00abS1YQ1NO1Q1Yf2O1O3Q15Q16Q17g00cBS1ZQ1NO1Q1Zf2O1O3Q15Q16Q17g00dfS1[Q1NO1Q1[f2O1O3Q15Q16Q17g00fIS1\Q1NO1Q1\f2O1O3Q15Q16Q1Rg00h0S1]Q1NO1Q1]f2O1O3Q15Q16Q1Rg00iTS1^Q1NO1Q1^f2O1O3Q15Q16Q17g00k8S1_Q1NO1Q1_f2O1O3Q15Q16g00lVS1`Q17O1g00m6S1ag00nUS1bQ1NO1S1cO1Q1aQ1bf2O1O1S1dO3Q15Q16Q17g0101S1eQ1cO1Q1eQ1bf2O1O1S1fO3Q15Q16Q17g011RS1gQ1cO1Q1gQ1bf2O1O1S1hO3Q16Q17Q19Q1;Q1NO1S1ig0151S1jQ1cO1S1kO2Q19Q1;f2O1Q1jQ1bf2O1O1S1lO2S1mO3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q15Q16Q17Q1iQ1;f2O1O3Q15Q16Q17Q1:Q1NO1Q1:f2O1O3Q15Q16Q17Q1kQ1lO3Q16Q17g00@_S1nQ1NO1Q1nf2O1O3O2O2O2O2f0Q11Q12f1O1Q19Q1:f1O1Q1;f1O1O2S1oO2S1pQ14Q14Q15Q15Q16Q17Q18Q14Q10f0Q1=Q1>f3Q1?Q17Q1@f3O1Q19Q1:f3O1Q1;f3O1O2S1qQ1AQ14Q17Q11Q1BQ1CQ13f3O1Q1qO2S1rO2Q1BQ1rn0100000020000S1sO1Q1FO5O2Q19Q1qQ1sO2O2Q14Q10Q11Q12f3O1Q19Q1qQ1BO2S1tO2Q1=Q1>f3Q1?Q17Q1@f3O1Q12f3O1Q1AQ14Q17Q11Q1CQ13f3O1Q12f3O1O2S1uQ1CQ1tQ12f3O1O2S1vO2Q1uQ1vn0100000020000S1wO1Q1FO5O2S1xQ19Q12Q1xO1Q1wO2O2S1yf3n0100000020100n0100000020101S1zO1Q18f3O1O3Q15Q16Q17Q1OQ1zO1Q1Of3O1O3Q15Q16Q17Q1PQ1zO1Q1Pf3O1O3Q15Q16Q17Q1QQ1zO1Q1Qf3O1O3Q15Q16Q1RQ1SQ1zO1Q1Sf3O1O3Q15Q16Q17Q1TQ1zO1Q1Tf3O1O3Q15Q16Q17Q1UQ1zO1Q1Uf3O1O3Q15Q16Q17Q1VQ1zO1Q1Vf3O1O3Q15Q16Q17Q1WQ1zO1Q1Wf3O1O3Q15Q16Q17Q1XQ1zO1Q1Xf3O1O3Q15Q16Q17Q1YQ1zO1Q1Yf3O1O3Q15Q16Q17Q1ZQ1zO1Q1Zf3O1O3Q15Q16Q17Q1[Q1zO1Q1[f3O1O3Q15Q16Q17Q1\Q1zO1Q1\f3O1O3Q15Q16Q1RQ1]Q1zO1Q1]f3O1O3Q15Q16Q1RQ1^Q1zO1Q1^f3O1O3Q15Q16Q17Q1_Q1zO1Q1_f3O1O3Q15Q16Q1`Q17O1Q1aQ1bQ1zO1S1{O1Q1aQ1bf3O1O1S1|O3Q15Q16Q17Q1eQ1{O1Q1eQ1bf3O1O1S1}O3Q15Q16Q17Q1gQ1{O1Q1gQ1bf3O1O1S1~O3Q16Q17Q19Q1;Q1zO1S20Q1jQ1{O1S21O2Q19Q1;f3O1Q1jQ1bf3O1O1S22O2S23O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q15Q16Q17Q20Q1;f3O1O3Q15Q16Q17Q1:Q1zO1Q1:f3O1O3Q15Q16Q17Q21Q22O3Q16Q17Q1nQ1zO1Q1nf3O1O3O2O2O2O2f0g016QS24Q15Q16Q17Q18f2O1Q18f2O1O3S25Q15Q16Q17Q1Of2O1Q1Of2O1O3S26Q15Q16Q17Q1Pf2O1Q1Pf2O1O3S27Q15Q16Q17Q1Qf2O1Q1Qf2O1O3S28Q15Q16Q1RQ1Sf2O1Q1Sf2O1O3S29Q15Q16Q17Q1Tf2O1Q1Tf2O1O3S2:Q15Q16Q17Q1Uf2O1Q1Uf2O1O3S2;Q15Q16Q17Q1Vf2O1Q1Vf2O1O3S2<Q15Q16Q17Q1Wf2O1Q1Wf2O1O3S2=Q15Q16Q17Q1Xf2O1Q1Xf2O1O3S2>Q15Q16Q17Q1Yf2O1Q1Yf2O1O3S2?Q15Q16Q17Q1Zf2O1Q1Zf2O1O3S2@Q15Q16Q17Q1[f2O1Q1[f2O1O3S2AQ15Q16Q17Q1\f2O1Q1\f2O1O3S2BQ15Q16Q1RQ1]f2O1Q1]f2O1O3S2CQ15Q16Q1RQ1^f2O1Q1^f2O1O3S2DQ15Q16Q17Q1_f2O1Q1_f2O1O3S2EQ15Q16Q1`Q17O1Q1dQ1dO3S2FQ15Q16Q17Q1fQ1fO3S2GQ15Q16Q17Q1hQ1hO3S2HQ16Q17Q1mQ1mO3S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2Q15Q16Q17Q1;f2O1Q1;f2O1O3S2]Q15Q16Q17Q1:f2O1Q1:f2O1O3S2^Q15Q16Q17Q1lQ1lO3S2_Q16Q17Q1nf2O1Q1nf2O1O3S2`O2S2aO2S2bO2Q24Q25Q2\g016lS2cQ17Q18f2O1O2Q24Q26Q2[Q2cQ17Q1Of2O1O2Q24Q27Q2ZQ2cQ17Q1Pf2O1O2Q24Q28Q2YQ2cQ17Q1Qf2O1O2Q24Q29Q2XQ2cQ1RQ1Sf2O1O2Q24Q2:Q2WQ2cQ17Q1Tf2O1O2Q24Q2;Q2VQ2cQ17Q1Uf2O1O2Q24Q2<Q2UQ2cQ17Q1Vf2O1O2Q24Q2=Q2TQ2cQ17Q1Wf2O1O2Q24Q2>Q2SQ2cQ17Q1Xf2O1O2Q24Q2?Q2RQ2cQ17Q1Yf2O1O2Q24Q2@Q2QQ2cQ17Q1Zf2O1O2Q24Q2AQ2PQ2cQ17Q1[f2O1O2Q24Q2BQ2OQ2cQ17Q1\f2O1O2Q24Q2CQ2NQ2cQ1RQ1]f2O1O2Q24Q2DQ2MQ2cQ1RQ1^f2O1O2Q24Q2EQ2LQ2cQ17Q1_f2O1O2Q24Q2FQ2KQ2cQ1`Q17O1Q1dO2Q24Q2GQ2JQ2cQ17Q1fO2Q24Q2HQ2IQ2cQ17Q1hO2Q2cQ17Q1mO2O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q24Q2]Q2bQ2cQ17Q1;f2O1O2Q24Q2^Q2aQ2cQ17Q1:f2O1O2Q24Q2_Q2`Q2cQ17Q1lO2Q2cQ17Q1nf2O1O2O4O4O4O4Q15Q15Q16Q17Q18Q1GO1Q18f2O1O3Q15Q16Q17Q1OQ1GO1Q1Of2O1O3Q15Q16Q17Q1PQ1GO1Q1Pf2O1O3Q15Q16Q17Q1QQ1GO1Q1Qf2O1O3Q15Q16Q1RQ1SQ1GO1Q1Sf2O1O3Q15Q16Q17Q1TQ1GO1Q1Tf2O1O3Q15Q16Q17Q1UQ1GO1Q1Uf2O1O3Q15Q16Q17Q1VQ1GO1Q1Vf2O1O3Q15Q16Q17Q1WQ1GO1Q1Wf2O1O3Q15Q16Q17Q1XQ1GO1Q1Xf2O1O3Q15Q16Q17Q1YQ1GO1Q1Yf2O1O3Q15Q16Q17Q1ZQ1GO1Q1Zf2O1O3Q15Q16Q17Q1[Q1GO1Q1[f2O1O3Q15Q16Q17Q1\Q1GO1Q1\f2O1O3Q15Q16Q1RQ1]Q1GO1Q1]f2O1O3Q15Q16Q1RQ1^Q1GO1Q1^f2O1O3Q15Q16Q17Q1_Q1GO1Q1_f2O1O3Q15Q16Q1`Q17O1Q1aQ1bQ1GO1S2dO1Q1dO3Q15Q16Q17Q1eQ2dO1Q1fO3Q15Q16Q17Q1gQ2dO1Q1hO3Q16Q17Q19Q1;Q1GO1S2eQ1jQ2dO1S2fO2Q1mO3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q15Q16Q17Q2eQ1;f2O1O3Q15Q16Q17Q1:Q1GO1Q1:f2O1O3Q15Q16Q17Q2fQ1lO3Q16Q17Q1nQ1GO1Q1nf2O1O3O2O2O2O2eQ1IQ14Q14Q15Q15Q16Q17Q18Q14Q10f0Q1=Q1>f4Q1?Q17Q1@f4O1Q12f4O1Q1AQ14Q17Q11Q1CQ13f4O1Q12f4O1O2S2gQ1CQ19Q19Q1:f4O1Q1;f4O1O2Q1BO2Q12f4O1O2S2hO2Q2gQ2hn0100000020000S2iO1Q1FO5O2S2jQ19Q12Q2jO1Q2iO2O2f4n0100000020100S2kO1Q18f4O1O3Q15Q16Q17Q1OQ2kO1Q1Of4O1O3Q15Q16Q17Q1PQ2kO1Q1Pf4O1O3Q15Q16Q17Q1QQ2kO1Q1Qf4O1O3Q15Q16Q1RQ1SQ2kO1Q1Sf4O1O3Q15Q16Q17Q1TQ2kO1Q1Tf4O1O3Q15Q16Q17Q1UQ2kO1Q1Uf4O1O3Q15Q16Q17Q1VQ2kO1Q1Vf4O1O3Q15Q16Q17Q1WQ2kO1Q1Wf4O1O3Q15Q16Q17Q1XQ2kO1Q1Xf4O1O3Q15Q16Q17Q1YQ2kO1Q1Yf4O1O3Q15Q16Q17Q1ZQ2kO1Q1Zf4O1O3Q15Q16Q17Q1[Q2kO1Q1[f4O1O3Q15Q16Q17Q1\Q2kO1Q1\f4O1O3Q15Q16Q1RQ1]Q2kO1Q1]f4O1O3Q15Q16Q1RQ1^Q2kO1Q1^f4O1O3Q15Q16Q17Q1_Q2kO1Q1_f4O1O3Q15Q16Q1`Q17O1Q1aQ1bQ2kO1S2lO1Q1aQ1bf4O1O1O3Q15Q16Q17Q1eQ2lO1Q1eQ1bf4O1O1O3Q15Q16Q17Q1gQ2lO1Q1gQ1bf4O1O1O3Q16Q17Q19Q1;Q2kO1S2mQ1jQ2lO1S2nO2Q19Q1;f4O1Q1jQ1bf4O1O1S2oO2O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q15Q16Q17Q2mQ1;f4O1O3Q15Q16Q17Q1:Q2kO1Q1:f4O1O3Q15Q16Q17Q2nQ2oO3Q16Q17Q1nQ2kO1Q1nf4O1O3O2O2O2O2f0Q24Q15Q16Q17Q18f3O1Q18f3O1O3S2pQ15Q16Q17Q1Of3O1Q1Of3O1O3S2qQ15Q16Q17Q1Pf3O1Q1Pf3O1O3S2rQ15Q16Q17Q1Qf3O1Q1Qf3O1O3S2sQ15Q16Q1RQ1Sf3O1Q1Sf3O1O3S2tQ15Q16Q17Q1Tf3O1Q1Tf3O1O3S2uQ15Q16Q17Q1Uf3O1Q1Uf3O1O3S2vQ15Q16Q17Q1Vf3O1Q1Vf3O1O3S2wQ15Q16Q17Q1Wf3O1Q1Wf3O1O3S2xQ15Q16Q17Q1Xf3O1Q1Xf3O1O3S2yQ15Q16Q17Q1Yf3O1Q1Yf3O1O3S2zQ15Q16Q17Q1Zf3O1Q1Zf3O1O3S2{Q15Q16Q17Q1[f3O1Q1[f3O1O3S2|Q15Q16Q17Q1\f3O1Q1\f3O1O3S2}Q15Q16Q1RQ1]f3O1Q1]f3O1O3S2~Q15Q16Q1RQ1^f3O1Q1^f3O1O3S30Q15Q16Q17Q1_f3O1Q1_f3O1O3S31Q15Q16Q1`Q17O1Q1|Q1|O3S32Q15Q16Q17Q1}Q1}O3S33Q15Q16Q17Q1~Q1~O3S34Q16Q17Q23Q23O3S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IQ15Q16Q17Q1;f3O1Q1;f3O1O3S3JQ15Q16Q17Q1:f3O1Q1:f3O1O3S3KQ15Q16Q17Q22Q22O3S3LQ16Q17Q1nf3O1Q1nf3O1O3S3MO2S3NO2S3OO2S3PQ24Q2pQ3HQ2cQ17Q18f3O1O2Q24Q2qQ3GQ2cQ17Q1Of3O1O2Q24Q2rQ3FQ2cQ17Q1Pf3O1O2Q24Q2sQ3EQ2cQ17Q1Qf3O1O2Q24Q2tQ3DQ2cQ1RQ1Sf3O1O2Q24Q2uQ3CQ2cQ17Q1Tf3O1O2Q24Q2vQ3BQ2cQ17Q1Uf3O1O2Q24Q2wQ3AQ2cQ17Q1Vf3O1O2Q24Q2xQ3@Q2cQ17Q1Wf3O1O2Q24Q2yQ3?Q2cQ17Q1Xf3O1O2Q24Q2zQ3>Q2cQ17Q1Yf3O1O2Q24Q2{Q3=Q2cQ17Q1Zf3O1O2Q24Q2|Q3<Q2cQ17Q1[f3O1O2Q24Q2}Q3;Q2cQ17Q1\f3O1O2Q24Q2~Q3:Q2cQ1RQ1]f3O1O2Q24Q30Q39Q2cQ1RQ1^f3O1O2Q24Q31Q38Q2cQ17Q1_f3O1O2Q24Q32Q37Q2cQ1`Q17O1Q1|O2Q24Q33Q36Q2cQ17Q1}O2Q24Q34Q35Q2cQ17Q1~O2Q2cQ17Q23O2O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q24Q3JQ3OQ2cQ17Q1;f3O1O2Q24Q3KQ3NQ2cQ17Q1:f3O1O2Q24Q3LQ3MQ2cQ17Q22O2Q2cQ17Q1nf3O1O2O4O4O4O4S3QQ15Q15Q16Q17Q18Q1yO1Q18f3O1O3Q15Q16Q17Q1OQ1yO1Q1Of3O1O3Q15Q16Q17Q1PQ1yO1Q1Pf3O1O3Q15Q16Q17Q1QQ1yO1Q1Qf3O1O3Q15Q16Q1RQ1SQ1yO1Q1Sf3O1O3Q15Q16Q17Q1TQ1yO1Q1Tf3O1O3Q15Q16Q17Q1UQ1yO1Q1Uf3O1O3Q15Q16Q17Q1VQ1yO1Q1Vf3O1O3Q15Q16Q17Q1WQ1yO1Q1Wf3O1O3Q15Q16Q17Q1XQ1yO1Q1Xf3O1O3Q15Q16Q17Q1YQ1yO1Q1Yf3O1O3Q15Q16Q17Q1ZQ1yO1Q1Zf3O1O3Q15Q16Q17Q1[Q1yO1Q1[f3O1O3Q15Q16Q17Q1\Q1yO1Q1\f3O1O3Q15Q16Q1RQ1]Q1yO1Q1]f3O1O3Q15Q16Q1RQ1^Q1yO1Q1^f3O1O3Q15Q16Q17Q1_Q1yO1Q1_f3O1O3Q15Q16Q1`Q17O1Q1aQ1bQ1yO1S3RO1Q1|O3Q15Q16Q17Q1eQ3RO1Q1}O3Q15Q16Q17Q1gQ3RO1Q1~O3Q16Q17Q19Q1;Q1yO1S3SQ1jQ3RO1S3TO2Q23O3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q15Q16Q17Q3SQ1;f3O1O3Q15Q16Q17Q1:Q1yO1Q1:f3O1O3Q15Q16Q17Q3TQ22O3Q16Q17Q1nQ1yO1Q1nf3O1O3O2O2O2O2eQ3QQ15Q3IQ3PO2ei201bn0112001020101pB2120n0112001020101pB2120Q15Q15Q16Q17Q18Q14Q10Q1pQ1=Q1>f1Q1?Q17Q1@f1O1Q1oQ1AQ14Q17Q11Q1BQ1CQ13f1O1Q1oO2S3UO2Q1BQ3Un0100000020000S3VO1Q1FO5O2Q19Q1oQ3VO2O2Q14Q10Q11Q12f1O1Q19Q1oQ1BO2S3WO2Q1=Q1>f1Q1?Q17Q1@f1O1Q12f1O1Q1AQ14Q17Q11Q1CQ13f1O1Q12f1O1O2S3XQ1CQ3WQ12f1O1O2S3YO2Q3XQ3Yn0100000020000S3ZO1Q1FO5O2S3[Q19Q12Q3[O1Q3ZO2O2f1n0100000020100n0100000020101S3\O1Q18f1O1O3Q15Q16Q17Q1OQ3\O1Q1Of1O1O3Q15Q16Q17Q1PQ3\O1Q1Pf1O1O3Q15Q16Q17Q1QQ3\O1Q1Qf1O1O3Q15Q16Q1RQ1SQ3\O1Q1Sf1O1O3Q15Q16Q17Q1TQ3\O1Q1Tf1O1O3Q15Q16Q17Q1UQ3\O1Q1Uf1O1O3Q15Q16Q17Q1VQ3\O1Q1Vf1O1O3Q15Q16Q17Q1WQ3\O1Q1Wf1O1O3Q15Q16Q17Q1XQ3\O1Q1Xf1O1O3Q15Q16Q17Q1YQ3\O1Q1Yf1O1O3Q15Q16Q17Q1ZQ3\O1Q1Zf1O1O3Q15Q16Q17Q1[Q3\O1Q1[f1O1O3Q15Q16Q17Q1\Q3\O1Q1\f1O1O3Q15Q16Q1RQ1]Q3\O1Q1]f1O1O3Q15Q16Q1RQ1^Q3\O1Q1^f1O1O3Q15Q16Q17Q1_Q3\O1Q1_f1O1O3Q15Q16Q1`Q17O1Q1aQ1bQ3\O1S3]O1Q1aQ1bf1O1O1S3^O3Q15Q16Q17Q1eQ3]O1Q1eQ1bf1O1O1S3_O3Q15Q16Q17Q1gQ3]O1Q1gQ1bf1O1O1S3`O3Q16Q17Q19Q1;Q3\O1S3aQ1jQ3]O1S3bO2Q19Q1;f1O1Q1jQ1bf1O1O1S3cO2S3dO3O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q15Q16Q17Q3aQ1;f1O1O3Q15Q16Q17Q1:Q3\O1Q1:f1O1O3Q15Q16Q17Q3bQ3cO3Q16Q17Q1nQ3\O1Q1nf1O1O3O2O2O2O2eQ24Q15Q16Q17Q18f1O1Q18f1O1O3S3eQ15Q16Q17Q1Of1O1Q1Of1O1O3S3fQ15Q16Q17Q1Pf1O1Q1Pf1O1O3S3gQ15Q16Q17Q1Qf1O1Q1Qf1O1O3S3hQ15Q16Q1RQ1Sf1O1Q1Sf1O1O3S3iQ15Q16Q17Q1Tf1O1Q1Tf1O1O3S3jQ15Q16Q17Q1Uf1O1Q1Uf1O1O3S3kQ15Q16Q17Q1Vf1O1Q1Vf1O1O3S3lQ15Q16Q17Q1Wf1O1Q1Wf1O1O3S3mQ15Q16Q17Q1Xf1O1Q1Xf1O1O3S3nQ15Q16Q17Q1Yf1O1Q1Yf1O1O3S3oQ15Q16Q17Q1Zf1O1Q1Zf1O1O3S3pQ15Q16Q17Q1[f1O1Q1[f1O1O3S3qQ15Q16Q17Q1\f1O1Q1\f1O1O3S3rQ15Q16Q1RQ1]f1O1Q1]f1O1O3S3sQ15Q16Q1RQ1^f1O1Q1^f1O1O3S3tQ15Q16Q17Q1_f1O1Q1_f1O1O3S3uQ15Q16Q1`Q17O1Q3^Q3^O3S3vQ15Q16Q17Q3_Q3_O3S3wQ15Q16Q17Q3`Q3`O3S3xQ16Q17Q3dQ3dO3S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2Q15Q16Q17Q1;f1O1Q1;f1O1O3S4>Q15Q16Q17Q1:f1O1Q1:f1O1O3S4?Q15Q16Q17Q3cQ3cO3S4@Q16Q17Q1nf1O1Q1nf1O1O3S4AO2S4BO2S4CO2Q24Q3eQ4=Q2cQ17Q18f1O1O2Q24Q3fQ4<Q2cQ17Q1Of1O1O2Q24Q3gQ4;Q2cQ17Q1Pf1O1O2Q24Q3hQ4:Q2cQ17Q1Qf1O1O2Q24Q3iQ49Q2cQ1RQ1Sf1O1O2Q24Q3jQ48Q2cQ17Q1Tf1O1O2Q24Q3kQ47Q2cQ17Q1Uf1O1O2Q24Q3lQ46Q2cQ17Q1Vf1O1O2Q24Q3mQ45Q2cQ17Q1Wf1O1O2Q24Q3nQ44Q2cQ17Q1Xf1O1O2Q24Q3oQ43Q2cQ17Q1Yf1O1O2Q24Q3pQ42Q2cQ17Q1Zf1O1O2Q24Q3qQ41Q2cQ17Q1[f1O1O2Q24Q3rQ40Q2cQ17Q1\f1O1O2Q24Q3sQ3~Q2cQ1RQ1]f1O1O2Q24Q3tQ3}Q2cQ1RQ1^f1O1O2Q24Q3uQ3|Q2cQ17Q1_f1O1O2Q24Q3vQ3{Q2cQ1`Q17O1Q3^O2Q24Q3wQ3zQ2cQ17Q3_O2Q24Q3xQ3yQ2cQ17Q3`O2Q2cQ17Q3dO2O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4Q24Q4>Q4CQ2cQ17Q1;f1O1O2Q24Q4?Q4BQ2cQ17Q1:f1O1O2Q24Q4@Q4AQ2cQ17Q3cO2Q2cQ17Q1nf1O1O2O4O4O4O4n0112001020101pB2120Q15g017Ff0g01AhS4Df0O1O2Q15Q16Q17Q1;Q4Df0O1O1Q1;f0O1O3Q15Q16Q17Q1:Q4Df0O1O1Q1:f0O1O3Q15Q16Q17Q1jQ1bQ4Df0O1O1O1Q1jQ1bf0O1O1O3Q16Q17Q1nQ4Df0O1O1Q1nf0O1O3O2O2O2O2ei211spB0121o").
Qed.

Lemma fill_window_keep : forall s, fw_keep s (fill_window s).
Proof.
  intros s. unfold fill_window. eapply fw_keep_trans; [apply fill_window_loop_keep | apply (proj1 (fill_window_high_keep _))].
Qed.






Lemma fill_window_body_break : forall s ws,
  snd (fill_window_body s ws) = true -> ds_lookahead (fst (fill_window_body s ws)) = ds_lookahead s.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflFastM ()) [] "p%1p%2p'2g0000S10g001TS11g01CJg01ChS12Q10g00C`S13O2S14Q12Q10Q11Q14Q13Q12Q10Q11O2S15g01DHS16g0133S17f0g00>_S18g00OkS19f1O1g01DeS1:O2O2g002OS1;f1O1O2g01FGS1<Q10Q11g018oS1=f1f0g01FgS1>f1O1O3g00=JS1?Q17Q1>f1O1f0O2O1O4Q1<Q10Q11f1Q1>f1O1O4n0100000020000S1@Q13Q14g01HCS1Ag0151S1Bg00nUS1Cf1O1O1g00<lS1DO2Q1<Q10Q13f1g01H`S1EO4Q12Q10Q11Q14g01I@S1Ff1g01JZS1GQ17Q1;f1O1g013PS1Hf1O1O2O1f0O3Q1<Q10Q13g01L4S1Ig01MRS1Jf1Q17Q1Hf1O1f0O2O2O1g01O4S1KO4S1Li201xi212s2i221nn2001120000120121122n0100000020000S1Mi232s1i245more1n2001120000120123124Q14g00D[S1NQ13g01OTS1OQ10Q13f0O3Q1EO3Q1NQ11Q1Hg01P1S1PQ10Q13f1O3O1Q1Hf3O1O3pB1000i251ppB0125Q1@Q15g016lS1QQ15f0O2Q1NQ15Q13Q15Q16Q17f1Q18Q19f2O1Q1:O2O2Q1;f2O1O2Q1<Q10Q11Q1=f2f1Q1>f2O1O3Q1?Q17Q1>f2O1f1O2O1O4Q1<Q10Q11f2Q1>f2O1O4n0100000020000f0O3Q12Q10Q11Q1NQ15Q13Q15Q16Q17f3Q18Q19f4O1Q1:O2O2Q1;f4O1O2Q1<Q10Q11Q1=f4f3Q1>f4O1O3Q1?Q17Q1>f4O1f3O2O1O4Q1<Q10Q11f4Q1>f4O1O4n0100000020000f0O3Q1NQ13Q1OQ10Q13Q12Q10Q11Q14f1Q1Mn2001120000120123124O3Q1EO3Q1NQ11Q1HQ1PQ10Q13Q12Q10Q11Q14f2Q1Mn2001120000120123124O3O1Q1Hf6O1O3pB1000i262EppB1126f1Q10Q11Q1NQ15Q13Q15Q16Q17f6Q18Q19f7O1Q1:O2O2Q1;f7O1O2Q1<Q10Q11Q1=f7f6Q1>f7O1O3Q1?Q17Q1>f7O1f6O2O1O4Q1<Q10Q11f7Q1>f7O1O4n0100000020000Q1<Q10Q11f1f0O4O3Q16Q17f7Q18Q19f8O1Q1:O2O2Q1;f8O1O2Q13Q13Q1NQ15Q13Q15f0Q1<Q10Q11Q1=f:f9Q1>f:O1O3Q1?Q17Q1>f:O1f9O2O1S1RO4S1SQ1<Q10Q11f:Q1>f:O1O4S1Tn0100000020000Q1<Q10Q11f4f3O4S1UO3Q1NQ11Q1Hf5O1Q1Hf;O1O3pB1126f0Q1NQ15Q1<Q10Q11Q1=f9f8Q1>f9O1O3Q1?Q17Q1>f9O1f8O2O1O4Q1<Q10Q11f3f2O4S1VO3g01PNS1WQ15Q11Q15Q12Q10Q11Q11f0f0i271di281zn2001125000120127128i291epB0129S1XQ1SQ1Uf0O6Q1NQ11Q1Rf3O3Q1WQ15Q10Q15Q12Q10Q11Q10f0f1n2001125000120127128pB0129S1YQ1<Q10Q11Q1=f;f:Q1>f;O1O3S1ZQ1?Q17Q1>f;O1f:O2O1O4Q1<Q10Q11f5f4O4S1[f1O6Q1NQ10Q1Zf5O3Q1NQ10Q1=f<f;Q1>f<O1O3f6O3g01PkS1\Q10Q1=f=f<Q1>f=O1O3Q10Q1NQ11Q1?Q17Q1>f>O1f=O2O1f7O3Q1NQ11Q1Hf1O1Q1Hf?O1O3S1]pB1000pB0123Q1NQ11Q1?Q17Q1>f=O1f<O2O1f6O3g0022Q1;g003oS1^g005SS1_g0074S1`g008XS1af>g00:7S1bQ11g00;NS1cf>O1Q1DQ1cf>O1f=Q1?Q18f=Q1>f>O1O2O1O6O2S1dQ1?Q18g00?<S1eQ1dO1f=O2O1O2S1fQ18Q1;Q1fO1f=O2O2S1gQ18g00@_S1hQ1gO1f=O2O2S1iO1g00BBQ1iO1O2Q13Q13Q1NQ11Q1Hg00FTS1jg00H1S1kQ13Q10f0g00INS1lQ1^Q1_Q1`Q1af@Q1bQ11Q1cf@O1Q1DQ1cf@O1f?Q1?Q18f?Q1>f@O1O2O1O6O2S1mQ1?Q18Q1eQ1mO1f?O2O1O2S1nQ18Q1;Q1nO1f?O2O2S1oQ18Q1hQ1oO1f?O2O2S1pQ1;Q1pO1O2Q1pn0100000020101S1qg00JmS1rg00LNS1sg00LnS1tQ1qO1S1uO1g00NOS1vQ1qO1Q1uQ19Q1qO1S1wO4O2S1xQ1rQ1sQ1wO1g00QIS1yQ1xO1Q1wQ1wO4O2O1Q1Hf@O1O3f0Q1QQ11Q1Hf?O1O2S1zQ1NQ11Q1HQ1jQ1kQ1lQ1^Q1_Q1`Q1af?Q1bQ11Q1cf?O1Q1DQ1cf?O1f>Q1?Q18f>Q1>f?O1O2O1O6O2S1{Q1?Q18Q1eQ1{O1f>O2O1O2S1|Q18Q1;Q1|O1f>O2O2S1}Q18Q1hQ1}O1f>O2O2S1~Q1;Q1~O1O2S20Q1rQ1sQ1tQ20O1S21O1Q1vQ20O1Q21Q19Q20O1S22O4O2S23Q1rQ1sQ22O1Q1yQ23O1Q22Q22O4O2O1Q1Hf?O1O3eQ1zQ1NQ11Q1HQ1jQ1kQ1~Q1rQ1sQ1tQ1~O1S24O1Q1vQ1~O1Q24Q19Q1~O1S25O4O2S26Q1rQ1sQ25O1Q1yQ26O1Q25Q25O4O2O1Q1Hf?O1O3ei2:1bn0112:01020101pB212:Q1NQ11Q1HQ1=f>f=Q1>f>O1O3O1Q1Hf>O1O3ei2;1HpB012;f7f0O6pB012;f0O1pB212;f0O1pB212;pB0126Q1NQ15Q1<Q10Q11f9Q1>f9O1O4Q1VO3Q1WQ15Q11Q1XQ1TQ1Uf0O6Q1NQ11Q1>f:O1f3O3Q1WQ15Q10Q1YQ1<Q10Q11f;Q1>f;O1O4Q1[f1O6Q1NQ10f;f5O3Q1NQ10f<f6O3Q1\Q10f=Q10Q1NQ11Q1>f>O1f7O3Q1]pB1000pB0123Q1NQ11Q1>f=O1f6O3Q1QQ11Q1Hf>O1O2pB012;f7f0O6pB012;f0O1pB212;f0O1pB212;pB0126n0112:00020101f1O1pB212:Q1NQ11Q1Hf2O1Q1Hf8O1O3Q1AQ1BQ1Cf3O1O1Q1DO2Q13Q13Q1NQ13Q1OQ10Q13Q13Q14f0Q1<Q10Q13f5Q1EO4S27Q12Q10Q11Q14Q1Ff5Q1GQ17Q1;f5O1Q1Hf5O1O2O1f4O3Q1Ln2001120000120121122S28n0100000020000O3Q1EO3Q1NQ11Q1HQ1PQ10Q13Q13Q14f1Q1<Q10Q13f6Q1EO4Q12Q10Q11Q14Q1Ff6Q1GQ17Q1;f6O1Q1Hf6O1O2O1f5O3Q1Ln2001120000120121122n0100000020000O3O1Q1Hf<O1O3pB1000f0Q1NQ13Q1EQ1EO3f2i2<2_HpB012<Q1NQ13Q1OQ10Q13Q1<Q10Q13f4Q1EO4O3Q1EO3Q1NQ11Q1HQ1PQ10Q13Q27O3O1Q1Hf;O1O3pB1000eQ1Ff4Q1GQ17Q1;f4O1Q1Hf4O1O2O1f3O3S29Q15Q12Q10Q11Q1NQ13Q1OQ10Q13Q12Q10Q11Q14f0Q1Ln2001120000120121122O3Q1EO3Q1NQ11Q1HQ1PQ10Q13Q12Q10Q11Q14f1Q1Ln2001120000120121122O3O1Q1Hf=O1O3pB1000f0Q10Q11Q1NQ13Q1KQ1EO3Q1\Q13Q1KQ13Q13p-0f0g01QGS2:g01Qdn0112:00020000pB0129g01R@Q1Ef0O6Q2:g01R\Q1NQ11Q1HQ1PQ10Q13Q1<Q10Q13Q1IQ1Jf3Q17Q1Hf3O1f2O2O2O1Q1KO4O3O1Q1HfAO1O3f0O2i2=2H0pB212=pB012;Q1NQ13Q1OQ10Q13Q1LO3Q1EO3Q1NQ11Q1HQ1PQ10Q13Q1<Q10Q13Q1IQ1Jf2Q17Q1Hf2O1f1O2O2O1Q1KO4O3O1Q1Hf@O1O3pB1000epB0122pB0121f1f0O2n2001125010121127128pB2125Q1NQ13Q1OQ10Q13Q12Q10Q11Q14Q29Q1Ln2001120000120121122O3Q1EO3Q1NQ11Q1HQ1PQ10Q13Q28O3O1Q1Hf;O1O3pB1000en0112:01020001pB212:i2>2L1pB212>pB0126pB0124pB0123f1f0O2n2001125010121127128f0O1pB2126pB2125g01S;f1f0O2g01T]f1f0O2O6i2?2wspB012?i2@1spB012@o").
Qed.


Lemma fill_window_body_break_avail : forall s ws,
  snd (fill_window_body s ws) = true -> cs_avail_in (ds_strm (fst (fill_window_body s ws))) = 0.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- snd (let '(s1, more1) := ?p in _) = true -> _ => destruct p as [s1 more1] eqn:Ep end.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A|A]; cbn [fst snd]; [intros _; exact A|].
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [snd]. intros H; discriminate H.
Qed.

Section WF.
  Variables ws hs : Z.

  Lemma fill_window_loop_wf : forall n s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
    fw_wf ws hs (fill_window_loop n s ws) /\ fw_const s (fill_window_loop n s ws)
    /\ ds_lookahead s <= ds_lookahead (fill_window_loop n s ws) <= 2 * ws.
  Proof.
    induction n as [|n IH]; intros s HW Hl.
    { cbn [fill_window_loop]. split; [exact HW|]. split; [repeat split; reflexivity|].
      pose proof (wf_sl _ _ _ HW). pose proof (wf_look _ _ _ HW). pose proof (wf_ins _ _ _ HW). lia. }
    rewrite fill_window_loop_step. pose proof (fill_window_body_wf ws hs s HW Hl) as B.
    pose proof (fill_window_body_break s ws) as Bk.
    destruct (fill_window_body s ws) as [s' brk]. destruct B as (HW' & HC' & HL'). cbn [fst snd] in Bk.
    pose proof (wf_sl _ _ _ HW') as Vsl'. pose proof (wf_look _ _ _ HW') as Vl'. pose proof (wf_ins _ _ _ HW') as Vins'.
    pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vl. pose proof (wf_ins _ _ _ HW) as Vins.
    destruct brk.
    { split; [exact HW'|]. split; [exact HC'|]. rewrite (Bk eq_refl). lia. }
    destruct (HL' eq_refl) as [Hlt Hle].
    destruct (Z.ltb_spec (ds_lookahead s') MIN_LOOKAHEAD) as [Hlo|Hhi]; cbn [andb].
    - destruct (negb (cs_avail_in (ds_strm s') =? 0)).
      + destruct (IH s' HW' Hlo) as (HW2 & HC2 & HL2). split; [exact HW2|].
        split; [| lia]. revert HC' HC2. unfold fw_const. intuition congruence.
      + split; [exact HW'|]. split; [exact HC' | lia].
    - split; [exact HW'|]. split; [exact HC' | lia].
  Qed.

  Lemma fill_window_high_wf' : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
  Proof.
    intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
    pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
    unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
    destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
    destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
    - destruct HW; constructor; dsred; try assumption.
      + rewrite arr_len_fill. assumption.
      + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
      + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
    - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
      destruct HW; constructor; dsred; try assumption.
      + rewrite arr_len_fill. assumption.
      + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
      + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  Qed.

  
  Lemma fill_window_loop_exhausts : forall n s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat n ->
    ds_lookahead (fill_window_loop n s ws) < MIN_LOOKAHEAD -> cs_avail_in (ds_strm (fill_window_loop n s ws)) = 0.
  Proof.
    induction n as [|n IH]; intros s HW Hl Hn; [lia|].
    rewrite fill_window_loop_step. pose proof (fill_window_body_wf ws hs s HW Hl) as B.
    pose proof (fill_window_body_break_avail s ws) as Bk.
    destruct (fill_window_body s ws) as [s' brk]. destruct B as (HW' & HC' & HL'). cbn [fst snd] in Bk.
    destruct brk; [intros _; exact (Bk eq_refl)|].
    destruct (HL' eq_refl) as [Hlt Hle].
    destruct (Z.ltb_spec (ds_lookahead s') MIN_LOOKAHEAD) as [Hlo|Hhi]; cbn [andb].
    - destruct (Z.eqb_spec (cs_avail_in (ds_strm s')) 0) as [A|A]; cbn [negb]; [intros _; exact A|].
      apply (IH s' HW' Hlo). lia.
    - intros H. lia.
  Qed.

  
  Lemma fill_window_facts : forall s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
    let s' := fill_window s in
    fw_wf ws hs s' /\ fw_const s s' /\ fw_keep s s'
    /\ ds_lookahead s <= ds_lookahead s' <= 2 * ws
    /\ cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s) - (ds_lookahead s' - ds_lookahead s)
    /\ (ds_lookahead s' < MIN_LOOKAHEAD -> cs_avail_in (ds_strm s') = 0).
  Proof.
    intros s HW Hl s'. subst s'.
    pose proof (fill_window_loop_exhausts 263%nat s HW Hl ltac:(pose proof (wf_look _ _ _ HW); unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as EX.
    pose proof (fill_window_keep s) as K. pose proof (wf_ws _ _ _ HW) as Ews.
    unfold fill_window in K |- *. rewrite Ews in K |- *.
    destruct (fill_window_loop_wf 263%nat s HW Hl) as (HW1 & HC1 & HL1).
    pose proof (fill_window_high_keep (fill_window_loop 263 s ws)) as (K2 & L2 & S2 & A2 & B2).
    split; [apply fill_window_high_wf'; exact HW1|].
    split. { revert HC1 K2. unfold fw_const, fw_keep. generalize (fill_window_loop 263%nat s ws). intros s1 HC1 K2.
             pose proof (wf_ws _ _ _ HW1) as E1. unfold fill_window_high. destruct (_ <? _); [| exact HC1]. cbv zeta.
             destruct (_ <? _); [| destruct (_ <? _)]; dsred; exact HC1. }
    split; [exact K|].
    rewrite L2, A2. split; [exact HL1|].
    split; [destruct K as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M); rewrite L2, A2 in M; lia|].
    exact EX.
  Qed.
End WF.
End RefDeflSafeW.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.






Definition fw_rest (s : deflate_state) :=
  (ds_status s, ds_pending_buf s, ds_pending_buf_size s, ds_pending_out s, ds_pending s, ds_wrap s,
   ds_gzhead s, ds_gzindex s, ds_method s, ds_last_flush s, ds_w_size s, ds_w_bits s, ds_w_mask s,
   ds_window_size s, ds_hash_size s, ds_hash_bits s, ds_hash_mask s, ds_hash_shift s,
   ds_match_length s, ds_prev_match s, ds_match_available s, ds_prev_length s,
   (ds_max_chain_length s, ds_max_lazy_match s, ds_level s, ds_strategy s, ds_good_match s, ds_nice_match s,
    ds_dyn_ltree_fc s, ds_dyn_ltree_dl s, ds_dyn_dtree_fc s, ds_dyn_dtree_dl s, ds_bl_tree_fc s, ds_bl_tree_dl s,
    ds_l_max_code s, ds_d_max_code s, ds_bl_max_code s, ds_bl_count s, ds_heap s, ds_heap_len s, ds_heap_max s,
    ds_depth s, ds_lit_bufsize s, ds_sym_next s, ds_sym_end s, ds_opt_len s, ds_static_len s, ds_matches s,
    ds_bi_buf s, ds_bi_valid s),
   (cs_input (ds_strm s), cs_out_rev (ds_strm s), cs_avail_out (ds_strm s), cs_total_out (ds_strm s),
    cs_msg (ds_strm s), cs_data_type (ds_strm s))).

Lemma fw_rest_read_buf : forall s off n, fw_rest (fst (read_buf s (RB_window off) n)) = fw_rest s.
Proof.
  intros s off n. unfold read_buf. cbv beta iota zeta. dsred.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [reflexivity|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; unfold fw_rest; dsred; reflexivity.
Qed.

Lemma fw_rest_insert : forall n s str, fw_rest (fill_window_insert n s str) = fw_rest s.
Proof.
  induction n as [|n IH]; intros s str; [reflexivity|].
  cbn -[fw_rest update_hash Z.ltb Z.eqb Z.add Z.sub Z.land arr_get arr_set wrap16 negb].
  destruct (negb (ds_insert s =? 0)); [|reflexivity].
  destruct (_ <? _); [unfold fw_rest; dsred; reflexivity|].
  rewrite IH. unfold fw_rest; dsred; reflexivity.
Qed.

Lemma fw_rest_slide_hash : forall s, fw_rest (slide_hash s) = fw_rest s.
Proof. intros s. unfold slide_hash, fw_rest. dsred. reflexivity. Qed.

Lemma fw_rest_body : forall s ws, fw_rest (fst (fill_window_body s ws)) = fw_rest s.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  set (s1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then fw_slide s ws (fw_more s) else s).
  set (m1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then wrap32 (fw_more s + ws) else fw_more s).
  assert (E1 : fw_rest s1 = fw_rest s).
  { subst s1. destruct (_ <=? _); [|reflexivity]. unfold fw_slide. rewrite fw_rest_slide_hash.
    destruct (_ <? _); unfold fw_rest; dsred; reflexivity. }
  replace (if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then (fw_slide s ws (fw_more s), wrap32 (fw_more s + ws)) else (s, fw_more s))
    with (s1, m1) by (subst s1 m1; destruct (_ <=? _); reflexivity).
  cbv beta iota zeta.
  destruct (cs_avail_in (ds_strm s1) =? 0); [exact E1|].
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as [s2 n] eqn:E2.
  pose proof (fw_rest_read_buf s1 (ds_strstart s1 + ds_lookahead s1) m1) as E2'. rewrite E2 in E2'. cbn [fst] in E2'.
  cbn [fst]. unfold fw_insert. dsred. destruct (MIN_MATCH <=? _).
  - rewrite fw_rest_insert. rewrite <- E1, <- E2'. unfold fw_rest; dsred; reflexivity.
  - rewrite <- E1, <- E2'. unfold fw_rest; dsred; reflexivity.
Qed.

Lemma fw_rest_loop : forall n s ws, fw_rest (fill_window_loop n s ws) = fw_rest s.
Proof.
  induction n as [|n IH]; intros s ws; [reflexivity|].
  cbn [fill_window_loop]. destruct (fill_window_body s ws) as [s1 b] eqn:E.
  pose proof (fw_rest_body s ws) as E'. rewrite E in E'. cbn [fst] in E'.
  destruct b; [exact E'|]. destruct (_ && _); [rewrite IH; exact E' | exact E'].
Qed.

Lemma fw_rest_high : forall s, fw_rest (fill_window_high s) = fw_rest s.
Proof.
  intros s. unfold fill_window_high.
  destruct (_ <? _); [|reflexivity]. destruct (_ <? _); [unfold fw_rest; dsred; reflexivity|].
  destruct (_ <? _); [unfold fw_rest; dsred; reflexivity | reflexivity].
Qed.

Lemma fw_rest_fill_window : forall s, fw_rest (fill_window s) = fw_rest s.
Proof. intros s. unfold fill_window. rewrite fw_rest_high, fw_rest_loop. reflexivity. Qed.





Lemma longest_match_body_ms : forall s cur cl bl nice lim se1 se,
  exists ms, fst (fst (fst (fst (fst (fst (longest_match_body s cur cl bl nice lim se1 se)))))) = set_match_start s ms.
Proof.
  intros. unfold longest_match_body.
  destruct (_ || _).
  - destruct (_ <? _); [destruct (negb _)|]; exists (ds_match_start s); symmetry; apply set_ms_self.
  - destruct (_ <? _).
    + destruct (_ <=? _); [exists cur; reflexivity|].
      destruct (_ <? _); [destruct (negb _)|]; exists cur; reflexivity.
    + destruct (_ <? _); [destruct (negb _)|]; exists (ds_match_start s); symmetry; apply set_ms_self.
Qed.

Lemma longest_match_loop_ms : forall n s cur cl bl nice lim se1 se,
  exists ms, fst (longest_match_loop n s cur cl bl nice lim se1 se) = set_match_start s ms.
Proof.
  induction n as [|n IH]; intros.
  - exists (ds_match_start s). symmetry. apply set_ms_self.
  - cbn [longest_match_loop].
    destruct (longest_match_body s cur cl bl nice lim se1 se) as [[[[[[s1 bl1] a1] a2] c1] cl1] cont] eqn:E.
    pose proof (longest_match_body_ms s cur cl bl nice lim se1 se) as [ms1 E1]. rewrite E in E1. cbn [fst] in E1.
    destruct cont.
    + destruct (IH s1 c1 cl1 bl1 nice lim a1 a2) as [ms2 E2]. rewrite E2, E1. exists ms2. apply set_ms_twice.
    + exists ms1. exact E1.
Qed.

Lemma longest_match_ms : forall s cur, exists ms, fst (longest_match s cur) = set_match_start s ms.
Proof.
  intros s cur. unfold longest_match.
  destruct (longest_match_loop _ _ _ _ _ _ _ _ _) as [s1 bl] eqn:E.
  match type of E with ?l = _ => pose proof (longest_match_loop_ms (Z.to_nat (if ds_good_match s <=? ds_prev_length s then Z.shiftr (ds_max_chain_length s) 2 else ds_max_chain_length s)) s cur
     (if ds_good_match s <=? ds_prev_length s then Z.shiftr (ds_max_chain_length s) 2 else ds_max_chain_length s)
     (ds_prev_length s) (if ds_lookahead s <? ds_nice_match s then ds_lookahead s else ds_nice_match s)
     (if ds_w_size s - MIN_LOOKAHEAD <? ds_strstart s then ds_strstart s - (ds_w_size s - MIN_LOOKAHEAD) else NIL)
     (arr_get (ds_window s) (ds_strstart s + ds_prev_length s - 1)) (arr_get (ds_window s) (ds_strstart s + ds_prev_length s))) as [ms Hms] end.
  rewrite E in Hms. cbn [fst] in Hms. exists ms. destruct (bl <=? ds_lookahead s1); cbn [fst]; exact Hms.
Qed.






Definition fp_len (s1 : deflate_state) : Z :=
  let len := wrap32 (ds_pending s1) in
  if cs_avail_out (ds_strm s1) <? len then cs_avail_out (ds_strm s1) else len.


Definition fp_tail (s1 : deflate_state) (len : Z) : deflate_state :=
  let st := ds_strm s1 in
  let st1 := cs_emit st (arr_slice (ds_pending_buf s1) (ds_pending_out s1) len) in
  let s2 := set_strm s1 st1 in
  let s3 := set_pending_out s2 (ds_pending_out s1 + len) in
  let s4 := set_strm s3 (cset_avail_out st1 (cs_avail_out st - len)) in
  let s5 := set_strm s4 (cset_total_out (cset_avail_out st1 (cs_avail_out st - len)) (wrap64 (cs_total_out st + len))) in
  let s6 := set_pending s5 (ds_pending s1 - len) in
  if ds_pending s1 - len =? 0 then set_pending_out s6 0 else s6.

Lemma flush_pending_eq : forall s,
  flush_pending s =
  (let s1 := tr_flush_bits s in
   let len := fp_len s1 in
   if len =? 0 then s1 else fp_tail s1 len).
Proof.
  intros s. unfold flush_pending, fp_len, fp_tail. cbv zeta.
  set (s1 := tr_flush_bits s). clearbody s1.
  destruct (_ =? 0) eqn:E0; [reflexivity|].
  destruct s1; cbn -[Z.sub Z.add Z.eqb wrap64 wrap32 arr_slice cs_emit Z.ltb].
  destruct ds_strm; cbn -[Z.sub Z.add Z.eqb wrap64 wrap32 arr_slice Z.ltb].
  destruct (_ =? 0); reflexivity.
Qed.
