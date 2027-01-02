(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeI6.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 3500 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)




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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefCrc32_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefAdler_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefFlushBlk13.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTrStored_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefSendTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTrFlushBits_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored5.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored7.RefDeflStored3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflStored7.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored7.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflStored8.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflStored9 () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_block_startC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;set_matchesK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface9arr_sliceC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk3MINC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm00K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>RefDeflStored67st_wupd".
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
Local Notation SP := (sp - 128).
Local Notation MB := (MBv ds).






Lemma sl_fix_facts : forall s,
  ds_strstart (sl_fix s) = ds_strstart s /\ ds_window (sl_fix s) = ds_window s /\ ds_strm (sl_fix s) = ds_strm s
  /\ ds_insert (sl_fix s) = (if ds_strstart s <? ds_insert s then ds_strstart s else ds_insert s)
  /\ ds_w_size (sl_fix s) = ds_w_size s /\ ds_block_start (sl_fix s) = ds_block_start s
  /\ ds_matches (sl_fix s) = (if ds_matches s <? 2 then ds_matches s + 1 else ds_matches s).
Proof.
  intros s. unfold sl_fix. destruct (ds_matches s <? 2); dsred; destruct (ds_strstart s <? ds_insert s); dsred; repeat split; reflexivity.
Qed.





Lemma tlen_eq : forall have left, tlen have left = MIN left have.
Proof. intros have left. unfold tlen, MIN. destruct (Z.ltb_spec left have); destruct (Z.ltb_spec have left); lia. Qed.

Lemma fin_last_range : forall s f, 0 <= fin_last s f <= 1.
Proof. intros s f. unfold fin_last. destruct ((f =? Z_FINISH) && (cs_avail_in (ds_strm s) =? 0) && (fin_len s =? wrap32 (ds_strstart s - ds_block_start s))); lia. Qed.

Lemma bs_code_last : forall last, 0 <= last <= 1 ->
  last * 2 ^ 1 = bs_code (if negb (last =? 0) then finish_started else need_more).
Proof. intros last H. assert (last = 0 \/ last = 1) as [->| ->] by lia; reflexivity. Qed.





Lemma st_fillw_facts : forall s n, 0 < n <= cs_avail_in (ds_strm s) ->
  ds_strstart (st_fillw s n) = ds_strstart s + n /\ ds_high_water (st_fillw s n) = ds_high_water s.
Proof.
  intros s n Hn. unfold st_fillw, read_buf.
  replace (negb (n =? 0)) with true by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
  cbv zeta. rewrite (rb_len_eq n (cs_avail_in (ds_strm s)) Hn).
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv iota beta. dsred. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; split; reflexivity.
Qed.

Lemma st_wupd_facts : forall s u,
  ds_high_water (st_wupd s u) = ds_high_water s /\ ds_strm (st_wupd s u) = ds_strm s.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflStored9 ()) [] "p%1p%2p'2g0000S10g001TS11g0022g002Pf0g002mS12O2O1g003KS13Q13g003kS14g004FS15Q11g004`S16Q13Q10f0g006BS17Q13Q10g007fS18g008CS19f3O1f2O2g009aS1:g00;@S1;g00<aS1<g00>@S1=f3g00?`S1>g00@>g00@cS1?O1O1S1@O2S1Ag00AHS1BQ11g00B^S1CQ1AO1Q12g00D<S1DQ11g00ETS1Eg00G1S1FQ1AO1S1GO1g00HMS1Hg00HjS1IQ1GO1Q19Q1AO1S1JO2Q1JO4O4O2S1KQ19Q1KO1O2S1Lg00JIS1MQ1LO1O2S1NQ1:Q1;Q1<Q13Q10Q18Q1Hg00KiS1Of3O1Q1Mf3O1O2f2O2S1PQ13Q10g00MLS1QQ1MQ13Q10Q1Qg00MiS1RQ1<Q1;f3Q1HQ1Mf3O1Q19f3O1O2O2S1Sg00OHS1TQ11Q1CQ1SO1S1UQ12Q1UQ19Q1SO1Q1MQ1SO1O6O2S1VO1S1WQ1@O2Q1=Q1Vg00P_S1XQ1WQ1>Q1?O1O2O2Q1Vn0100000020101S1YO1S1Zg00Q<S1[Q1YO1O2Q1:Q1YQ1ZO2Q1Yn0100000020101f3n0100000020100S1\Q1BQ11Q1CQ1\O1Q1MQ1\O1Q1DQ11Q1EQ1FQ1\O1S1]O1Q1HQ1IQ1]O1f2O2f2O4O4O2S1^Q1XQ1MQ1^O1f2O2O2S1_Q1XQ1[Q1_O1S1`g00RZS1af2g00T0S1bQ1HQ19Q1_O1Q1`O2O1O2O2O2n0100000020101S1cQ1MQ1cO1O2f3n0100000020100S1dO1Q16f3O1O3Q15g00UES1eQ1FQ1dO1Q1Ff3O1O3O2f0Q18Q19f2O1f1O2Q13Q13Q14Q15Q11Q16Q17Q13Q10f0Q1:Q1;Q1<Q1=f4Q1@O2S1fQ1BQ11Q1CQ1fO1Q12Q1DQ11Q1EQ1FQ1fO1S1gO1Q1HQ1IQ1gO1Q19Q1fO1S1hO2Q1hO4O4O2S1iQ19Q1iO1O2S1jQ1MQ1jO1O2Q1:Q1;Q1<Q13Q10Q18Q1HQ1Of4O1Q1Mf4O1O2f3O2Q13Q10Q1QQ1MQ13Q10Q1QQ1RQ1<Q1;f4Q1HQ1Mf4O1Q19f4O1O2O2S1kQ1TQ11Q1CQ1kO1S1lQ12Q1lQ19Q1kO1Q1MQ1kO1O6O2S1mO1S1nQ1@O2Q1=Q1mQ1XQ1nQ1>Q1?O1O2O2Q1mn0100000020101S1oO1S1pQ1[Q1oO1O2Q1:Q1oQ1pO2Q1on0100000020101S1qf4n0100000020100S1rQ1BQ11Q1CQ1rO1Q1MQ1rO1Q1DQ11Q1EQ1FQ1rO1S1sO1Q1HQ1IQ1sO1f3O2f3O4O4O2S1tQ1XQ1MQ1tO1f3O2O2S1uQ1XQ1[Q1uO1S1vQ1af3Q1bQ1HQ19Q1uO1Q1vO2O1O2O2O2n0100000020101S1wQ1MQ1wO1O2S1xO1Q16f4O1O3Q15Q1eQ1FQ1xO1Q1Ff4O1O3O2f0g00VaS1yQ15Q11Q16f3O1Q16f3O1O3Q15Q1eQ1Ff3O1Q1Ff3O1O3g00W<S1zQ11Q16f3O1O2Q1zQ1eQ1Ff3O1O2O4Q14Q15Q11Q16Q17Q1NQ1MQ1NO1O2S1{O1Q16f3O1O3Q15Q1eQ1FQ1{O1Q1Ff3O1O3O2eQ1PQ13Q13Q14Q15Q11Q16Q17Q1:Q1;Q1<Q13Q10f0Q13Q10Q1QQ1MQ13Q10Q1QQ1RQ1<Q1;f5Q1HQ1Mf5O1Q19f5O1O2S1|O2S1}Q1TQ11Q1CQ1}O1S1~Q12Q1~Q19Q1}O1Q1MQ1}O1O6O2S20O1S21Q1@O2Q1=Q20Q1XQ21Q1>Q1?O1O2O2Q20n0100000020101S22O1S23Q1[Q22O1O2Q1:Q22Q23O2Q22n0100000020101f5n0100000020100S24Q1BQ11Q1CQ24O1Q1MQ24O1Q1DQ11Q1EQ1FQ24O1S25O1Q1HQ1IQ25O1f4O2f4O4O4O2S26Q1XQ1MQ26O1f4O2O2S27Q1XQ1[Q27O1S28Q1af4Q1bQ1HQ19Q27O1Q28O2O1O2O2O2S29Q1MQ29O1O2S2:O1Q16f5O1O3Q15Q1eQ1FQ2:O1Q1Ff5O1O3O2f0Q1QQ1Rf4O1Q1@O2Q13Q13Q14Q15Q11Q16Q13Q10Q1QQ1MQ13Q10f0Q1=Q1<Q1;f6Q1HQ1Mf6O1Q19f6O1O2S2;O2Q1TQ11Q1Cf6O1Q12Q1Cf6O1Q19f6O1Q2;O6O2S2<Q1XQ1Rf6O1Q1>Q1?O1O2O2S2=Q2<n0100000020000S2>O1S2?Q1[Q2>O1O2Q1:Q2>Q2?O2Q2>n0100000020101S2@O1Q16f6O1O3Q15Q1eQ1FQ2@O1Q1Ff6O1O3O2f0Q1QQ1|Q1[f5O1O2S2AQ13Q13Q14Q15Q11Q16Q13Q10f0Q1:Q1=Q1<Q1;f7Q1HQ1Mf7O1Q19f7O1O2S2BO2Q1TQ11Q1Cf7O1Q12Q1Cf7O1Q19f7O1Q2BO6O2S2CQ1XQ1Rf7O1Q1>Q1?O1O2O2S2DQ2BO2Q2Dn0100000020000S2EO1Q16f7O1O3Q15Q1eQ1FQ2EO1Q1Ff7O1O3O2f0Q1yQ15Q11Q16f6O1Q16f6O1O3Q15Q1eQ1Ff6O1Q1Ff6O1O3Q1zQ11Q16f6O1O2Q1zQ1eQ1Ff6O1O2O4S2FQ14Q15Q11Q16Q1:Q2=Q2;O2S2GO1Q16f6O1O3Q15Q1eQ1FQ2GO1Q1Ff6O1O3O2eQ2FQ14Q15Q11Q16Q2=O1Q16f6O1O3Q15Q1eQ1FQ2=O1Q1Ff6O1O3O2ei201bn0112001020101pB2120Q14Q15Q11Q16Q13Q10Q1QQ1MQ1=Q1<Q1}Q1TQ11Q1Cf5O1Q12Q1Cf5O1Q19f5O1Q1|O6O2S2HQ1XQ1Rf5O1Q1>Q1?O1O2O2S2IO1S2JQ1[Q2IO1O2Q1:Q2IQ2JO2Q2In0100000020100S2KO1Q16f5O1O3Q15Q1eQ1FQ2KO1Q1Ff5O1O3O2eQ2AQ13Q13Q14Q15Q11Q16Q13Q10f0Q1:Q2CQ2BO2Q2Cn0100000020000S2LO1Q16f7O1O3Q15Q1eQ1FQ2LO1Q1Ff7O1O3O2f0Q2FQ14Q15Q11Q16Q1:Q2<Q2;O2S2MO1Q16f6O1O3Q15Q1eQ1FQ2MO1Q1Ff6O1O3O2eQ2FQ14Q15Q11Q16Q2<O1Q16f6O1O3Q15Q1eQ1FQ2<O1Q1Ff6O1O3O2en0112001020101pB2120Q14Q15Q11Q16Q13Q10Q1QQ1MQ2HO1S2NQ1[Q2HO1O2Q1:Q2HQ2NO2Q2Hn0100000020100S2OO1Q16f5O1O3Q15Q1eQ1FQ2OO1Q1Ff5O1O3O2en0112001020101pB2120Q14Q15Q11Q16Q17Q1:Q1;Q1<Q1qQ1BQ11Q1CQ1qO1Q1MQ1qO1Q1DQ11Q1EQ1FQ1qO1S2PO1Q1HQ1IQ2PO1f3O2f3O4O4O2S2QQ1XQ1MQ2QO1f3O2O2S2RQ1XQ1[Q2RO1S2SQ1af3Q1bQ1HQ19Q2RO1Q2SO2O1O2O2O2S2TQ1MQ2TO1O2S2UO1Q16f4O1O3Q15Q1eQ1FQ2UO1Q1Ff4O1O3O2S2VeQ2VeQ1yQ15Q11Q16f4O1Q16f4O1O3Q15Q1eQ1Ff4O1Q1Ff4O1O3Q1zQ11Q16f4O1O2Q1zQ1eQ1Ff4O1O2O4Q14Q15Q11Q16Q17Q1:Q1;Q1<f4Q1BQ11Q1Cf4O1Q1Mf4O1Q1DQ11Q1EQ1Ff4O1O1Q1HQ1IQ1Ff4O1O1f3O2f3O4O4O2S2WQ1XQ1MQ2WO1f3O2O2S2XQ1XQ1[Q2XO1S2YQ1af3Q1bQ1HQ19Q2XO1Q2YO2O1O2O2O2S2ZQ1MQ2ZO1O2S2[O1Q16f4O1O3Q15Q1eQ1FQ2[O1Q1Ff4O1O3O2S2\eQ2\en0112001020101pB2120n0112001020101pB2120Q1yQ15Q11Q16f2O1Q16f2O1O3Q15Q1eQ1Ff2O1Q1Ff2O1O3Q1zQ11Q16f2O1O2Q1zQ1eQ1Ff2O1O2O4n0112001020100pB2120Q14Q15Q11Q16g00WVf1f0O2S2]O1Q16f1O1O3Q15Q1eQ1FQ2]O1Q1Ff1O1O3O2ei211upB0121i221spB0122o").
Qed.

Lemma hw_st_facts : forall s,
  ds_strstart (hw_st s) = ds_strstart s /\ ds_block_start (hw_st s) = ds_block_start s /\ ds_strm (hw_st s) = ds_strm s
  /\ ds_window_size (hw_st s) = ds_window_size s /\ ds_w_size (hw_st s) = ds_w_size s.
Proof. intros s. unfold hw_st. destruct (_ <? _); dsred; repeat split; reflexivity. Qed.

Lemma fmin_range : forall have ai, 0 <= have -> 0 <= ai -> 0 <= fmin have ai <= have /\ fmin have ai <= ai.
Proof. intros have ai Hh Ha. unfold fmin. destruct (Z.ltb_spec ai have); lia. Qed.

End Walk.
