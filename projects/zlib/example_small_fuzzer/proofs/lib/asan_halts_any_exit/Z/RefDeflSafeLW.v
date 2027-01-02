(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeLW.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 4 of its 314 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require SendModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.SendModel.RefDeflSafeL1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflFastM.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflFastM.RefDeflSafeW.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeLW () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_windowK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertI47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5ZProg3blkI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeLW3fwGC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz?slide_hash_loopC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_prevC47Corelib4Init5Logic8f_equal2K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_self_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_window_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_prev_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_head_blkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateStateBds_pending_buf_blkC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_inputK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init5Logic8eq_transC57Corelib7BinNums6IntDef1Z3subC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeLWAwrap32_sub_wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel8fw_slideI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel5fw_wf00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeLW3FWX00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_maskC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_hash_shiftC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadC56Stdlib6ZArith6BinInt1Z3powC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8ds_ins_hC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8cs_adlerC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel=RefDeflSafeL15CHAINC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel=RefDeflSafeL1@CHAIN_slide_hashC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz:slide_hashC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel=RefDeflSafeL1:CHAIN_sameC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes6option02C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefDeflSafeLW3FWX01I47Corelib4Init5Logic2ex00I47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z4landK46Stdlib9micromega=RingMicromega3Op205".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Definition fwG (s : deflate_state) :=
  ((ds_w_size s, ds_hash_size s, ds_lit_bufsize s,
    (ds_self_blk s, ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s)),
   ds_strstart s - ds_block_start s,
   cs_next_in (ds_strm s) + cs_avail_in (ds_strm s),
   cs_input (ds_strm s),
   wrap32 (ds_strstart s - ds_match_start s)).

Lemma fwG_read_buf : forall s off n, fwG (fst (read_buf s (RB_window off) n)) = fwG s.
Proof.
  intros s off n. unfold read_buf. cbv beta iota zeta. dsred.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [reflexivity|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; unfold fwG; dsred; cbn [cs_next_in cs_avail_in cs_input];
    (apply (f_equal2 pair); [apply (f_equal2 pair); [apply (f_equal2 pair); [apply (f_equal2 pair); [reflexivity | try reflexivity; lia] | lia] | reflexivity] | reflexivity]).
Qed.

Lemma fwG_insert : forall n s str, fwG (fill_window_insert n s str) = fwG s.
Proof.
  induction n as [|n IH]; intros s str; [reflexivity|].
  cbn -[fwG update_hash Z.ltb Z.eqb Z.add Z.sub Z.land arr_get arr_set wrap16 negb].
  destruct (negb (ds_insert s =? 0)); [|reflexivity].
  destruct (_ <? _); [unfold fwG; dsred; reflexivity|].
  rewrite IH. unfold fwG; dsred; reflexivity.
Qed.

Lemma wrap32_sub_wrap32 : forall a b, wrap32 (a - wrap32 b) = wrap32 (a - b).
Proof. intros a b. rewrite !wrap32_mod. apply Zminus_mod_idemp_r. Qed.

Lemma fwG_slide : forall s ws more, fwG (fw_slide s ws more) = fwG s.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefDeflSafeLW ()) [] "p%1p%2p'2g0000S10g001TS11Q11g0022g002OS12g003oS13g005SS14g0074S15g008XS16f2g00:7S17Q11g00;NS18f2O1g00<lS19Q18f2O1f1g00=JS1:g00>_S1;f1f0O2O1O6O2S1<Q1:Q1;g00?<S1=Q1<O1f1O2O1O2S1>Q1;Q12Q1>O1f1O2O2S1?Q1;g00@_S1@Q1?O1f1O2O2S1AO1g00BBQ1AO1O2g00C`S1BQ1Bg00D@S1Cg00DZS1DQ1DQ1DQ1DQ1DQ1DQ1DQ11Q11O2S1EQ11O2S1FQ1DQ1DQ1DQ1Dg00E:S1Gg00FKS1HQ1GO1O2S1IQ1HQ1GO1O2S1JQ1HQ1GO1O2S1KQ1HQ1GO1O2S1LO2S1MQ11O2S1NQ11O2S1Og00FmS1PO2S1QQ11O2S1Rg00H?S1Sg00IXS1Tg00K5S1UQ1BQ10f0g00LRS1VQ13Q14Q15Q16f4Q17Q11Q18f4O1Q19Q18f4O1f3Q1:Q1;f3f2O2O1O6O2S1WQ1:Q1;Q1=Q1WO1f3O2O1O2S1XQ1;Q12Q1XO1f3O2O2S1YQ1;Q1@Q1YO1f3O2O2S1ZQ12Q1ZO1O2Q1Zn0100000020101S1[g00N1S1\g00ORS1]g00P2S1^Q1[O1S1_O1g00QSS1`Q1[O1Q1_g00RoS1aQ1[O1S1bO4O2S1cQ1\Q1]Q1bO1g00TMS1dQ1cO1Q1bQ1bO4O2O1Q1Sf4O1O3f0g00UiS1eQ1QQ11Q1Rg00VGS1fQ1QQ11O2Q1fQ1OQ1PQ1fQ1NQ11Q1fQ1MQ11Q1fQ1FQ1LQ1fQ1EQ11Q1fQ11Q11Q1af3O1Q1^f3O1O4g00VgS1gf3O1O4Q1fQ1KQ1HQ1GO1Q1fQ1JQ1HQ1GO1Q1fQ1IQ1HQ1GO1Q1fQ1GQ1HQ1GO1g00XJS1hf3O1g00YjS1if3O1O4g00[LS1jf3O1O4g00\lS1kf3O1O4g00^LS1lf3O1O4O4S1mQ1;Q1;Q12f3O1f2O2S1nQ1;Q1@f3O1f2O2O2S1oO4S1pg00`3S1qg00`PS1rg00aoS1sf3O1O1g00cKS1tQ1sf3O1O1O2S1uO4S1vg00dkS1wQ1sf3O1O1S1xO4Q1fQ1OQ1PQ1fQ1NQ11Q1fQ1MQ11Q1mQ1;Q12f3O1Q1@f3O1O2S1yO4S1zQ1uO4S1{Q1xO4S1|Q1:Q1;Q1nQ1:Q1;Q1=f3O1f2O2S1}O1O2O1S1~Q1:Q1;Q12f3O1Q1=f3O1O2S20O1S21Q1eQ1OQ1PQ1QQ1fQ1OQ1PO2Q1vQ1{Q1xQ1xQ1eQ1NQ11Q1OQ1fQ1NQ11O2Q1pQ1zQ1uQ1uQ1eQ1MQ11Q1NQ1fQ1MQ11O2Q1mQ1mQ1oQ1yg00fHS22Q1MQ1mO2Q11Q11Q11g00fbg00gBS23O1g00gnQ23O1g00hNQ11g00hlS24Q11f2O2f1Q24Q11f3O2O4g00iJQ11O1g00ihg00jLS25Q11O1g00k7g00kVS26Q26g00l6S27g00lVQ11g00mAS28Q11Q28Q11g00mdS29Q11g00nGS2:O2S2;Q29Q11g00nlQ2:O1O2S2<O3Q28Q11Q29Q11g00oQQ2:O1O2S2=Q2<O3O3g0106Q28Q11Q2;Q2=O3O4g010]O7g011=Q25Q11O1Q27O2g011_f0f2Q22Q1Bg012QS2>O2Q1CQ1Bg0131f0f2O2Q2>O3dg013]Q11Q19f1O3O4i204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__x2pB0124i254__x3pB0125S2?Q11Q11Q11Q1CQ11Q1;Q1;f0f1O2Q1;f2f1O2S2@O2Q1;f0f2O2O3pB1123pB1124pB1125S2Af0Q1@f4O1f3Q12f4O1O3i267__arithpB2126O:Q22Q11Q1uO2O:Q22Q1PQ1xO2O:g014<Q11Q1:Q1;Q1nQ1}O2S2BO1Q11Q1CQ11f0Q1:Q1;Q12f4O1Q1=f4O1O2S2CO1O3i271zpB0127Q2?Q2Af0Q1=f4O1f3Q12f4O1O3pB2126Q1CQ11Q2BQ20O3Q1CQ11Q1;Q1;Q12f4O1f3O2Q1;Q1=f4O1f3O2O2Q2CO3g014ZQ11Q1:g0158S2DQ2DQ12f5O1f4O2Q2DQ1=f5O1f4O2O2S2EO1S2FQ2FQ1:Q2DQ12f5O1Q1=f5O1O2S2GO1g015WS2HQ11Q11pB1127Q11Q11Q11pB1127f0Q2DQ2DQ12f6O1f5O2Q2DQ1=f6O1f5O2O2O1i281fpB0128Q1:Q1:Q22Q11Q11pB1127Q1:O2O6Q2HQ11Q11Q1:Q2EQ2Gf0O6O6i291HpB0129f0O1pB2129Q1~g0164Q1nQ1}O2O6O:S2IQ1CQ1RQ1fQ1QQ11Q1fQ1OQ1PQ1fQ1NQ11Q1fQ1MQ11Q1fQ1FQ1LQ1fQ1EQ11Q1fQ11Q11Q1aQ1TQ1UQ1VQ13Q14Q15Q16f3Q17Q11Q18f3O1Q19Q18f3O1f2Q1:Q2@O1O6O2S2JQ1:Q1;Q1=Q2JO1f2O2O1O2S2KQ1;Q12Q2KO1f2O2O2S2LQ1;Q1@Q2LO1f2O2O2S2MQ12Q2MO1O2S2NQ1\Q1]Q1^Q2NO1S2OO1Q1`Q2NO1Q2OQ1aQ2NO1S2PO4O2S2QQ1\Q1]Q2PO1Q1dQ2QO1Q2PQ2PO4O2S2RO1Q1^Q2RO1O4Q1gQ2RO1O4Q1fQ1KQ1HQ1GO1Q1fQ1JQ1HQ1GO1Q1fQ1IQ1HQ1GO1Q1fQ1GQ1HQ1GO1Q1hQ2RO1Q1iQ2RO1O4Q1jQ2RO1O4Q1kQ2RO1O4Q1lQ2RO1O4O4Q1;Q12Q2RO1S2SQ1@Q2RO1O2O4Q1qQ1rQ1sQ2RO1S2TO1Q1tQ2TO1O2O4Q1wQ2TO1O4Q1:Q1;Q2SQ1=Q2RO1O2O1O4Q1fQ1QQ11Q1|Q21O4S2UO3eQ1CQ1RQ1SQ2RO1Q1Sf3O1O3eQ2IQ1CQ1RQ1fQ1QQ11Q1fQ1OQ1PQ1fQ1NQ11Q1fQ1MQ11Q1fQ1FQ1LQ1fQ1EQ11Q1fQ11Q11Q1aQ1TQ1UQ2MQ1\Q1]Q1^Q2MO1S2VO1Q1`Q2MO1Q2VQ1aQ2MO1S2WO4O2S2XQ1\Q1]Q2WO1Q1dQ2XO1Q2WQ2WO4O2S2YO1Q1^Q2YO1O4Q1gQ2YO1O4Q1fQ1KQ1HQ1GO1Q1fQ1JQ1HQ1GO1Q1fQ1IQ1HQ1GO1Q1fQ1GQ1HQ1GO1Q1hQ2YO1Q1iQ2YO1O4Q1jQ2YO1O4Q1kQ2YO1O4Q1lQ2YO1O4O4Q1;Q12Q2YO1S2ZQ1@Q2YO1O2O4Q1qQ1rQ1sQ2YO1S2[O1Q1tQ2[O1O2O4Q1wQ2[O1O4Q1:Q1;Q2ZQ1=Q2YO1O2O1O4Q2UO3eQ1CQ1RQ1SQ2YO1Q1Sf3O1O3ei2:1bn0112:01020101pB212:Q1CQ1RQ1Sg017[f2f1f0O3O1Q1Sf2O1O3ei2;4morepB012;i2<2wspB012<i2=1spB012=o").
Qed.

Lemma fwG_body : forall s ws, fwG (fst (fill_window_body s ws)) = fwG s.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  set (s1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then fw_slide s ws (fw_more s) else s).
  set (m1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then wrap32 (fw_more s + ws) else fw_more s).
  assert (E1 : fwG s1 = fwG s) by (subst s1; destruct (_ <=? _); [apply fwG_slide | reflexivity]).
  replace (if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then (fw_slide s ws (fw_more s), wrap32 (fw_more s + ws)) else (s, fw_more s))
    with (s1, m1) by (subst s1 m1; destruct (_ <=? _); reflexivity).
  cbv beta iota zeta.
  destruct (cs_avail_in (ds_strm s1) =? 0); [exact E1|].
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as [s2 n] eqn:E2.
  pose proof (fwG_read_buf s1 (ds_strstart s1 + ds_lookahead s1) m1) as E2'. rewrite E2 in E2'. cbn [fst] in E2'.
  cbn [fst]. unfold fw_insert. dsred. destruct (MIN_MATCH <=? _).
  - rewrite fwG_insert. rewrite <- E1, <- E2'. unfold fwG; dsred; reflexivity.
  - rewrite <- E1, <- E2'. unfold fwG; dsred; reflexivity.
Qed.

Lemma fwG_loop : forall n s ws, fwG (fill_window_loop n s ws) = fwG s.
Proof.
  induction n as [|n IH]; intros s ws; [reflexivity|].
  rewrite fill_window_loop_step. destruct (fill_window_body s ws) as [s1 b] eqn:E.
  pose proof (fwG_body s ws) as E'. rewrite E in E'. cbn [fst] in E'.
  destruct b; [exact E'|]. destruct (_ && _); [rewrite IH; exact E' | exact E'].
Qed.

Lemma fwG_high : forall s, fwG (fill_window_high s) = fwG s.
Proof.
  intros s. unfold fill_window_high.
  destruct (_ <? _); [|reflexivity]. destruct (_ <? _); [unfold fwG; dsred; reflexivity|].
  destruct (_ <? _); [unfold fwG; dsred; reflexivity | reflexivity].
Qed.

Lemma fwG_fill_window : forall s, fwG (fill_window s) = fwG s.
Proof. intros s. unfold fill_window. rewrite fwG_high, fwG_loop. reflexivity. Qed.

Lemma fwG_fields : forall s s', fwG s' = fwG s ->
  (ds_w_size s', ds_hash_size s', ds_lit_bufsize s', (ds_self_blk s', ds_window_blk s', ds_prev_blk s', ds_head_blk s', ds_pending_buf_blk s'))
  = (ds_w_size s, ds_hash_size s, ds_lit_bufsize s, (ds_self_blk s, ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s))
  /\ ds_strstart s' - ds_block_start s' = ds_strstart s - ds_block_start s
  /\ cs_next_in (ds_strm s') + cs_avail_in (ds_strm s') = cs_next_in (ds_strm s) + cs_avail_in (ds_strm s)
  /\ cs_input (ds_strm s') = cs_input (ds_strm s)
  /\ wrap32 (ds_strstart s' - ds_match_start s') = wrap32 (ds_strstart s - ds_match_start s).
Proof.
  intros s s' E. unfold fwG in E.
  apply pair_equal_spec in E; destruct E as [E E5].
  apply pair_equal_spec in E; destruct E as [E E4]. apply pair_equal_spec in E; destruct E as [E E3].
  apply pair_equal_spec in E; destruct E as [E1 E2]. repeat split; assumption.
Qed.





Record FWX (s : deflate_state) : Prop := {
  fx_chain : CHAIN s (ds_strstart s - 1) (ds_strstart s - 1);
  fx_insh : 0 <= ds_ins_h s < 65536;
  fx_ins : ds_insert s <= ds_w_size s;
  fx_hw : ds_high_water s <= ds_window_size s;
  fx_ad : 0 <= cs_adler (ds_strm s) < 2 ^ 64 }.

Section WF.
  Variables ws hs : Z.

  
  Variable wk : Z.
  Hypothesis Hwk : 0 <= wk /\ ws = 2 ^ wk.

  Lemma FWX_same : forall s s', FWX s ->
    ds_head s' = ds_head s -> ds_prev s' = ds_prev s -> ds_hash_size s' = ds_hash_size s -> ds_w_size s' = ds_w_size s ->
    ds_w_mask s' = ds_w_mask s -> ds_strstart s' = ds_strstart s -> ds_ins_h s' = ds_ins_h s -> ds_insert s' <= ds_insert s ->
    ds_high_water s' = ds_high_water s -> ds_window_size s' = ds_window_size s -> ds_strm s' = ds_strm s -> FWX s'.
  Proof.
    intros s s' X E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11. destruct X. constructor.
    - rewrite E6. apply (CHAIN_same s s'); assumption.
    - rewrite E7. assumption.
    - rewrite E4. lia.
    - rewrite E9, E10. assumption.
    - rewrite E11. assumption.
  Qed.

  Lemma FWX_same' : forall s s', FWX s ->
    ds_head s' = ds_head s -> ds_prev s' = ds_prev s -> ds_hash_size s' = ds_hash_size s -> ds_w_size s' = ds_w_size s ->
    ds_w_mask s' = ds_w_mask s -> ds_strstart s' = ds_strstart s -> 0 <= ds_ins_h s' < 65536 -> ds_insert s' <= ds_insert s ->
    ds_high_water s' = ds_high_water s -> ds_window_size s' = ds_window_size s -> ds_strm s' = ds_strm s -> FWX s'.
  Proof.
    intros s s' X E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11. destruct X. constructor.
    - rewrite E6. apply (CHAIN_same s s'); assumption.
    - exact E7.
    - rewrite E4. lia.
    - rewrite E9, E10. assumption.
    - rewrite E11. assumption.
  Qed.

  Lemma FWX_slide : forall s more, fw_wf ws hs s -> FWX s -> ws + (ws - 262) <= ds_strstart s -> FWX (fw_slide s ws more).
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefDeflSafeLW ()) [] "p%1p%2p%3p%4p'2g0000S10g001TS11g0198S12p,2wsp,2hsf1O3g01:TS13f2O1g01;oS14g00`3S15p,2wsg00>_S16p,2wsg01<KS17g00nlS18g00oQS19Q19Q18Q18Q18Q18Q18g00nGS1:O1O1S1;O1O1O1S1<O1O1O1O1O2O2g002OS1=f3O1O2f2Q12p,2wsp,2hsf4O3Q12p,2wsp,2hsf5Q13g017[S1>f6p,2wsf5O3O1f3g00D@S1?Q11g00RoS1@fQO1p,2wsO3g01<iS1AQ14Q17Q18Q18Q18Q18Q1<O1S1BO1O1S1CO1S1DO1p,2wsO2Q14p,2wsQ17Q18Q18Q18Q18Q18Q18Q1DO1O1O1O1O1O1S1EO1O2O2Q1?Q11g01=DS1FQ11g00;NS1GfSO1O2g01>ZQ17Q18Q1:O1O1S1Hp,2wsO2S1IO3Q1?Q11g01?7S1JfTO1Q1IO3Q1?Q11Q1FQ11g00TMS1KfUO1O2p,2wsO3Q1?Q11g01@ZS1LfVO1Q16p,2wsQ17Q1:O1O2S1MO3Q1?Q11g00P2S1NfWO1p,2hsO3Q1AQ14Q17Q1:O1p,2hsO2Q14p,2hsQ17Q18Q1EO1O1S1OO2S1PO2Q1?Q11Q1FQ11g00QSS1QfYO1O2p,2hsO3Q1?Q11g01B8fZO1Q16p,2hsQ17Q1:O1O2O3Q1AQ14g00<lS1Rg01CYS1Sf[O1O2g01E;S1TQ1Sf[O1Q17Q1<O1S1UO2O2Q1AQ14Q1Rg00BBS1Vf\O1O2Q14Q1Vf\O1Q1=f\O1O2O2Q14Q1Rg01EWS1Wf]O1O2Q14Q15Q1=f^O1Q1Wf^O1O2Q1IO2Q1AQ14Q1Rg00?<S1Xf_O1O2Q1TQ1Xf_O1g01G8S1YQ1HQ1UO2S1ZO2O2Q1AQ14Q1Rg01GUS1[f`O1O2Q1TQ1[f`O1Q1ZO2O2Q1AQ14Q1Rg01I2S1\faO1O2Q1TQ1\faO1Q1YQ1HQ17Q1BO1S1]O2S1^O2O2Q14Q1Rg00`PS1_g00aoS1`fbO1O1O2Q1AQ14Q1Rg00cKS1aQ1`fcO1O1S1bO2Q1TQ1bQ1ZO2O2Q14Q15Q1_Q1`fdO1O1Q1aQ1`fdO1O1O2Q1FQ11g00dkS1cQ1`fdO1O1O2O2Q1AQ14Q1Rg01JTQ1`feO1O1S1dO2Q1TQ1dQ1^O2O2Q1AQ14Q1Rg01L4S1effO1O2Q14Q1effO1Q1HO2O2Q1?Q11Q1efgO1Q17Q1:O1O3Q1AQ14Q1Rg01MPS1fQ1`fhO1O1S1gO2Q1TQ1gQ1^O2O2pB1000Q1?Q11Q1efhO1Q1HO3Q1AQ14Q1RQ1fQ1`fiO1O1S1hO2Q1TQ1hQ1^O2O2pB1000Q11Q1AQ14Q1Rf0O2S1iQ1Tf0Q1IO2O2Q1AQ14Q1Rg01NmS1jQ11Q1GfkO1f1O3S1kO2Q1TQ1kQ17Q1CO1S1lO2O2pB1000i201ipB1120Q11Q1AQ1iQ1Tf0p,2wsO2O2S1mQ1AQ14Q1RQ1jQ11Q1KflO1f1O3S1nO2Q1TQ1nQ1OO2O2pB1000pB1120Q11Q1AQ1iQ1Tf0p,2hsO2O2S1oQ1AQ14Q1RQ1jQ11Q1QfmO1f1O3S1pO2Q1TQ1pQ1OO2O2pB1000pB1120Q11Q1AQ1iQ1Tf0Q1FQ11Q1cQ1`fmO1O1O2O2O2Q1AQ14Q1RQ1jQ11Q1cQ1`fnO1O1f1O3S1qO2Q1TQ1qQ1lO2O2pB1000pB1120Q13fmQ13Q1>fnp,2wsfmO3O1fjg01PCS1rfrQ16Q1=frO1Q17Q1:O1O2S1sQ1sO3Q1AQ14Q1RQ1[fsO1O2Q1TQ1[fsO1Q1OO2O2Q14Q1VftO1Q1@ftO1O2Q14Q1\fuO1Q1JfuO1O2Q1AQ14Q1RQ1fQ1`fvO1O1S1tO2Q1TQ1tQ1^O2O2g003oS1ug005SS1vg0074S1wg008XS1xfwg00:7S1yQ11Q1GfwO1Q1RQ1GfwO1p,2wsg00=JS1zQ16p,2wsfvO2O1O6O2Q1zQ16Q1XfwO1p,2wsO2O1O2Q16Q1=fwO1p,2wsO2O2Q16g00@_S1{fwO1p,2wsO2O2Q10g01Qhf0Q16Q1=fxO1Q17Q1:O1O2S1|Q1|p,2wkO4Q1rf0Q1|Q1|O3Q1?Q11Q1@f1O1Q1YQ1Hp,2wkO2S1}O3Q14Q1Rp,2wkO2S1~Q1?Q11Q1Lf3O1Q16Q1@f3O1Q17Q1:O1O2O3Q1?Q11Q1FQ11Q1Kf4O1O2Q1@f4O1O3Q1?Q11Q1FQ11Q1Qf5O1O2Q1Nf5O1O3Q14Q1RQ1Nf6O1O2Q11Q1AQ1iQ1Tf0Q1Nf8O1O2O2Q1AQ14Q1RQ1jQ11Q1Qf9O1f1O3S20O2Q1TQ20Q1OO2O2pB1000pB1120Q11Q1AQ1iQ1Tf0Q1@f9O1O2O2Q1AQ14Q1RQ1jQ11Q1Kf:O1f1O3S21O2Q1TQ21Q1OO2O2pB1000pB1120Q1rg01SXS22f9O1Q16Q16Q1=p+01BO1Q17Q1:O1O2S23Q1@f9O1O2S24Q24O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000Q1rQ1uQ1vQ1wQ1xfyQ1yQ11Q1GfyO1Q1RQ1GfyO1p,2wsQ1zQ16p,2wsfxO2O1O6O2Q1zQ16Q1XfyO1p,2wsO2O1O2Q16Q1=fyO1p,2wsO2O2Q16Q1{fyO1p,2wsO2O2Q16Q1=fyO1Q17Q1:O1O2S25Q25O3S26Q1?Q11Q1@fzO1Q1}O3Q1~Q1?Q11Q1Lf|O1Q16Q1@f|O1Q17Q1:O1O2O3Q1?Q11Q1FQ11Q1Kf}O1O2Q1@f}O1O3Q1?Q11Q1FQ11Q1Qf~O1O2Q1Nf~O1O3Q14Q1RQ1Np+01@O1O2Q11Q1AQ1iQ1Tf0Q1Np+01BO1O2O2Q1AQ14Q1RQ1jQ11Q1Qp+01CO1f1O3S27O2Q1TQ27Q1OO2O2pB1000pB1120Q11Q1AQ1iQ1Tf0Q1@p+01CO1O2O2Q1AQ14Q1RQ1jQ11Q1Kp+01DO1f1O3S28O2Q1TQ28Q1OO2O2pB1000pB1120Q1rQ22Q1uQ1vQ1wQ1xp+01CQ1yQ11Q1Gp+01CO1Q1RQ1Gp+01CO1p,2wsQ1zQ16p,2wsp+01BO2O1O6O2Q1zQ16Q1Xp+01CO1p,2wsO2O1O2Q16Q1=p+01CO1p,2wsO2S29O2Q16Q1{p+01CO1p,2wsO2O2S2:O1S2;Q16Q16Q1=p+01CO1Q17Q1:O1O2S2<Q1@p+01CO1O2S2=Q2=O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000f0g01U4fzQ1uQ1vQ1wQ1xfzQ1yQ11Q1GfzO1Q1RQ1GfzO1p,2wsQ1zQ16p,2wsfyO2O1O6O2Q1zQ16Q1XfzO1p,2wsO2O1O2Q16Q1=fzO1p,2wsO2O2Q16Q1{fzO1p,2wsO2O2S2>Q16Q1=fzO1Q17Q1:O1O2S2?Q2?g00fHS2@g00FmS2AQ1QfzO1O2Q1?Q2AQ1QQ2>O1Q1QfzO1O3eQ2@Q2AQ1KfzO1O2Q1?Q2AQ1KQ2>O1Q1KfzO1O3eQ2@Q11Q1NfzO1O2Q1?Q11Q1NQ2>O1Q1NfzO1O3eQ2@Q11Q1@fzO1O2Q1?Q11Q1@Q2>O1S2BQ1@fzO1O3eQ2@Q11Q1LfzO1O2Q1?Q11Q1LQ2>O1Q1LfzO1O3ef7Q1rfzQ2?Q2?O3eO:g014<S2CQ11p,2wsQ11Q1?Q11f0Q1}O3i211zpB0121g01V^S2DQ1HQ1UO2S2EQ1TQ1RQ1HO2S2FQ14Q1RQ1UO2Q1TQ1RQ1ZO2pB1000pB1000S2GQ14Q1RQ1HO2S2Hg01WFS2Ig01WbS2JQ1HQ1Uf1O3pB0000i222HapB0122S2KQ2HQ2IQ14Q1RQ1ZO2pB1000pB1122S2LQ2DQ1HQ1]O2S2MQ2FQ14Q1RQ1]O2Q1TQ1RQ1^O2pB1000pB1000S2NQ2HQ2IQ2JQ1HQ1]f1O3pB0000pB0122S2OQ2HQ2IQ14Q1RQ1^O2pB1000pB1122S2PQ2DQ1Hp,2wkO2S2QQ2FQ1~Q1TQ1RQ1}O2pB1000pB1000S2RQ2HQ2IQ2JQ1Hp,2wkf1O3pB0000pB0122S2SQ2HQ2IQ14Q1RQ1}O2pB1000pB1122S2Tp-0Q11Q11Q11Q11g01XFS2Ug00gBS2Vg01XfS2Wg01YRS2XQ11g01Z;Q11g01ZdQ11g01[EQ1:O1O2g01[cS2YQ11g01\LS2Zg01\kS2[O1O2O3Q2YQ11Q2[O2S2\O3g01]JS2]O2g00fbS2^Q2VO1O3g00gnS2_Q2VO1g00hNS2`Q11Q2`Q11Q2`Q11Q2`Q11g01^6S2aQ11O1f4g00hlS2bQ11f4O2O4f4Q2aQ11O1O4f2Q2aQ11O1O4f1Q2bQ11f3O2O4g00iJS2cQ11O1g01^TS2dg00jLS2eQ11O1g00k7S2fg00kVS2gQ2gg00l6S2hg01_8S2iQ2eQ11O1Q2fQ2gQ2gQ2hg01_\S2jQ2eQ11O1Q2fQ2gQ2gQ2hf6O6g00ihS2kQ2eQ11O1Q2fQ2gQ2gQ2hg00lVS2lQ11g00mdS2mQ11Q18Q18Q18Q19Q1:O1O1O1O1O2g01`@S2ng01`gS2oQ11Q1HO2O4g010]S2pO7S2qO7g01aJS2rQ2gO1Q2dQ2eQ11O1Q2fQ2gQ2gQ2hQ2iQ2eQ11O1Q2fQ2gQ2gQ2hQ2kQ2eQ11O1Q2fQ2gQ2gQ2hQ2lQ11Q2oQ11Q1RO2S2sQ2nQ2mQ11Q19Q1:O1O2S2tO4Q2pO7Q2kQ2eQ11O1Q2fQ2gQ2gQ2hQ2lQ11Q2mQ11Q1:O2S2ug0106S2vQ2mQ11Q18Q1:O1O2S2wO4Q2pO7S2xO7Q2rQ2gO1Q2xO8O8g011=Q2eQ11O1Q2hO2S2yg011_f0f2Q2@g00C`S2zg012QS2{O2Q1?Q2zg0131f0f2O2Q2{O3dg013]Q11Q1Rf1O3O4S2|i234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127i284__x3pB0128i294__x4pB0129i2:4__p1pB012:p-0Q11Q11Q11Q11Q1Af4Q14f3Q1HO2O2Q1AQ14Q1Rf3O2Q1?Q11f1f2O3O2Q1?Q11f2f3O3pB1000pB1000pB1126pB1127pB1128pB1129pB112:f0Q14Q1RQ1ep+01BO1O2Q1ep+01BO1p,2wkQ1}p,2wsfJp,3HwkO7i2;7__arithpB212;i2<6__sat3pB212<i2=6__sat4pB212=i2>6__sat5pB212>i2?6__sat6pB212?i2@6__sat7pB212@i2A6__sat8pB212AQ1@fzO1fXO6Q2EQ2GQ2KQ2LQ2MQ2NQ2OQ2PQ2QQ2RQ2SQ2Tp-0Q11Q2^Q2VO1Q2_Q2VO1Q2bQ11f1O2S2}Q2cQ11O1Q2dQ2eQ11O1Q2fQ2gQ2gQ2hQ2iQ2eQ11O1Q2fQ2gQ2gQ2hQ2kQ2eQ11O1Q2fQ2gQ2gQ2hQ2lQ11Q2sQ2nQ2uO4Q2pO7S2~Q2jQ2eQ11O1Q2fQ2gQ2gQ2hf3O6S30O7Q2rQ2gO1Q2~O8Q2yQ2|pB2123pB2124pB2125pB0126pB012:p-0Q11Q1AQ1if1O2Q14Q1Rf1O2S31pB1000pB1126pB112:f0Q1?Q11p,2wsQ1}O3S32p,2wkp,3HwkO3pB212;pB212<pB212=pB212>pB212?pB212@pB212AQ2CQ11Q1MQ11Q1?Q11f0Q16Q1@f{O1Q17Q1:O1O2O3pB0121Q2CQ11p,2wsQ11Q1?Q11Q1MQ16f0Q17Q1:O1O2S33O3pB0121Q2@Q11Q1MO2Q1@fzO1fXO6Q1LfzO1fSO6Q2CQ11p,2wsQ11Q1?Q11f0Q1@f{O1O3pB0121Q2CQ11p,2wsQ11Q1?Q11p,2wsf0O3pB0121Q2@Q11p,2wsO2Q1@fzO1fXO6Q1FQ11Q1KfzO1O2fTO6Q2CQ11p,2hsQ11Q1?Q11f0Q1Nf{O1O3pB0121Q2CQ11p,2hsQ11Q1?Q11p,2hsf0O3pB0121Q2@Q11p,2hsO2Q1NfzO1fRO6Q1FQ11Q1QfzO1O2fPO6Q2CQ11p,2hsQ11Q1ipB0121Q2EQ2GQ2KQ2LQ2MQ2NQ2OQ2PQ2QQ2RQ2SQ2Tp-0Q11Q2^Q2VO1Q2_Q2VO1Q2}Q2cQ11O1Q2dQ2eQ11O1Q2fQ2gQ2gQ2hQ2iQ2eQ11O1Q2fQ2gQ2gQ2hQ2kQ2eQ11O1Q2fQ2gQ2gQ2hQ2lQ11Q2oQ11Q17Q1:O1O2S34Q2nQ2uO4Q2pO7Q30O7Q2rQ2gO1Q2~O8Q2yQ2|pB2123pB2124pB2125pB0126pB012:p-0Q11Q1AQ14Q17Q1:O1f0O2f1O2Q31pB1000pB1126pB112:f0Q1Pp,2hsfXO3pB212;pB212<pB212=pB212>pB212?pB212@pB212AQ1NfzO1fRO6Q2CQ11p,2hsQ11Q11Q1AQ1iQ1Tf0f1O2O2S35Q1AQ14Q1RQ1jQ11Q1Qf}O1f1O3S36O2Q1TQ36Q1OO2O2pB1000pB1120pB0121Q11Q1of@f1f0O2i2B2HipB012BpB0120Q1NfzO1fRO6Q2CQ11p,2wsQ11Q11Q35Q1AQ14Q1RQ1jQ11Q1Kf}O1f1O3S37O2Q1TQ37Q1OO2O2pB1000pB1120pB0121Q11Q1mfAf1f0O2pB012BpB0120Q1@fzO1fXO6O9Q1rQ22Q2>O1Q16Q2?Q1@fzO1O2S38Q38O3g01alS39Q11Q1@f{O1Q11Q1rQ22Q1uQ1vQ1wQ1xf|Q1yQ11Q1Gf|O1Q1RQ1Gf|O1p,2wsQ1zQ16p,2wsf{O2O1O6O2S3:Q1zQ16Q1Xf|O1p,2wsO2O1O2Q16Q1=f|O1p,2wsO2S3;O2Q16Q1{f|O1p,2wsO2O2S3<O1Q16Q16Q1=f|O1Q17Q1:O1O2f0O2S3=Q3=O3pB0121f0p,2wsfYO6Q1rQ22Q1uQ1vQ1wQ1xf{Q1yQ11Q1Gf{O1Q1RQ1Gf{O1p,2wsQ1zQ16p,2wsfzO2O1O6O2Q1zQ16Q1Xf{O1p,2wsO2O1O2Q16Q1=f{O1p,2wsO2O2Q16Q1{f{O1p,2wsO2O2O1Q16Q16Q1=f{O1Q17Q1:O1O2p,2wsO2S3>Q3>O3g01bHQ3;Q1Vf|O1O2g01bjS3?Q1TQ3;Q1Vf|O1O2Q14Q1Vf|O1Q3;O2g0022S3@Q3;Q1Vf|O1O2O3Q3@Q16Q1=f}O1p,2wsO2S3AQ1Vf}O1O2Q2zQ3?Q1TQ16Q1=f~O1p,2wsO2S3BQ1Vf~O1O2Q14Q1Vf~O1Q3BO2Q13g00IXS3Cg00K5S3DQ2zQ10f1g00LRS3EQ1uQ1vQ1wQ1xp+01AQ1yQ11Q1Gp+01AO1Q1RQ1Gp+01AO1p,2wsQ1zQ16p,2wsp+01@O2O1O6O2Q1zQ16Q1Xp+01AO1p,2wsO2O1O2Q16Q1=p+01AO1p,2wsO2S3FO2Q16Q1{p+01AO1p,2wsO2O2S3GQ3FO2S3HQ3Gn0100000020000S3Ig00N1S3Jg00ORS3KQ1NQ3IO1S3LO1Q1QQ3IO1Q3LQ1@Q3IO1S3MO4O2Q3JQ3KQ3MO1Q1KQ3IO1Q3MQ3MO4O2O1f1Q1TQ16Q1=p+01@O1p,2wsO2S3NQ1Vp+01@O1O2g01cNS3OQ3CQ3DQ3HQ3JQ3KQ1NQ3HO1S3PO1Q1QQ3HO1Q3PQ1@Q3HO1S3QO4O2Q3JQ3KQ3QO1Q1KQ3HO1Q3QQ3QO4O2S3RQ2EQ2GQ2KQ2LQ2MQ2NQ2OQ2PQ2QQ2RQ2SQ2TQ11Q11Q2^Q2VO1Q2_Q2VO1Q2`Q11Q2bQ11f2O2f1Q2aQ11O1O4Q2cQ11O1Q2kQ2eQ11O1Q2fQ2gQ2gQ2hQ2lQ11g00mAS3SQ11Q3SQ11Q2uQ34O3Q2wO3Q2vQ3SQ11Q3SQ11Q2uQ2wO3S3TQ34O3O4Q2pO7Q2yQ2|pB2123pB2124pB2125pB0126pB0127Q11Q11Q1?Q11Q16Q33f1O2Q16Q16f0f1O2S3UQ17Q1:O1O2O3pB1126pB1127f0p,2wsQ1=p+01HO1O2pB212;pB212<pB212=pB212>pB212?pB212@pB212AS3VQ1?Q11Q16Q16Q1=p+01AO1Q17Q1:O1O2p,2wsO2Q16Q3FQ17Q1:O1O2O3S3WQ39Q11Q16Q23p,2wsO2S3XQ11Q1rQ3CQ3DQ3EQ2:Q29O2Q3JQ3KQ1Np+01CO1O1Q1Qp+01CO1Q1Np+01CO1Q1@p+01CO1O4S3YO2Q3JQ3KQ1@p+01CO1O1Q1Kp+01CO1Q1@p+01CO1Q1@p+01CO1O4S3ZO2S3[f0f0O3pB0121g01diS3\Q11p-0pB1000Q11p-0pB1000Q1AQ11Q1AQ1iQ1Tf0Q1Np+01DO1O2O2g01eCS3]Q1?Q11Q1jQ11Q3JQ3KQ1Np+01EO1O1Q1Qp+01EO1Q1Np+01EO1Q1@p+01EO1O4S3^f1O3S3_Q1RO3Q1AQ1AQ14Q17Q1:O1Q3_O2Q14Q3_Q16Q16Q1=p+01EO1Q17Q1:O1O2p,2wsO2S3`O2O2f2g01e]S3aQ3_Q1Lp+01EO1O2O1O2O2pB1000i2C1hpB112CQ11f1f0O1Q1AQ1AQ31Q1Tf1Q1@p+01EO1O2O2Q3]Q1?Q11Q1jQ11Q3JQ3KQ1@p+01EO1O1Q1Kp+01EO1Q1@p+01EO1Q1@p+01EO1O4S3bf1O3S3cQ1RO3Q1AQ1AQ14Q17Q1:O1Q3cO2Q14Q3cQ3`O2O2f2Q3aQ3cQ1Lp+01EO1O2O1O2O2O2pB1000i2D1qpB112DO2i2E2WSpB012EO2f0i2F2HCpB012FS3dQ3\Q11p-0pB1000Q11p-0pB1000Q1AQ11Q1AQ1iQ1Tf0Q1NQ3CQ3DQ1uQ1vQ1wQ1xp+01DQ1yQ11Q1Gp+01DO1Q1RQ1Gp+01DO1p,2wsQ1zQ16p,2wsp+01CO2O1O6O2Q1zQ16Q1Xp+01DO1p,2wsO2O1O2Q16Q1=p+01DO1p,2wsO2O2Q16Q1{p+01DO1p,2wsO2O2S3eQ3JQ3KQ1NQ3eO1S3fO1Q1QQ3eO1Q3fQ1@Q3eO1S3gO4O2S3hQ3JQ3KQ3gO1Q1KQ3hO1Q3gQ3gO4O2O1O2O2Q3]Q1?Q11Q1jQ11Q1QQ3CQ3DQ1uQ1vQ1wQ1xp+01EQ1yQ11Q1Gp+01EO1Q1RQ1Gp+01EO1p,2wsQ1zQ16p,2wsp+01DO2O1O6O2Q1zQ16Q1Xp+01EO1p,2wsO2O1O2Q16Q1=p+01EO1p,2wsO2S3iO2Q16Q1{p+01EO1p,2wsO2O2S3jQ3JQ3KQ1NQ3jO1S3kO1Q1QQ3jO1Q3kQ1@Q3jO1S3lO4O2S3mQ3JQ3KQ3lO1Q1KQ3mO1Q3lQ3lO4O2S3nO1f1O3S3oQ1RO3Q1AQ1AQ14Q17Q1:O1Q3oO2Q14Q3oQ3`O2O2f2Q3aQ3oQ1LQ3nO1S3pO2O1O2O2pB1000pB112CQ11f1f0O1Q1AQ1AQ31Q1Tf1Q1@Q3nO1O2O2Q3]Q1?Q11Q1jQ11Q1KQ3nO1f1O3S3qQ1RO3Q1AQ1AQ14Q17Q1:O1Q3qO2Q14Q3qQ3`O2O2f2Q3aQ3qQ3pO2O1O2O2O2pB1000pB112DO2pB012EO2S3rQ3\Q11p-0pB1000Q11p-0pB1000Q1AQ11Q1AQ1iQ1Tf0Q1NQ3CQ3DQ3EQ3jQ3iO2Q3^O2Q3bO2O1O2O2Q3]Q1?Q11Q1jQ11Q1QQ3CQ3DQ3EQ1uQ1vQ1wQ1xp+01FQ1yQ11Q1Gp+01FO1Q1RQ1Gp+01FO1p,2wsQ1zQ16p,2wsp+01EO2O1O6O2Q1zQ16Q1Xp+01FO1p,2wsO2O1O2Q16Q1=p+01FO1p,2wsO2S3sO2Q16Q1{p+01FO1p,2wsO2O2S3tQ3sO2Q3JQ3KQ1Np+01FO1O1Q1Qp+01FO1Q1Np+01FO1Q1@p+01FO1O4S3uO2Q3JQ3KQ1@p+01FO1O1Q1Kp+01FO1Q1@p+01FO1Q1@p+01FO1O4S3vO2S3wO1f1O3S3xQ1RO3Q1AQ1AQ14Q17Q1:O1Q3xO2Q14Q3xQ16Q16Q1=p+01FO1Q17Q1:O1O2p,2wsO2S3yO2O2f2Q3aQ3xQ1LQ3wO1S3zO2O1O2O2pB1000pB112CQ11f1f0O1Q1AQ1AQ31Q1Tf1Q1@Q3wO1O2O2Q3]Q1?Q11Q1jQ11Q1KQ3wO1f1O3S3{Q1RO3Q1AQ1AQ14Q17Q1:O1Q3{O2Q14Q3{Q3yO2O2f2Q3aQ3{Q3zO2O1O2O2O2pB1000pB112DO2pB012EO2pB112FeQ1rQ3CQ3DQ1uQ1vQ1wQ1xp+01BQ1yQ11Q1Gp+01BO1Q1RQ1Gp+01BO1p,2wsQ1zQ16p,2wsp+01AO2O1O6O2Q1zQ16Q1Xp+01BO1p,2wsO2O1O2Q16Q1=p+01BO1p,2wsO2S3|O2Q16Q1{p+01BO1p,2wsO2O2S3}Q3JQ3KQ1NQ3}O1S3~O1Q1QQ3}O1Q3~Q1@Q3}O1S40O4O2S41Q3JQ3KQ40O1Q1KQ41O1Q40Q40O4O2Q3XQ3XO3S42Q1rQ3[Q16Q2<p,2wsO2S43Q43O3pB112Fef5O1Q16Q3|Q17Q1:O1O2S44f0O6i2G1HpB212GQ1rQ3RQ16Q1=Q3RO1Q17Q1:O1O2S45Q45O3ef<Q1AQ14Q1RQ1[Q3RO1S46O2Q1TQ46Q1OO2O2eQ2EQ2GQ2KQ2LQ2MQ2NQ2OQ2PQ2QQ2RQ2SQ2Tp-0p-0Q11Q11Q11Q11Q11Q11Q2UQ2VQ2WQ2XQ11Q2YQ11Q2ZQ2ZQ2ZQ2ZQ2[O1O1O1S47O1O2Q2XQ11Q2YQ11Q47O2Q2\O3O3Q2]O2Q2^Q2VO1O3Q2_Q2VO1Q2`Q11Q2`Q11Q2`Q11Q2`Q11Q2aQ11O1f6Q2bQ11f6O2O4f4Q2aQ11O1O4f2Q2aQ11O1O4f1Q2`Q11Q2aQ11O1f3Q2`Q11Q2aQ11O1f6Q2bQ11f5O2O4O4O4Q2cQ11O1Q2dQ2eQ11O1Q2fQ2gQ2gQ2hQ2kQ2eQ11O1Q2fQ2gQ2gQ2hQ2lQ11Q3Tg01f;Q2mQ11Q19Q19Q19Q1:O1O1O1O2S48O4Q2pO7Q2rQ2gO1Q2dQ2eQ11O1Q2fQ2gQ2gQ2hQ2kQ2eQ11O1Q2fQ2gQ2gQ2hQ2lQ11Q48Q2nQ2tO4Q2pO7Q2rQ2gO1Q2dQ2eQ11O1Q2fQ2gQ2gQ2hQ2iQ2eQ11O1Q2fQ2gQ2gQ2hQ2jQ2eQ11O1Q2fQ2gQ2gQ2hf8O6Q2qO7Q2rQ2gO1Q2dQ2eQ11O1Q2fQ2gQ2gQ2hQ2iQ2eQ11O1Q2fQ2gQ2gQ2hQ2kQ2eQ11O1Q2fQ2gQ2gQ2hQ2lQ11Q2sQ2nQ2mQ11Q1;O2O4Q2pO7Q2jQ2eQ11O1Q2fQ2gQ2gQ2hf9O6O7Q2rQ2gO1Q2kQ2eQ11O1Q2fQ2gQ2gQ2hQ2lQ11Q3TQ2nQ2tO4Q2pO7O8O8O8O8Q2yQ2|pB2123pB2124pB2125pB0126pB0127pB0128pB0129i2H4__x5pB012Hi2I4__x6pB012IpB012:i2J4__p2pB012Jp-0p-0Q11Q11Q11Q11Q11Q11Q1TQ3Uf4O2Q14f5f3O2Q1Af8Q14f7Q1HO2O2Q1AQ14Q1Rf6O2f:O2Q14Q16f4f5O2f6O2pB1000pB1000pB1000pB1000pB1126pB1127pB1128pB1129pB112HpB112IpB112:pB112Jf0Q32Q14Q1RQ1ep+01HO1O2Q1ep+01HO1Q1Vp+01HO1p,2wkQ1@p+01HO1p,2wsQ1=p+01HO1f7fBfPp,3HwkO<pB212;pB212<pB212=pB212>pB212?pB212@pB212AQ14Q1VQ3RO1Q1@Q3RO1O2ef:Q14Q1\Q3RO1Q1JQ3RO1O2ef9Q1AQ14Q1RQ1fQ1`Q3RO1O1S49O2Q1TQ49Q1^O2O2eO6i2K1CpB012Kf0O1Q14Q1Vp+01@O1Q3NO2Q3OQ3CQ3DQ3GQ3JQ3KQ1NQ3GO1S4:O1Q1QQ3GO1Q4:Q1@Q3GO1S4;O4O2Q3JQ3KQ4;O1Q1KQ3GO1Q4;Q4;O4O2S4<Q3VQ3WQ39Q11Q3XQ11Q1rQ3CQ3DQ2:Q3YO2Q3ZO2S4=f0f0O3pB0121Q3dQ3rQ3\Q11p-0pB1000Q11p-0pB1000Q1AQ11Q1AQ1iQ1Tf0Q1NQ3CQ3DQ3jQ3^O2Q3bO2O1O2O2Q3]Q1?Q11Q1jQ11Q1QQ3CQ3DQ3tQ3uO2Q3vO2S4>O1f1O3S4?Q1RO3Q1AQ1AQ14Q17Q1:O1Q4?O2Q14Q4?Q3yO2O2f2Q3aQ4?Q1LQ4>O1S4@O2O1O2O2pB1000pB112CQ11f1f0O1Q1AQ1AQ31Q1Tf1Q1@Q4>O1O2O2Q3]Q1?Q11Q1jQ11Q1KQ4>O1f1O3S4AQ1RO3Q1AQ1AQ14Q17Q1:O1Q4AO2Q14Q4AQ3yO2O2f2Q3aQ4AQ4@O2O1O2O2O2pB1000pB112DO2pB012EO2pB112FeQ42Q1rQ4=Q43Q43O3pB112Fef5O1Q44f0O6pB212GQ1rQ4<Q16Q1=Q4<O1Q17Q1:O1O2S4BQ4BO3ef<Q1AQ14Q1RQ1[Q4<O1S4CO2Q1TQ4CQ1OO2O2ef;Q14Q1VQ4<O1Q1@Q4<O1O2ef:Q14Q1\Q4<O1Q1JQ4<O1O2ef9Q1AQ14Q1RQ1fQ1`Q4<O1O1S4DO2Q1TQ4DQ1^O2O2eO6pB012Kf0O1i2L1bn200212L00001021100011000i2M2b0pB212MpB212LQ13Q3CQ3DQ2zQ10Q3@Q1=Q1uQ1vQ1wQ3:Q1zQ16Q1XQ3:O1p,2wsO2O1O2S4EQ16Q1=Q4EO1p,2wsO2O2S4FQ16Q1{Q4FO1p,2wsO2O2S4GO1S4HQ1VQ4GO1O2Q3EQ4GQ4HO2Q4Gn0100000020101S4IQ3JQ3KQ1NQ4IO1S4JO1Q1QQ4IO1Q4JQ1@Q4IO1S4KO4O2S4LQ3JQ3KQ4KO1Q1KQ4LO1Q4KQ4KO4O2O1eQ13Q22Q4IO1O1S4MeQ4MeQ13Q1>f|p,2wsf{O3O1epB212FpB212FpB012FQ26Q1?Q11Q2BQ1}O3Q1~Q1?Q11Q1LQ3<O1Q16Q1@Q3<O1Q17Q1:O1O2O3Q1?Q11Q1FQ11Q1KQ1uQ1vQ1wQ1xf}Q1yQ11Q1Gf}O1Q1RQ1Gf}O1p,2wsQ1zQ16p,2wsf|O2O1O6O2Q1zQ16Q1Xf}O1p,2wsO2O1O2Q3AO2Q16Q1{f}O1p,2wsO2O2S4NO1O2Q1@Q4NO1O3Q1?Q11Q1FQ11Q1QQ1uQ1vQ1wQ1xf~Q1yQ11Q1Gf~O1Q1RQ1Gf~O1p,2wsQ1zQ16p,2wsf}O2O1O6O2Q1zQ16Q1Xf~O1p,2wsO2O1O2Q3BO2Q16Q1{f~O1p,2wsO2O2S4OO1O2Q1NQ4OO1O3Q14Q1RQ1NQ1uQ1vQ1wQ1xp+01@Q1yQ11Q1Gp+01@O1Q1RQ1Gp+01@O1p,2wsQ1zQ16p,2wsf~O2O1O6O2Q1zQ16Q1Xp+01@O1p,2wsO2O1O2Q3NO2Q16Q1{p+01@O1p,2wsO2O2O1O2Q11Q1AQ1iQ1Tf0Q3~O2O2Q1AQ14Q1RQ1jQ11Q1QQ2:O1f1O3S4PO2Q1TQ4PQ1OO2O2pB1000pB1120Q11Q1AQ1iQ1Tf0Q1@Q2:O1S4QO2O2Q1AQ14Q1RQ1jQ11Q1KQ3eO1f1O3S4RO2Q1TQ4RQ1OO2O2pB1000pB1120Q1rQ2;Q16Q2<Q4QO2S4SQ4SO3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000Q13Q1>fzp,2wsfyO3O1pB112Fef0O1pB212Fi2N2s0pB212Ni2O2XapB012Oi2P2XhpB012Pi2Q2XnpB012Qi2R2XipB012Ri2S2XcpB012Sf4f3f2f1f0O5i2T8fx_chaini2U7fx_inshi2V6fx_insi2W5fx_hwi2X5fx_adn10100000015112T12U12V12W12Xi2Y5wf_ibpB012Yi2Z5wf_hbpB012Zi2[5wf_pbpB012[i2\5wf_wbpB012\i2]6wf_ad2pB012]i2^6wf_ad1pB012^i2_7wf_wrappB012_i2`5wf_tipB012`i2a8wf_inlenpB012ai2b5wf_aipB012bi2c5wf_nipB012ci2d5wf_hwpB012di2e5wf_ihpB012ei2f5wf_mspB012fi2g5wf_slpB012gi2h7wf_lookpB012hi2i6wf_inspB012ii2j9wf_hshiftpB012ji2k8wf_hmaskpB012ki2l5wf_hlpB012li2m6wf_hsrpB012mi2n5wf_hspB012ni2o8wf_wmaskpB012oi2p5wf_plpB012pi2q6wf_wszpB012qi2r5wf_wlpB012ri2s6wf_wsrpB012si2t5wf_wspB012tfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OLn300010000001L112t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Yi2u3HW'pB212ui2v3HslpB012vi2w1XpB012wi2x2HWpB012xi2y4morepB012yi2z1spB012zo").
Qed.

  Lemma FWX_read_buf : forall s off n, fw_wf ws hs s -> FWX s -> 0 <= n -> FWX (fst (read_buf s (RB_window off) n)).
  Proof.
    intros s off n HW X Hn0. pose proof (wf_ib _ _ _ HW) as Hib. pose proof (wf_ai _ _ _ HW) as Hai. pose proof (wf_ni _ _ _ HW) as Hni.
    pose proof (wf_inlen _ _ _ HW) as Hil.
    unfold read_buf. cbv beta iota zeta. dsred.
    set (len := if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)).
    destruct (Z.eqb_spec len 0) as [L0|L0]; [exact X|].
    assert (Hlen : 0 <= len <= cs_avail_in (ds_strm s)) by (subst len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia).
    assert (Hbytes : forall b, In b (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len) -> 0 <= b < 256).
    { intros b Hb. eapply arr_slice_In; [|exact Hb]. intros i Hi. apply Hib. lia. }
    destruct X as [Xc Xi Xn Xh Xa].
    destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; constructor; dsred; cbn [cs_adler]; try assumption.
    all: try (revert Xc; unfold CHAIN, CHAINW; dsred; intros Xc; exact Xc).
    - apply adler32_upd_range. exact Hbytes.
    - pose proof (crc32_upd_range (cs_adler (ds_strm s)) _ Hbytes). lia.
  Qed.

  Lemma insert_string_fst : forall s str,
    fst (insert_string s str) =
    (let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
     set_head (set_prev (set_ins_h s h) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)))
              (arr_set (ds_head s) h (wrap16 str))).
  Proof. intros s str. reflexivity. Qed.

  Lemma FWX_insert : forall n s str,
    ds_insert s = Z.of_nat n -> fw_wf ws hs s -> FWX s -> 0 <= str -> ds_insert s = ds_strstart s - str ->
    FWX (fill_window_insert (Z.to_nat (ds_insert s)) s str).
  Proof.
    induction n as [|n IH]; intros s str Hn HW X Hstr Hins.
    - rewrite Hn. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert]. exact X.
    - rewrite (fill_window_insert_step (ds_insert s) s str) by lia.
      replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb]. cbv zeta.
      pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_sl _ _ _ HW) as Vsl.
      pose proof (wf_hmask _ _ _ HW) as Vhm. pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wmask _ _ _ HW) as Vwm.
      pose proof (wf_pl _ _ _ HW) as Vpl. pose proof (wf_hl _ _ _ HW) as Vhl. pose proof (wf_hs _ _ _ HW) as Vhs.
      pose proof (wf_look _ _ _ HW) as Vlook.
      
      set (s3 := set_head (set_prev (set_ins_h s _) _) _).
      assert (E3 : s3 = fst (insert_string s str)) by (subst s3; rewrite insert_string_fst; reflexivity).
      assert (HC3 : CHAIN s3 (ds_strstart s - 1) (ds_strstart s - 1)).
      { rewrite E3.
        destruct (CHAIN_insert_string s str (ds_strstart s - 1) (ds_strstart s - 1) wk (fx_chain _ X)
                    ltac:(rewrite Vws; lia) ltac:(lia) ltac:(rewrite Vwm, Vws; reflexivity) ltac:(rewrite Vpl, Vws; reflexivity)
                    ltac:(rewrite Vhl, Vhs; reflexivity) ltac:(rewrite Vhm; lia) ltac:(rewrite Vhm, Vhs; reflexivity) ltac:(lia)) as [HC _].
        replace (Z.max (ds_strstart s - 1) str) with (ds_strstart s - 1) in HC by lia.
        replace (Z.max (ds_strstart s - 1) (ds_strstart s - 1)) with (ds_strstart s - 1) in HC by lia. exact HC. }
      assert (Hh : 0 <= update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) <= ds_hash_mask s).
      { apply update_hash_range. rewrite Vhm. lia. }
      set (s4 := set_insert s3 (ds_insert s3 - 1)).
      assert (X4 : FWX s4).
      { subst s4 s3. constructor; dsred.
        - revert HC3. unfold CHAIN, CHAINW. dsred. intros HC. exact HC.
        - rewrite Vhm in Hh. lia.
        - pose proof (fx_ins _ X). lia.
        - exact (fx_hw _ X).
        - exact (fx_ad _ X). }
      assert (HW4 : fw_wf ws hs s4).
      { subst s4 s3. destruct HW; constructor; dsred; try assumption; try lia.
        - rewrite arr_len_set. assumption.
        - rewrite arr_len_set. assumption.
        - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wf_hb; rewrite Vhm in Hh; lia | apply wf_pb; exact Hi].
        - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | apply wf_hb; exact Hi]. }
      destruct (Z.ltb_spec (ds_lookahead s4 + ds_insert s4) MIN_MATCH) as [Sm|Bg]; [exact X4|].
      replace (Z.to_nat (ds_insert s - 1)) with (Z.to_nat (ds_insert s4)) by (subst s4 s3; dsred; reflexivity).
      apply (IH s4 (str + 1)); subst s4 s3; dsred; try assumption; lia.
  Qed.

  Lemma FWX_fw_insert : forall s, fw_wf ws hs s -> FWX s -> FWX (fw_insert s).
  Proof.
    intros s HW X. unfold fw_insert.
    destruct (Z.leb_spec MIN_MATCH (ds_lookahead s + ds_insert s)) as [Big|Small]; [| exact X]. cbv zeta.
    pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hmask _ _ _ HW) as Vhm. pose proof (wf_hsr _ _ _ HW) as Lhs.
    set (s2 := set_ins_h (set_ins_h s _) _).
    assert (Hh : 0 <= ds_ins_h s2 < 65536).
    { subst s2. dsred.
      match goal with |- 0 <= update_hash ?t ?a ?b < 65536 =>
        pose proof (update_hash_range t a b ltac:(dsred; rewrite Vhm; lia)) as R end.
      revert R. dsred. rewrite Vhm. intros R. lia. }
    assert (X2 : FWX s2) by (apply (FWX_same' s); [exact X | ..]; subst s2; dsred; try reflexivity; try lia; exact Hh).
    assert (HW2 : fw_wf ws hs s2) by (revert Hh; subst s2; dsred; intros Hh; destruct HW; constructor; dsred; try assumption; lia).
    replace (Z.to_nat (ds_insert s)) with (Z.to_nat (ds_insert s2)) by (subst s2; reflexivity).
    remember (Z.to_nat (ds_insert s2)) as n eqn:Hn.
    rewrite Hn. apply (FWX_insert n s2 (ds_strstart s - ds_insert s)); subst s2; dsred; try assumption; try lia.
    revert Hn. dsred. intros Hn. rewrite Hn, Z2Nat.id by lia. reflexivity.
  Qed.

  Lemma FWX_high : forall s, fw_wf ws hs s -> FWX s -> FWX (fill_window_high s).
  Proof.
    intros s HW X. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook. pose proof (wf_wsz _ _ _ HW) as Vwsz.
    pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_ins _ _ _ HW) as Vins.
    unfold fill_window_high, WIN_INIT, MAX_MATCH.
    destruct (Z.ltb_spec (ds_high_water s) (ds_window_size s)) as [C1|C1]; [| exact X]. cbv zeta.
    destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [C2|C2];
      [| destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [C3|C3]; [| exact X]];
      destruct X; constructor; dsred; try assumption.
    - destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))); lia.
    - destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
  Qed.

  
  Lemma FWX_body : forall s, fw_wf ws hs s -> FWX s -> ds_lookahead s < MIN_LOOKAHEAD ->
    let '(s', brk) := fill_window_body s ws in
    FWX s' /\ (ds_lookahead s' < MIN_LOOKAHEAD -> ds_strstart s' + ds_lookahead s' <= 2 * ws - 2) /\ ds_strstart s' <= 2 * ws - MIN_LOOKAHEAD - 1
    /\ (1 <= ds_strstart s -> 1 <= ds_strstart s') /\ ds_lookahead s <= ds_lookahead s'.
  Proof.
    intros s HW X Hlook. rewrite fill_window_body_eq.
    pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
    pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins.
    unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
    assert (Hmore : fw_more s = 2 * ws - ds_lookahead s - ds_strstart s).
    { unfold fw_more. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
    destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
    - destruct (fw_slide_wf ws hs s (fw_more s) HW ltac:(lia) Hmore) as (HW1 & HC1 & HL1 & HS1).
      pose proof (FWX_slide s (fw_more s) HW X ltac:(lia)) as X1.
      set (s1 := fw_slide s ws (fw_more s)) in *.
      assert (Hm1 : wrap32 (fw_more s + ws) = 3 * ws - ds_lookahead s - ds_strstart s) by (rewrite Hmore; rewrite wrap32_id by lia; lia).
      rewrite Hm1.
      destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A0|A0].
      + split; [exact X1|]. rewrite HS1, HL1. split; [intros _; lia | lia].
      + destruct (read_buf_wf ws hs s1 (ds_strstart s1 + ds_lookahead s1) (3 * ws - ds_lookahead s - ds_strstart s) HW1 eq_refl
                    ltac:(lia) ltac:(lia)) as (HW2 & HC2 & HL2 & HS2 & _ & _ & _ & _ & _ & Hn & Hpos & _).
        pose proof (FWX_read_buf s1 (ds_strstart s1 + ds_lookahead s1) (3 * ws - ds_lookahead s - ds_strstart s) HW1 X1 ltac:(lia)) as X2.
        destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) (3 * ws - ds_lookahead s - ds_strstart s)) as [s2 n].
        cbn [fst snd] in *.
        assert (HW3 : fw_wf ws hs (set_lookahead s2 (ds_lookahead s2 + n))) by (destruct HW2; constructor; dsred; try assumption; lia).
        assert (X3 : FWX (set_lookahead s2 (ds_lookahead s2 + n))) by (apply (FWX_same s2); [exact X2 | ..]; dsred; try reflexivity; lia).
        destruct (fw_insert_wf ws hs _ HW3) as (HW4 & HC4 & HL4 & HS4 & _).
        split; [exact (FWX_fw_insert _ HW3 X3)|].
        rewrite HS4, HL4. dsred. rewrite HS2, HL2, HS1, HL1. split; [intros Hl4; lia | lia].
    - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
      + split; [exact X|]. split; [intros _; lia | lia].
      + destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) (fw_more s) HW eq_refl ltac:(lia) ltac:(lia))
          as (HW2 & HC2 & HL2 & HS2 & _ & _ & _ & _ & _ & Hn & Hpos & _).
        pose proof (FWX_read_buf s (ds_strstart s + ds_lookahead s) (fw_more s) HW X ltac:(lia)) as X2.
        destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
        cbn [fst snd] in *.
        assert (HW3 : fw_wf ws hs (set_lookahead s2 (ds_lookahead s2 + n))) by (destruct HW2; constructor; dsred; try assumption; lia).
        assert (X3 : FWX (set_lookahead s2 (ds_lookahead s2 + n))) by (apply (FWX_same s2); [exact X2 | ..]; dsred; try reflexivity; lia).
        destruct (fw_insert_wf ws hs _ HW3) as (HW4 & HC4 & HL4 & HS4 & _).
        split; [exact (FWX_fw_insert _ HW3 X3)|].
        rewrite HS4, HL4. dsred. rewrite HS2, HL2. split; [intros Hl4; lia | lia].
  Qed.

  Lemma FWX_loop : forall n s, fw_wf ws hs s -> FWX s -> ds_lookahead s < MIN_LOOKAHEAD ->
    let s' := fill_window_loop (S n) s ws in
    FWX s' /\ (ds_lookahead s' < MIN_LOOKAHEAD -> ds_strstart s' + ds_lookahead s' <= 2 * ws - 2) /\ ds_strstart s' <= 2 * ws - MIN_LOOKAHEAD - 1
    /\ (1 <= ds_strstart s -> 1 <= ds_strstart s') /\ ds_lookahead s <= ds_lookahead s'.
  Proof.
    induction n as [|n IH]; intros s HW X Hl s'; subst s'.
    - rewrite fill_window_loop_step. pose proof (FWX_body s HW X Hl) as B.
      destruct (fill_window_body s ws) as [s1 brk]. destruct brk; [exact B|].
      destruct (_ && _); cbn [fill_window_loop]; exact B.
    - rewrite fill_window_loop_step. pose proof (FWX_body s HW X Hl) as B. pose proof (fill_window_body_wf ws hs s HW Hl) as C.
      destruct (fill_window_body s ws) as [s1 brk]. destruct B as [X1 SL1]. destruct C as (HW1 & _ & _).
      destruct brk; [exact (conj X1 SL1)|].
      destruct (Z.ltb_spec (ds_lookahead s1) MIN_LOOKAHEAD) as [Lo|Hi]; cbn [andb].
      + destruct (negb (cs_avail_in (ds_strm s1) =? 0)); [| exact (conj X1 SL1)].
        pose proof (IH s1 HW1 X1 Lo) as R. cbv zeta in R. destruct R as (R1 & R2 & R3 & R4 & R5). destruct SL1 as (_ & _ & S4 & S5).
        split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [intros H1; exact (R4 (S4 H1)) | lia].
      + exact (conj X1 SL1).
  Qed.

  
  Lemma fill_window_FWX : forall s, fw_wf ws hs s -> FWX s -> ds_lookahead s < MIN_LOOKAHEAD ->
    let s' := fill_window s in
    FWX s' /\ fwG s' = fwG s
    /\ (ds_lookahead s' < MIN_LOOKAHEAD -> ds_strstart s' + ds_lookahead s' <= 2 * ws - 2) /\ ds_strstart s' <= 2 * ws - MIN_LOOKAHEAD - 1
    /\ (1 <= ds_strstart s -> 1 <= ds_strstart s') /\ ds_lookahead s <= ds_lookahead s'.
  Proof.
    intros s HW X Hl s'. subst s'. pose proof (wf_ws _ _ _ HW) as Vws.
    unfold fill_window. rewrite Vws.
    destruct (FWX_loop 262 s HW X Hl) as [X1 SL1].
    destruct (fill_window_loop_wf ws hs 263 s HW Hl) as (HW1 & _ & _).
    change (fill_window_loop 263 s ws) with (fill_window_loop (S 262) s ws) in HW1 |- *.
    pose proof (fill_window_high_keep (fill_window_loop (S 262) s ws)) as (_ & L2 & S2 & _).
    split; [exact (FWX_high _ HW1 X1)|].
    split; [rewrite fwG_high, <- Vws; change (fill_window_loop (S 262) s (ds_w_size s)) with (fill_window_loop 263 s (ds_w_size s)); apply fwG_loop|].
    rewrite L2, S2. exact SL1.
  Qed.
End WF.
