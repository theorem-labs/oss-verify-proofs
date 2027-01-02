(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_fw_model.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_fw_model Z_fw_slide.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_fw_model () := "C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P;Zg_fw_model3ONE;fw_more_eqgI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel7fw_moreC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P:Z_fw_model8fw_more0C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel5fw_wf00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P:Z_fw_model3fwAC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_wrapI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState5cstrm00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P:Z_fw_model5moreAC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01C47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_avail_inC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel6wf_wszC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel5wf_slC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel7wf_lookC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel6wf_insC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_insertC56Stdlib6ZArith6BinInt1Z8leb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3lebI47Corelib4Init9Datatypes4bool00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel8fw_slideC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel;fw_slide_wfK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel8fw_constC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8cs_inputC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_sizeC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_match_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_prevC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz?slide_hash_loopC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_prevK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz:slide_hashC47Corelib4Init5Logic6eq_indK46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega5Tauto8GFormula03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ins_clamp (s : deflate_state) : Z :=
  if ds_strstart s - 32768 <? ds_insert s then ds_strstart s - 32768 else ds_insert s.

Lemma fw_slide_eqg : forall s more, 32768 <= ds_strstart s -> ds_w_size s = 32768 -> ds_hash_size s = 32768 ->
  0 <= more <= 32768 ->
  fw_slide s 32768 more
  = set_prev (set_head (set_insert (fw_slide4 s more) (ins_clamp s)) (slide_hash_loop (Z.to_nat 32768) (ds_head s) 32768 32768))
             (slide_hash_loop (Z.to_nat 32768) (ds_prev s) 32768 32768).
Proof.
  intros s more SS WS HS HM. unfold fw_slide, fw_slide4, ins_clamp. cbv zeta. dsred.
  destruct (ds_strstart s - 32768 <? ds_insert s); unfold slide_hash; dsred; rewrite WS, HS, (wrap32_id (32768 - more)) by lia; [reflexivity|].
  destruct s; reflexivity.
Qed.

Section ONE.
  Variable d : deflate_state.
  Hypothesis FW : fw_wf 32768 32768 d.

  Lemma fw_more_eqg : fw_more d = fw_more0 d /\ 0 <= fw_more0 d <= 65536.
  Proof.
    pose proof (wf_wsz _ _ _ FW) as W2. pose proof (wf_sl _ _ _ FW) as SL. pose proof (wf_look _ _ _ FW) as LK. pose proof (wf_ins _ _ _ FW) as IN.
    unfold fw_more, fw_more0. rewrite W2 in *. split; [apply wrap32_id; lia| lia].
  Qed.

  Lemma fwA_factsg : fw_wf 32768 32768 (fwA d) /\ ds_wrap (fwA d) = ds_wrap d /\ ds_strm (fwA d) = ds_strm d
    /\ ds_high_water (fwA d) = ds_high_water d
    /\ moreA d = ds_window_size (fwA d) - ds_lookahead (fwA d) - ds_strstart (fwA d) /\ 0 <= moreA d < 2 ^ 32
    /\ (moreA d = 0 -> 262 < ds_lookahead (fwA d))
    /\ (cs_avail_in (ds_strm (fwA d)) <> 0 -> 262 <= ds_lookahead (fwA d) + moreA d).
  Proof.
    ltac2:(KReplay.run1 (kr_t_Zg_fw_model ()) [] "p%1p%2p%3p'2g0000g001TS10g001oS11g002IS12g002gS13p,1dO1g004DS14p,1dO1O3S15Q10g005`S16g006<S17Q14p,1dO1O2S18Q16Q14p,1dO1g006ZS19g0078S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g007]S1;O1O1O1O1O1S1<O1O1O1O1O1O1O1O1O1O1S1=O1O1S1>O2O2S1?O2Q10Q15Q1?Q10g008BS1@Q19Q1=O1S1AQ1Ag009_S1Bp,1dO1O3Q10Q11Q12g00;6S1CQ1Bp,1dO1O1Q1Cp,1dO1O3Q10Q11g00<SS1Dg00>0S1EQ1Bp,1dO1O1S1FQ1Ep,1dO1O3Q10Q11Q12g00?MS1GQ1Bp,1dO1O1Q1Gp,1dO1O3Q10Q11Q12g00A0S1Hp,1dO1g00BIS1IQ1Ig00BfS1JQ1Bp,1dO1O1g00DJS1KQ1Bp,1dO1O1S1LO2g00ElS1MQ1Bp,1dO1O1O2O3Q10Q10Q16Q17Q1Hp,1dO1O2g00GMS1NQ1Hp,1dO1g00GiQ19Q1:Q1;O1O1S1OQ19Q1<O1S1PO2S1QO2O2Q10Q11Q12Q1Hp,1dO1Q17O3Q1NQ19Q1:g00HFS1RQ1RQ1<O1O1O1O1S1SQ1LO2pB1000g00HkS1TQ11Q12g00IDS1UQ1FO1Q17O3O1Q16Q1Sg00JeS1VQ1LQ1Hp,1dO1O2O2pB1000O2O2O2O2O2O2O2S1Wf0Q15Q1?g00KBS1XQ1AQ1Ap,1dp,2FWO4Q11Q12Q1Jp,1dO1g00L^Q1OQ1AO2S1YO3g00M;Q1AQ1Ap,1dp,2FWO4Q16Q1VQ1Mp,1dO1Q1Kp,1dO1O2Q1YO2g00NVQ1AQ1Ap,1dp,2FWO4Q16Q17Q1Kp,1dO1O2g00P3Q1AQ1Ap,1dp,2FWO4Q10Q16Q17g00QOS1Zp,1dO1O2Q16Q1Zp,1dO1Q1Mp,1dO1O2O2g00RnQ19Q1:Q1RQ1:Q1RQ1RQ1RQ1RQ1RQ1:Q1RQ1RQ1RQ1RQ1RQ1RQ1;O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1[Q1Mp,1dO1O2g00SPS1\Q16Q1[Q1Mp,1dO1O2S1]Q1NQ1Mp,1dO1Q1[O2S1^g00T4Q1[Q1Mp,1dO1O2S1_O3Q1_g00TQS1`Q1\Q1]Q1^Q10Q1@Q1AQ1AQ1`g00U1S1af1g00VVp,1dQ1AQ13p,1dO1O3S1bp,1dn0100000020000S1cO3Q10Q11Q12Q1CQ1cO1Q1Cp,1dO1O3Q10Q11Q1DQ1EQ1cO1S1dQ1Ep,1dO1O3Q10Q11Q12Q1GQ1cO1Q1Gp,1dO1O3Q10Q11Q12Q1`Q12f1Q1VQ14p,1dO1Q1AO2S1eQ14p,1dO1n0100000020000S1fQ1IQ1IQ1JQ1cO1Q1KQ1cO1O2Q1MQ1cO1O2O3Q10Q10Q16Q17Q1fO2Q1NQ1fQ1QO2O2Q10Q11Q12Q1fQ17O3Q1NQ1SQ1KQ1`Q1af2Q1bp,1dn0100000020000O1S1gO2pB1000Q1TQ11Q12Q1UQ1dO1Q17O3O1Q16Q1SQ1VQ1gQ1`Q12f2Q1eQ14p,1dO1n0100000020000O2O2pB1000O2O2O2O2O2O2O2f1Q1]g00X4Q1AQ1Ap,1dQ13p,1dO1p,2FWQ12g00YUS1hg00Z5S1iO1g00ZaS1jQ1iO1g00[AS1kQ12f1O2g00[_S1lQ12O1g00\=S1mg00\aS1nQ12O1g00]LS1og00]kS1pQ1pg00^KS1qg00^kS1rQ1nQ12O1Q1oQ1pQ1pQ1qg00_OS1sQ12g00`:S1tQ12Q1[O2S1ug00`]S1vg00aDS1wQ12Q1;O2S1xO4g00agS1yO7g00bGS1zQ1pO1Q1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12g00biS1{Q12Q1tQ12Q1AO2S1|g00cLS1}Q12Q1|Q1tQ12Q1SO2S1~O3O3Q1vQ1xO4Q1yO7O8g00coQ1nQ12O1Q1qO2S20g00dQf0f2g00eCS21Q1`g00e]S22O2Q11Q1`g00f=f0f2O2Q22O3dg00fiQ12Q17f1O3O4S23i204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123Q12Q16Q1[f0O2Q16Q1VQ1AQ1IQ1AQ1SO2O2f1O2pB1000pB1123f0Q1Mp,1dO1f1O2i247__arithpB2124g00gHS24Q12Q14p,1dO1Q12Q11Q12f0Q1IQ1IQ1YQ1Kp,1dO1O2S25Q1Mp,1dO1O2S26O3i251zpB0125Q12Q12Q12g00gfS27Q1ig00hFS28g00i2S29Q12g00i[Q12g00jDQ12g00jeQ1;O1O2g00kCS2:Q12g00klS2;g00lKS2<O1O2S2=O3Q2:Q12Q2<O2S2>O3g00ljS2?O2Q1hQ1iO1O3Q1jQ1iO1g00mVS2@Q12Q1kQ12f2O2S2Af1Q1kQ12f3O2O4Q1lQ12O1Q1mQ1nQ12O1Q1oQ1pQ1pQ1qQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q1xg00n4S2Bg00n[Q12Q1tQ12Q1OO2S2CQ1|O3S2DO4Q1yO7Q1zQ1pO1Q1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q1}Q12Q1}Q12Q1xQ1wQ12Q1:Q1;O1O2S2EO3Q1wQ12Q1RQ1;O1O2S2FO3Q2BQ1}Q12Q1}Q12Q2DQ2EO3Q2FO3O4Q1yO7O8Q20Q23pB2120pB2121pB2122pB0123i264__x2pB0126i274__x3pB0127Q12Q12Q12Q11Q12f0Q1YO3Q11Q12Q1IQ1If1f2O2f3O2Q1IQ1IQ1Yf2O2f3O2S2GO3pB1000pB1123pB1126pB1127f0Q1Mp,1dO1Q1Kp,1dO1Q1Jp,1dO1f8O4pB2124Q11Q12Q14p,1dO1Q26O3eQ13p,1dO1f9O6O7Q10Q1@Q1AQ1AQ1bO3S2HQ10g00o>p,1dQ1bO2S2IQ10Q11Q12Q1KQ1bO1S2JQ1Kp,1dO1O3S2KQ11Q12Q1MQ1bO1S2LQ1IQ1Mp,1dO1Q1AO2S2MO3S2NO2S2OO2S2PO2Q10Q2HQ2PQ10Q2HQ10Q11Q12Q1CQ1bO1Q1Cp,1dO1O3S2QQ10Q11Q1DQ1EQ1bO1S2RQ1Ep,1dO1O3S2SQ10Q11Q12Q1GQ1bO1Q1Gp,1dO1O3S2TQ10Q11Q12Q1eQ1IQ1IQ1JQ1bO1S2UQ2JO2Q2LO2O3Q10Q10Q16Q17Q1eO2Q1NQ1eQ1QO2O2S2VQ10Q11Q12Q1eQ17O3S2WQ1NQ1SQ2JO2pB1000Q1TQ11Q12Q1UQ2RO1Q17O3O1S2XQ16Q1SQ1VQ2JQ1eO2O2pB1000O2O2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^f0Q2HQ2PQ10Q2IQ2OQ2^f0Q2IQ10Q11g010\g011oS2_Q2RO1Q2_Q1Ep,1dO1O1O3S2`Q10Q2QQ10Q11Q12g013MS2aQ1bO1Q2ap,1dO1O3S2bQ11Q12g014lS2cQ1bO1Q2cp,1dO1O3S2dO2S2eO2S2fQ2OQ2^pB1000S2gf0Q2`Q2fQ10Q2QQ2eQ2gf0Q2QQ2eQ10Q2bQ2dQ2gf0Q2bQ2dQ2OQ10Q2KQ2NQ2^f0Q2KQ2NQ1XQ1AQ1AQ1bfEO4Q11Q12Q2UQ1YO3g016NQ1Mg016kg018Pg01:2g01;Wp,1dg01=7Q12g01>OS2hp,1dO1Q17Q2hp,1dO1Q1Ag01?nS2iQ1IQ1AQ13p,1dO1O2O1O6O2S2jQ2iQ1Ig01ADQ2jO1Q1AO2O1O2S2kQ1IQ1MQ2kO1Q1AO2O2S2lQ1Ig01BhQ2lO1Q1AO2O2S2mO1S2nQ1ZQ2mO1O2S2oQ1`Q1`Q10Q11Q1DQ1Eg01DLS2pg01EjS2qQ1`Q1af0g01GHQ2mQ2nO2S2rQ2mn0100000020101S2sg01HhS2tg01JJS2uQ2cQ2sO1S2vO1g01JjS2wQ2sO1Q2vQ2aQ2sO1S2xO4O2S2yQ2tQ2uQ2xO1g01LGS2zQ2yO1Q2xQ2xO4O2S2{O1Q1Ep,1dO1O3Q11Q12Q1GQ2{O1Q1Gp,1dO1O3O2f0g01MdS2|Q11Q1DQ1Ep,1dO1Q1Ep,1dO1O3S2}Q11Q12Q1Gp,1dO1Q1Gp,1dO1O3S2~Q21Q1DQ1Ep,1dO1O2S30Q21Q12Q1Gp,1dO1O2S31O4S32Q10Q11Q1DQ1EQ2pQ2qQ2rQ2tQ2uQ2cQ2rO1S33O1Q2wQ2rO1Q33Q2aQ2rO1S34O4O2S35Q2tQ2uQ34O1Q2zQ35O1Q34Q34O4O2S36O1Q1Ep,1dO1O3Q11Q12Q1GQ36O1Q1Gp,1dO1O3O2eQ32Q10Q11Q1DQ1EQ2pQ2qQ2mQ2tQ2uQ2cQ2mO1S37O1Q2wQ2mO1Q37Q2aQ2mO1S38O4O2S39Q2tQ2uQ38O1Q2zQ39O1Q38Q38O4O2S3:O1Q1Ep,1dO1O3Q11Q12Q1GQ3:O1Q1Gp,1dO1O3O2ei281bn0112801020101pB2128Q10Q11Q1DQ1Eg01N?Q1`Q1aQ2oQ2rQ2mn0100000020101O1S3;O1Q1Ep,1dO1O3Q11Q12Q1GQ3;O1Q1Gp,1dO1O3O2S3<eQ3<eQ10Q2SQ2TO2S3=eQ3=Q10Q2SQ2TQ2^f0Q2SQ2TQ2|Q2HQ2]fKQ2|Q2QQ2\f@Q2|Q2SQ2[f1Q2|Q2TQ2Zf0Q24Q12Q1YQ12Q10Q11Q12Q1eQ1IQ1If0Q2JO2Q2LO2O3Q2YO2pB0125Q24Q12Q1Kp,1dO1Q12Q10Q11Q12Q1eQ1IQ1IQ1Yf0O2S3>Q2LO2O3Q10Q2VQ10Q2WQ1NQ1Sf1O2pB1000Q2XQ16Q1SQ1Vf1Q1eO2O2pB1000O2O2O2pB0125Q24Q12Q2MQ12Q10Q11Q12Q1eQ1IQ25f0O2O3Q10Q2VQ10Q2WQ1NQ1SQ1Kp,1dO1O2S3?pB1000Q2XQ16Q1SQ1VQ1Kp,1dO1Q1eO2O2pB1000O2O2S3@O2pB0125Q24Q12Q1YQ12Q10Q11Q12Q1VQ1IQ1If0Q1Kp,1dO1O2Q1Mp,1dO1O2S3AQ1AO2S3BQ1IQ25Q2MO2S3CO3Q10Q10Q16Q17Q3BO2Q1NQ3BQ1QO2O2Q10Q11Q12Q3BQ17O3Q3?pB1000Q2XQ16Q1SQ1VQ1Kp,1dO1Q1VQ1IQ1If1Q1Kp,1dO1O2Q1Mp,1dO1O2S3DQ1AO2O2O2pB1000O2O2O2pB0125g01O\S3EQ12Q1Jp,1dO1Q12Q10Q16Q17Q3AO2S3FQ16Q3AQ1>O2O2pB0125S3GfWQ1YfVO6Q10Q16Q17Q26O2S3HQ16Q26Q1>O2S3IO2S3JQ3EQ12Q1Jp,1dO1Q12Q11Q12Q13p,1dO1Q3AO3pB0125S3KfYQ1YfWO6Q11Q12Q13p,1dO1Q26O3S3LQ2|Q11Q12Q1VQ26Q1AO2S3MQ3CO3Q10Q10Q16Q17Q3MO2Q1NQ3MQ1QO2O2S3NQ10Q11Q12Q3MQ17O3S3OQ3?pB1000S3PQ2XQ16Q1SQ1VQ1Kp,1dO1Q3MO2O2pB1000S3QO2S3RO2Q12Q12Q1hQ1iO1Q1jQ1iO1Q2@Q12Q2Af1g01P8S3SQ12O1O4S3TQ1lQ12O1Q1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q1{Q12Q1}Q12Q1}Q12Q2DQ1xO3S3UQ2EO3S3VQ1|O3S3WQ2BQ1}Q12Q3UQ1}Q12Q2EQ1|O3O3O4Q1yO7Q20Q23pB2120pB2121pB2122pB0123pB0126Q12Q12Q11Q12Q1VQ1IQ3>f1O2S3XQ1AO2S3YQ1IQ3>Q1If1Q1AO2O2O3pB1123pB1126f0Q1Mp,1dO1Q1Kp,1dO1O2S3ZpB2124Q2|Q3NQ3Rg01PVQ1OQ1PO2S3[Q1NQ17Q1OO2S3\Q16Q17Q1PO2Q1NQ17Q1QO2pB1000S3]pB1000S3^Q16Q17Q1OO2S3_g01Q>S3`g01QZQ1OQ1Pf1O3pB0000i292HapB0129S3aQ3_Q3`Q16Q17Q1QO2pB1000pB1129S3bf1Q21g01R>g01RdQ17Q1OO2O2Q3\eO1S3cQ3]Q12Q12Q1hQ1iO1Q1jQ1iO1Q3TQ1lQ12O1Q1mQ1nQ12O1Q1oQ1pQ1pQ1qg01SES3dQ1nQ12O1Q1oQ1pQ1pQ1qQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q1tQ12Q17O2S3eQ1vQ3VO4Q1yO7S3fQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q3VQ1vQ1tQ12Q1>O2O4Q1yO7O7S3gQ1zQ1pO1Q3dQ1nQ12O1Q1oQ1pQ1pQ1qQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q3eQ1vQ3WO4Q1yO7Q1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q3Wg01SiS3hg01TPQ12Q2Cg01U3Q1<O1O3S3iO4Q1yO7O7O8Q20Q23pB2120pB2121pB2122pB0123pB0126Q12Q12Q10Q16Q17Q3XO2Q16Q3XQ1>O2O2S3jQ10Q16Q17Q1VQ1IQ1IQ1Yf1O2f2O2S3kQ1AO2S3lO2Q1NQ3lQ1QO2O2pB1000pB1123pB1126f0Q1Mp,1dO1Q1Kp,1dO1f5O3S3mpB2124i2:6__sat6pB212:i2;6__sat5pB212;pB212:Q2|Q3PQ3QQ3Op-0p-0Q12Q12Q1hQ1iO1Q1jQ1iO1Q2@Q12Q3SQ12O1f1Q2AO4S3nQ1lQ12O1Q1mQ1nQ12O1Q1oQ1pQ1pQ1qQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q1{Q12Q1}Q12Q3UQ2FO3S3oQ1|O3Q2BQ3eO4Q1yO7Q1zQ1pO1Q1mQ1nQ12O1Q1oQ1pQ1pQ1qQ3dQ1nQ12O1Q1oQ1pQ1pQ1qQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q3eQ1vQ3oO4Q1yO7g01UQS3pQ1nQ12O1Q1oQ1pQ1pQ1qf4O6O7Q1zQ1pO1Q3pQ1nQ12O1Q1oQ1pQ1pQ1qf5O6O8O8Q20Q23pB2120pB2121pB2122pB0123pB0126i2<4__p1pB012<i2=4__p2pB012=p-0p-0Q12Q12Q11Q12Q3YQ17O3Q10Q16Q17Q3kO2S3qf3O2f5pB1000pB1000pB1123pB1126pB112<pB112=f0Q3?Q3IQ1Mp,1dO1Q1Kp,1dO1f1f3O6pB2124pB0000Q2XQ12Q12Q27Q1iQ28Q29Q12Q2:Q12Q2;Q2;Q2<O1O1O2Q29Q12Q2=Q2>O3O3Q2?O2Q1hQ1iO1O3S3rQ1jQ1iO1Q3TQ1lQ12O1Q1mQ1nQ12O1Q1oQ1pQ1pQ1qQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q3eQ1vQ1xO4Q1yO7Q1zQ1pO1Q1mQ1nQ12O1Q1oQ1pQ1pQ1qQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q1{Q12Q2EQ1xO3Q1vQ2DO4Q1yO7Q1zQ1pO1Q1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q1~Q1vQ1{Q12Q1xQ3WO3O4Q1yO7O8O8Q20Q23pB2120pB2121pB2122pB0123pB0126Q12Q12Q16Q17f0O2Q16Q1Vf2f1O2Q1YO2Q16Q1SQ1Vf2Q1VQ2GQ1AO2O2O2pB1000pB1000pB1123pB1126f0Q1Mp,1dO1Q1Kp,1dO1fXfYO4pB2124pB0000O4O4O4i2>2EMpB212>i2?2RMpB212?Q1Jp,1dO1fVO6Q10Q11Q12Q1eQ3CO3Q3@O2eQ2Lf6O6Q2Jf7O6Q2Uf5O6O4O4O4O4i2@2EHpB012@i2A2EZpB012Af1f0O2n2001000010121000000pB212Ai2B3W2'pB212Bi2C2ESpB012Ci2D2ELpB012Df1f0O2n2011000010121000000i2E1HpB012Ei2F2C4pB012Fi2G2C3pB012Gf1f0O2n2001000010121000000pB012Ei2H2C2pB012Hf1f0O2n2011000010121000000pB012Ei2I2C1pB012If1f0O2n2011000010121000000pB012Ef1f0O2n2011000010121000000pB012Ei2J2W'pB012Jf1f0O2n2111000010121000000i2K1apB212Ki2L1CpB012Lf0O1Q1^Q2|Q1@Q1AQ1Ap,1dO3Q10Q11Q12Q1Cp,1dO1Q1Cp,1dO1O3S3sQ10Q2}Q10Q2~Q10Q11Q12Q14p,1dO1Q1IQ1IQ1Jp,1dO1Q1Kp,1dO1O2Q1Mp,1dO1O2O3Q10Q10Q18Q1NQ14p,1dO1Q1QO2O2Q10Q11Q12Q14p,1dO1Q17O3Q3?pB1000Q1TQ11Q12Q1UQ1Ep,1dO1O1Q17O3O1S3tQ16Q1SQ1VQ1Kp,1dO1Q14p,1dO1O2O2pB1000O2O2O2S3uO2S3vO2S3wO2p,2FWQ2|Q3sQ3wQ21Q12Q1Cp,1dO1O2Q2|Q2}Q3vQ30Q2|Q2~Q3uQ31Q24Q12Q1YQ12Q10Q11Q12Q3AQ3AO3Q10Q10Q3FQ1NQ3AQ1QO2O2Q10Q11Q12Q3AQ17O3Q3?pB1000Q3tQ16Q1SQ1VQ1Kp,1dO1Q3DO2O2pB1000O2O2O2pB0125Q3EQ12Q1Jp,1dO1Q3Gf8Q1Yf7O6Q3JQ3EQ12Q1Jp,1dO1Q3Kf:Q1Yf8O6Q3LQ2|Q11Q12Q26Q26O3Q10Q10Q3HQ1NQ26Q1QO2O2S3xQ10Q11Q12Q26Q17O3S3yQ3?pB1000S3zQ3tQ16Q1SQ1VQ1Kp,1dO1Q26O2O2pB1000S3{O2S3|O2Q12Q12Q1hQ1iO1Q1jQ1iO1Q3TQ1lQ12O1Q1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q3VQ2BQ3VO4Q1yO7Q20Q23pB2120pB2121pB2122pB0123pB0126Q12Q12Q11Q12Q3XQ3XO3pB1123pB1126Q3ZpB2124Q2|Q3xQ3|Q3[Q3^Q3aQ3bQ3cQ3]Q12Q12Q1hQ1iO1Q1jQ1iO1Q3TQ1lQ12O1Q1mQ1nQ12O1Q1oQ1pQ1pQ1qQ3gQ1zQ1pO1Q3dQ1nQ12O1Q1oQ1pQ1pQ1qQ3fQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q3VQ3hQ3iO4Q1yO7O7O8Q20Q23pB2120pB2121pB2122pB0123pB0126Q12Q12Q3jQ10Q3qQ1NQ3kQ1QO2O2pB1000pB1123pB1126Q3mpB2124i2M6__sat4pB212Mi2N6__sat3pB212NpB212MQ2|Q3zQ3{Q3yQ12Q12Q3rQ1jQ1iO1Q3nQ1lQ12O1Q1mQ1nQ12O1Q1oQ1pQ1pQ1qQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q3oQ2BQ3eO4Q1yO7Q1zQ1pO1Q1mQ1nQ12O1Q1oQ1pQ1pQ1qQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q2FQ3hQ1uO4Q1yO7Q1zQ1pO1Q1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q1~Q3hQ1xO4Q1yO7O8O8Q20Q23pB2120pB2121pB2122pB0123pB0126Q12Q12Q11Q12Q3XQ17O3Q1Nf2Q1[O2Q1NQ1Sf2O2pB1000pB1000pB1123pB1126f0Q1Mp,1dO1Q1Kp,1dO1f1f4O4pB2124pB0000Q3tQ12Q12Q1hQ1iO1Q1jQ1iO1Q3TQ1lQ12O1Q1mQ1nQ12O1Q1oQ1pQ1pQ1qQ1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q2EQ3hQ1uO4Q1yO7Q1zQ1pO1Q1rQ1nQ12O1Q1oQ1pQ1pQ1qQ1sQ12Q1~Q1vQ1{Q12Q1xQ3VO3O4Q1yO7O8Q20Q23pB2120pB2121pB2122pB0123pB0126Q12Q12Q1Nf1Q1[O2Q16Q1SQ1Vf1Q3kO2O2pB1000pB1123pB1126f0Q1Mp,1dO1Q1Kp,1dO1f4O3pB2124pB0000O4O4O4pB212>pB212?Q1Jp,1dO1f7O6Q3ueO4O4O4O4pB012Lf0O1n200212800001021100011000i2O2b0pB212OpB2128Q1Wei2P2INpB212Pi2Q2LKpB212Qi2R2SLpB212Ri2S2W2pB212SpB012?pB012>f1f0O2n2001000010121000000pB212Ko").
Qed.

  Theorem fill_window_eqg : fill_window d = fill_window_high (fwB (fwA d) (moreA d)).
  Proof.
    destruct fw_more_eqg as [EM RM]. destruct fwA_factsg as (W' & _ & EZ & _ & EMA & RMA & ZLA & FULL).
    pose proof (wf_ws _ _ _ FW) as W1. pose proof (wf_ai _ _ _ W') as RA. pose proof (wf_sl _ _ _ W') as SL'. pose proof (wf_wsz _ _ _ W') as W2'.
    unfold fill_window. rewrite W1. change 263%nat with (S 262). rewrite fill_window_loop_step, fill_window_body_eq.
    rewrite W1. change (32768 + (32768 - MIN_LOOKAHEAD)) with 65274.
    assert (E1 : (if 65274 <=? ds_strstart d then (fw_slide d 32768 (fw_more d), wrap32 (fw_more d + 32768)) else (d, fw_more d)) = (fwA d, moreA d)).
    { unfold fwA, moreA, slide_cond. destruct (65274 <=? ds_strstart d); rewrite EM; [| reflexivity].
      f_equal. apply wrap32_id. pose proof (wf_sl _ _ _ FW). pose proof (wf_wsz _ _ _ FW). unfold fw_more0 in *. lia. }
    rewrite E1. unfold fwB. f_equal.
    destruct (Z.eqb_spec (cs_avail_in (ds_strm (fwA d))) 0) as [A0|A1]; [reflexivity|].
    pose proof (proj1 (read_buf_wf 32768 32768 (fwA d) (ds_strstart (fwA d) + ds_lookahead (fwA d)) (moreA d) W' eq_refl ltac:(lia) ltac:(lia))) as W2.
    cbv zeta in W2.
    destruct (read_buf_small (fwA d) (ds_strstart (fwA d) + ds_lookahead (fwA d)) (moreA d)) as (R1 & R2 & R3 & R4 & R5 & _).
    revert W2 R1 R2 R3 R4 R5.
    generalize (read_buf (fwA d) (RB_window (ds_strstart (fwA d) + ds_lookahead (fwA d))) (moreA d)). intros [s2 n]. cbn [fst snd]. intros.
    destruct (fw_insert_wf 32768 32768 (set_lookahead s2 (ds_lookahead s2 + n)) ltac:(unfold rb_len in R1; destruct W2; constructor; dsred; try assumption; destruct (Z.ltb_spec (moreA d) (cs_avail_in (ds_strm (fwA d)))); lia)) as (_ & _ & EL3 & _ & EA3).
    rewrite EL3, EA3. dsred. rewrite R3, R2.
    destruct (Z.eq_dec (cs_avail_in (ds_strm (fwA d)) - rb_len (fwA d) (moreA d)) 0) as [Z0|Z1].
    - rewrite Z0. cbn [Z.eqb negb]. rewrite andb_false_r. reflexivity.
    -
      assert (En : n = moreA d) by (unfold rb_len in R1, Z1; destruct (Z.ltb_spec (moreA d) (cs_avail_in (ds_strm (fwA d)))); lia).
      specialize (FULL A1).
      replace (ds_lookahead (fwA d) + n <? MIN_LOOKAHEAD) with false by (symmetry; apply Z.ltb_ge; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
      reflexivity.
  Qed.
End ONE.

Definition rbn_strm (s : deflate_state) (l : list Z) (n : Z) : cstrm :=
  let st := ds_strm s in
  let st1 := cset_avail_in st (cs_avail_in st - n) in
  let st2 := if ds_wrap s =? 1 then cset_adler st1 (adler32_upd (cs_adler st) l) else st1 in
  cset_total_in (cset_next_in st2 (cs_next_in st + n)) (wrap64 (cs_total_in st + n)).

Lemma read_buf_eqn : forall s off more n, n = rb_len s more -> 0 < n -> ds_wrap s <> 2 ->
  read_buf s (RB_window off) more
  = (set_strm (set_window s (arr_upd (ds_window s) off (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)))
              (rbn_strm s (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n) n), n).
Proof.
  intros s off more n En Pn W2. unfold read_buf, rbn_strm. unfold rb_len in En. cbv zeta. rewrite <- En.
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  dsred. destruct (Z.eqb_spec (ds_wrap s) 1) as [E1|E1]; [reflexivity|].
  replace (ds_wrap s =? 2) with false by (symmetry; apply Z.eqb_neq; exact W2). reflexivity.
Qed.

Lemma rb_len_range : forall s more, 0 <= cs_avail_in (ds_strm s) -> 0 <= more ->
  0 <= rb_len s more <= more /\ rb_len s more <= cs_avail_in (ds_strm s) /\ (rb_len s more = 0 <-> (more = 0 \/ cs_avail_in (ds_strm s) = 0)).
Proof. intros s more Ha Hm. unfold rb_len. destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia. Qed.

Lemma fwB_pos : forall s1 more, cs_avail_in (ds_strm s1) <> 0 ->
  fwB s1 more = fw_insert (set_lookahead (fst (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more))
                                        (ds_lookahead (fst (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more))
                                         + snd (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more))).
Proof. intros s1 more A. unfold fwB. replace (cs_avail_in (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact A). reflexivity. Qed.

Lemma fwB_g0 : forall s1 more, cs_avail_in (ds_strm s1) <> 0 -> rb_len s1 more = 0 ->
  fwB s1 more = fw_insert (set_lookahead s1 (ds_lookahead s1 + 0)).
Proof.
  intros s1 more A Z0. rewrite (fwB_pos s1 more A). unfold read_buf. cbv zeta. unfold rb_len in Z0. rewrite Z0. cbn [Z.eqb fst snd]. reflexivity.
Qed.

Lemma fwB_gn : forall s1 more n, cs_avail_in (ds_strm s1) <> 0 -> n = rb_len s1 more -> 0 < n -> ds_wrap s1 <> 2 ->
  fwB s1 more
  = fw_insert (set_lookahead
      (set_strm (set_window s1 (arr_upd (ds_window s1) (ds_strstart s1 + ds_lookahead s1) (arr_slice (cs_input (ds_strm s1)) (cs_next_in (ds_strm s1)) n)))
                (rbn_strm s1 (arr_slice (cs_input (ds_strm s1)) (cs_next_in (ds_strm s1)) n) n))
      (ds_lookahead s1 + n)).
Proof.
  intros s1 more n A En Pn W2. rewrite (fwB_pos s1 more A). rewrite (read_buf_eqn s1 _ more n En Pn W2). cbn [fst snd]. dsred. reflexivity.
Qed.

Definition rbn_adler (s : deflate_state) (l : list Z) : Z :=
  if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) l else cs_adler (ds_strm s).

Lemma rbn_cells : forall L s l n p1 p2 p3 resv,
  zs_call_cells L (rbn_strm s l n) p1 p2 p3 resv =
  [C8 (Z_to_bv 64 (dl_NI L + (cs_next_in (ds_strm s) + n))); C4 (Z_to_bv 64 (cs_avail_in (ds_strm s) - n)); CB 4 p1;
   C8 (Z_to_bv 64 (wrap64 (cs_total_in (ds_strm s) + n)));
   C8 (Z_to_bv 64 (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm s))))); C4 (Z_to_bv 64 (cs_avail_out (ds_strm s))); CB 4 p2;
   C8 (Z_to_bv 64 (cs_total_out (ds_strm s)));
   C8 (Z_to_bv 64 (msg_ptr (cs_msg (ds_strm s)))); C8 (Z_to_bv 64 (dl_As L)); C8 (Z_to_bv 64 Z_ZCALLOC); C8 (Z_to_bv 64 Z_ZCFREE); C8 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 (cs_data_type (ds_strm s))); CB 4 p3; C8 (Z_to_bv 64 (rbn_adler s l)); C8 resv].
Proof.
  intros. unfold zs_call_cells, zs_priv_cells, rbn_strm, rbn_adler. destruct (ds_wrap s =? 1); reflexivity.
Qed.

Lemma rbn_avail_in : forall s l n, cs_avail_in (rbn_strm s l n) = cs_avail_in (ds_strm s) - n.
Proof. intros. unfold rbn_strm. destruct (ds_wrap s =? 1); reflexivity. Qed.

