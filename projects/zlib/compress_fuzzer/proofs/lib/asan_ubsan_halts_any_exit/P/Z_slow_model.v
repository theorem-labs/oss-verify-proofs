(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_slow_model.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 ZCorollaries SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_slow_model () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z9bits_inj'C56Stdlib6ZArith6BinInt1Z4landC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z7testbitC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z3ltbC35stdpp7tactics<f_equal_helpK47Corelib4Init5Logic2eq01C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1ZAmod_pow2_bits_lowC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z6bits_0C56Stdlib6ZArith6BinInt1Z?bits_above_log2K46Stdlib9micromega=RingMicromega3Op203C56Stdlib6ZArith6BinInt1Z4log2C56Stdlib6ZArith6BinInt1Z<log2_lt_pow2K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03C46Stdlib4Bool4Bool<andb_false_rC56Stdlib6ZArith6BinInt1Z9land_spec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma tr_flush_bits_strm' : forall s, ds_strm (tr_flush_bits s) = ds_strm s.
Proof. intros s. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; reflexivity. Qed.

Definition fbo1 (X : deflate_state) (last : Z) : deflate_state := tr_flush_block X (fb_buf X) (fb_len X) last.
Definition fbo2 (X : deflate_state) (last : Z) : deflate_state := set_block_start (fbo1 X last) (ds_strstart (fbo1 X last)).
Definition fbo3 (X : deflate_state) (last : Z) : deflate_state := tr_flush_bits (fbo2 X last).

Lemma fbo_eq : forall X last,
  flush_block_only X last = (if fp_len (fbo3 X last) =? 0 then fbo3 X last else fp_tail (fbo3 X last) (fp_len (fbo3 X last))).
Proof. intros X last. unfold flush_block_only. cbv zeta. rewrite flush_pending_eq. unfold fbo3, fbo2, fbo1, fb_buf, fb_len. reflexivity. Qed.

Lemma tfb_keep : forall X last,
  ds_strstart (fbo1 X last) = ds_strstart X /\ ds_lookahead (fbo1 X last) = ds_lookahead X
  /\ cs_out_rev (ds_strm (fbo1 X last)) = cs_out_rev (ds_strm X)
  /\ cs_avail_out (ds_strm (fbo1 X last)) = cs_avail_out (ds_strm X).
Proof.
  intros X last. unfold fbo1.
  pose proof (tfb_lz_view X (fb_buf X) (fb_len X) last) as V. unfold lz_view in V.
  split; [congruence|]. split; [congruence|].
  rewrite tr_flush_block_strm. destruct (_ && _); [destruct (ds_strm X)|]; split; reflexivity.
Qed.

Lemma fbo3_strm : forall X last, ds_strm (fbo3 X last) = ds_strm (fbo1 X last).
Proof. intros X last. unfold fbo3, fbo2. rewrite tr_flush_bits_strm'. reflexivity. Qed.

Lemma cs_emit_out_len' : forall c l, length (cs_out_rev (cs_emit c l)) = (length (cs_out_rev c) + length l)%nat.
Proof.
  intros c l. unfold cs_emit. destruct c as [ci cn ca o cao cti cto cm cd cad]. cbn [DeflateState.cs_out_rev cset_out_rev].
  rewrite rev_append_rev, length_app, length_rev. lia.
Qed.

Lemma fp_tail_out : forall s len,
  cs_out_rev (ds_strm (fp_tail s len)) = cs_out_rev (cs_emit (ds_strm s) (arr_slice (ds_pending_buf s) (ds_pending_out s) len)).
Proof. intros s len. unfold fp_tail. cbv zeta. destruct (_ - _ =? 0); reflexivity. Qed.

Lemma fbo_out_mono : forall X last,
  (length (cs_out_rev (ds_strm X)) <= length (cs_out_rev (ds_strm (flush_block_only X last))))%nat.
Proof.
  intros X last. rewrite fbo_eq. destruct (tfb_keep X last) as (_ & _ & EO & _).
  pose proof (fbo3_strm X last) as ES.
  destruct (fp_len (fbo3 X last) =? 0).
  - rewrite ES, EO. lia.
  - rewrite fp_tail_out, cs_emit_out_len', ES, EO. lia.
Qed.

Lemma flush_ok_fbo : forall X last, flush_ok X last -> ds_lit_bufsize X = 16384 ->
  fb_safe X (fb_buf X) (fb_len X) last /\ SendModel.BINV 65536 X /\ 0 <= ds_strstart X - ds_block_start X < 2 ^ 32
  /\ - 2 ^ 63 <= ds_block_start X /\ 0 <= ds_strstart X <= 2 * ds_w_size X /\ 0 <= ds_lookahead X <= 2 * ds_w_size X
  /\ (forall j, 0 <= j < 2 * ds_w_size X -> 0 <= arr_get (ds_window X) j < 256)
  /\ SendModel.BINV 65536 (fbo2 X last) /\ ds_pending (fbo3 X last) <= 65536
  /\ 0 <= ds_pending (fbo3 X last) < 2 ^ 31 /\ 0 <= ds_pending_out (fbo3 X last)
  /\ ds_pending_out (fbo3 X last) + fp_len (fbo3 X last) <= 65536
  /\ 0 <= cs_total_out (ds_strm (fbo3 X last)) < 2 ^ 64.
Proof. intros X last F LB. unfold flush_ok in F. rewrite LB in F. exact F. Qed.

Lemma fbo_buf_ok : forall X last, flush_ok X last -> ds_w_size X = 32768 ->
  fb_buf_okP (fb_buf X) (fb_len X) /\ fb_len X = ds_strstart X - ds_block_start X
  /\ (0 <= ds_block_start X -> fb_buf X = Some (ds_block_start X)) /\ (ds_block_start X < 0 -> fb_buf X = None).
Proof.
  intros X last F Hw. unfold flush_ok in F. cbv zeta in F. destruct F as (_ & _ & Hd & _ & Hs & _).
  apply (fb_buf_ok_core X); [exact Hd| exact Hs| lia].
Qed.

Lemma land_low_irrel : forall a b hm, 0 <= hm < 2^31 -> a mod 2^32 = b mod 2^32 -> Z.land a hm = Z.land b hm.
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_slow_model ()) [] "p%1p%2p%3p'2g0000S10Q10Q10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17g004DS1;Q1;Q1;Q1;Q19O1O1O1O1S1<O1S1=O2S1>O2S1?O2S1@g004iS1AQ10g005CS1Bf3Q16Q1:Q17Q18Q18Q18Q18Q18Q19O1O1O1O1O1O1S1CO2S1DO2Q1Bf2Q1DO2O3g005cg006FS1Ef4f2O2Q1Ef3f2O2Q10Q14g006dS1Fg007BS1Gg007bS1Hg008@S1If6f1O2Q1If4f1O2S1JO2Q1GQ1AQ1Gf0Q1IQ1Ef6f5O2f2O2O3i201bpB0120Q1FQ1GQ1HQ1If5f1O2Q1JO2Q1GQ1AQ1GQ1HQ1If7f2O2Q1If5f2O2O2f0O3pB0120g008af1Q1=O2g009CS1KQ15f1Q1=O2Q12Q1=f1O2g009gS1Lf1Q1=O2O3Q1Lf2Q1=O2Q1GQ1KQ15f3Q1=O2Q12Q1=f3O2S1MQ1AQ1GQ1HQ1If:f5O2S1NQ1If8f5O2S1OO2Q1HQ1If9f5O2S1PQ1OO2O3f1Q15f4Q1=O2g00:DS1QQ1GQ1GQ1HQ1NO1Q1HQ1PO1Q1OQ1OQ1QQ1GQ1GQ1GpB1000Q1HQ1HQ1NQ1Pg00:aS1RQ1GQ1GQ1GpB1000pB1000Q1HO2g00;;S1SQ1GQ1IQ1Bf:Q1DO2S1Tf5O2Q1GQ1AQ1Gf0Q1If:f6O2S1UO3pB0120Q1SQ1GQ1IQ1Bf9Q1DO2S1Vf5O2S1WQ1GQ1AQ1GQ1IQ1Bf;Q1DO2f6O2f0O3pB0120Q1FQ10Q1VQ10Q1AQ1GQ1If0f6O2Q1IQ1Tf6O2O3i211zpB0121Q1RQ1GQ1WO2Q1Tf6O6Q1Pg00;WS1Xf9Q1Cf5g00<BS1YQ1:Q1CO2S1ZQ15Q13Q1:O2S1[Q12Q13Q1CO2Q15Q13Q1DO2S1\pB1000pB1000S1]Q12Q13Q1:O2S1^g00<jS1_g00=FS1`Q1:Q1Cf1O3pB0000i222HapB0122S1aQ1^Q1_Q12Q13Q1DO2S1bpB1000pB1122S1cQ1YQ1:Q1=O2S1dQ1[Q12Q13Q1=O2Q15Q13Q1>O2S1epB1000pB1000S1fQ1^Q1_Q1`Q1:Q1=f1O3pB0000pB0122S1gQ1^Q1_Q12Q13Q1>O2pB1000pB1122S1hg00=jS1if=Q1DO2Q12Q13f=O2Q1bQ12Q13Q1Bf?Q1DO2O2pB1000pB1000Q1if?Q1DO2Q12Q13f?O2Q1bQ12Q13Q1BfAQ1DO2S1jO2pB1000pB1000g00>[S1kf@Q1DO2g00?<S1lQ1AQ10Q1DQ13O3S1mO1S1nQ1AQ10fAg00?US1og00@2S1pQ1Dg00@OS1qfAQ1DO2O2Q1jO2O3pB1000g00@lS1rfAQ1DO2Q1\Q11Q12Q13Q1BfBQ1DO2S1sO2S1tQ15Q1sQ1DO2O2pB1000g00ASS1ufBQ1DO2Q15Q1DQ13O2S1vQ11Q15Q1DQ1BfCQ1DO2S1wO2Q12Q1wQ13O2O2pB1000g00B:S1xfCQ1DO2Q1mQ1AQ10Q1qfDQ1DO2S1yQ13O3pB1000g00B`S1zfDQ1DO2Q1mQ1AQ10Q1BfEQ1DO2S1{fEO3pB1000Q1qfEQ1DO2S1|Q10Q1BfFQ1DO2S1}Q10Q1kfFQ1DO2Q1nQ1AQ10fGQ1oQ1pQ1DQ1qfGQ1DO2S1~O2Q1BfGQ1DO2S20O2O3pB1000Q1rfGQ1DO2Q1\Q11Q12Q13Q1BfHQ1DO2S21O2Q15Q21Q1DO2O2pB1000Q1ufHQ1DO2Q1vQ11Q15Q1DQ1BfIQ1DO2S22O2Q12Q22Q13O2O2pB1000Q1xfIQ1DO2Q1mQ1AQ10Q1qfJQ1DO2S23Q13O3pB1000Q1zfJQ1DO2Q1mQ1AQ10Q1BfKQ1DO2S24fKO3pB1000Q1qfKQ1DO2S25Q10Q1BfLQ1DO2S26Q10Q11Q12Q13fLO2Q15fLQ1>O2Q15fJQ1CO2fKQ12Q13fNO2Q15fOQ1>O2S27Q10g00CFS28g00CfS29O1g00DRS2:Q29O1g00E2S2;Q10f1O2S2<g00EPS2=Q10O1g00EnS2>g00FRS2?Q10O1g00G=S2@g00G\S2AQ2Ag00H<S2Bg00H\S2CQ2?Q10O1Q2@Q2AQ2AQ2Bg00I@S2DQ10g00IkS2EQ10Q19O2S2Fg00JNS2Gg00K5S2HQ10Q1=O2S2IO4g00KXS2JO7S2Kg00L8S2LQ2AO1Q2CQ2?Q10O1Q2@Q2AQ2AQ2BQ2DQ10Q2FQ2GQ2HQ10Q1CO2O4Q2JO7O8g00LZQ2?Q10O1Q2BO2S2Mg00M<f0f2Q1RQ1Gg00MnS2NO2Q1AQ1Gg00NNf0f2O2Q2NO3dg00O:Q10Q13f1O3O4S2Oi234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126Q10Q15f0Q1=O2S2PQ15f1Q1CO2pB1000pB1126f0fNfIO2i277__arithpB2127i283H10pB0128i292H9pB0129f1f0O2n2001000000121000000i2:2r0pB212:i2;2q0pB212;i2<2H8pB212<i2=2H7pB212=i2>2H6pB212>i2?2H5pB212?i2@2H4pB212@i2A1rpB212Ai2B1qpB212Bi2C2H3pB212Ci2D2H2pB212Di2E2H1pB212Ei2F2H0pB212Fi2G1HpB212Gi2H6__sat0pB212Hi2I6__sat1pB212Ii2J6__sat2pB212Ji2K6__sat3pB212Ki2L6__sat4pB212Li2M6__sat5pB212MS2QO4O6Q1NQ1Xf:Q1Cf5Q2QO4O6O8Q1RQ1GQ1OO2O8i2N2HlpB012Nf0O1Q12Q1=f4O2g00OYQ1GQ1Og00P5S2Rg00PUf8Q13O2g00Q5S2SQ1AQ10f8Q13O3S2TQ1lQ2TO1O2Q2SQ1AQ10f9Q13O3S2UQ1lQ2UO1Q1AQ1GQ1If:f7O2Q2RO3f0Q1AQ10f:Q13O3S2VQ1FQ10Q13Q10Q1@Q1AQ1GQ1If1f:O2Q2RO3i2O2HmpB112Oi2P2hmpB012PQ11Q12Q13Q13O2Q1eO2g00QUf9O1pB012Of;f0f:O7i2Q1epB012Qf0O1Q1lQ2VO1g00R5f;f8Q1ZQ1]Q1aQ1cQ1dQ1fQ1gQ1hQ1if@Q1DO2Q12Q13f@O2Q1bQ1tpB1000pB1000Q1ifBQ1DO2Q12Q13fBO2Q1bQ12Q13Q1BfDQ1DO2S2WO2pB1000pB1000Q1kfCQ1DO2Q1nQ1AQ10fDQ1oQ1pQ1DQ1yO2Q2WO2O3pB1000Q1rfDQ1DO2Q1\Q11Q12Q13Q1{O2S2XQ15Q1{Q1DO2O2pB1000Q1ufEQ1DO2Q1vQ11Q15Q1DQ1}O2Q12Q1}Q13O2O2pB1000Q1xfFQ1DO2Q1mQ1AQ10Q1~Q13O3pB1000Q1zfGQ1DO2Q1mQ1AQ10Q21fHO3pB1000Q1qfHQ1DO2S2YQ10Q22Q10Q1kfIQ1DO2Q1nQ1AQ10fJQ1oQ1pQ1DQ23O2Q1BfJQ1DO2S2ZO2O3pB1000Q1rfJQ1DO2Q1\Q11Q12Q13Q24O2Q15Q24Q1DO2O2pB1000Q1ufKQ1DO2Q1vQ11Q15Q1DQ26O2Q12Q26Q13O2O2pB1000Q1xfLQ1DO2Q1mQ1AQ10Q1qfMQ1DO2Q13O3pB1000Q1zfMQ1DO2Q1mQ1AQ10Q1BfNQ1DO2fNO3pB1000Q1qfNQ1DO2S2[Q10Q1BfOQ1DO2S2\Q10Q11Q12Q13fOO2Q27Q12Q13fPO2S2]fNQ12Q13fQO2Q15fRQ1>O2Q10Q28Q29O1Q2:Q29O1Q2<Q2=Q10O1Q2>Q2?Q10O1Q2@Q2AQ2AQ2BQ2CQ2?Q10O1Q2@Q2AQ2AQ2BQ2DQ10Q2HQ10Q13O2S2^g00R^S2_Q2FO4Q2JO7S2`Q2LQ2AO1Q2`O8Q2MQ2OpB2123pB2124pB2125pB0126Q10Q14Q12Q13f1O2S2apB1000pB1126f0fTf2O2pB2127pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MQ10Q10Q15Q13f1O2S2bQ11Q15f2Q16Q1:f1O2O2Q15g00SES2cf3O1f2O2pB1000S2dQ15Q2cf2O1f1O2Q15f3Q16Q1:f2O2O2S2epB1000Q2eQ15Q2cf4O1f3O2pB1000g00Scf2f1f0O3f1n2001000000120000000pB0000pB0120i2R1apB012RQ10Q10Q2bQ2dpB1000pB1120pB112Rf0f<Q1=Q1ZQ1]Q1aQ1cQ1dQ1fQ1gQ1hQ1ifAQ1DO2S2fQ12Q13fAO2Q1bQ12Q13Q1wO2pB1000pB1000S2gQ1ifCQ1DO2S2hQ12Q13fCO2Q1bQ2XpB1000pB1000S2iQ1kfDQ1DO2S2jQ1nQ1AQ10fEQ1oQ1pQ1DQ1|O2Q1{O2O3pB1000S2kQ1rfEQ1DO2S2lQ1\Q11Q12Q13Q1}O2Q15Q1}Q1DO2O2pB1000S2mQ1ufFQ1DO2S2nQ1vQ11Q15Q1DQ20O2Q12Q20Q13O2O2pB1000S2oQ1xfGQ1DO2S2pQ1mQ1AQ10Q2YQ13O3pB1000S2qQ1zfHQ1DO2S2rQ1mQ1AQ10Q22fIO3pB1000S2sQ1qfIQ1DO2S2tQ10Q2ZQ10Q1kfJQ1DO2S2uQ1nQ1AQ10fKQ1oQ1pQ1DQ25O2Q24O2O3pB1000S2vQ1rfKQ1DO2S2wQ1\Q11Q12Q13Q26O2Q15Q26Q1DO2O2pB1000S2xQ1ufLQ1DO2S2yQ1vQ11Q15Q1DQ1BfMQ1DO2S2zO2Q12Q2zQ13O2O2pB1000S2{Q1xfMQ1DO2S2|Q1mQ1AQ10Q2[Q13O3pB1000S2}Q1zfNQ1DO2S2~Q1mQ1AQ10Q2\fOO3pB1000S30Q1qfOQ1DO2S31Q10Q1BfPQ1DO2S32Q10Q11Q2]Q15fPQ1>O2S33Q15Q13fQO2fOQ12Q13fRO2S34Q15fSQ1>O2S35Q10Q28Q29O1Q2:Q29O1Q2<Q2=Q10O1Q2>Q2?Q10O1Q2@Q2AQ2AQ2Bg00TIS36Q2?Q10O1Q2@Q2AQ2AQ2BQ2CQ2?Q10O1Q2@Q2AQ2AQ2BQ2DQ10Q2Fg00TmS37Q2^O4Q2JO7O6Q2LQ2AO1Q2>Q2?Q10O1Q2@Q2AQ2AQ2BQ2`Q2LQ2AO1Q2CQ2?Q10O1Q2@Q2AQ2AQ2BQ2DQ10Q2^Q2GQ2FO4Q2JO7O8O8Q2MQ2OpB2123pB2124pB2125pB0126Q10Q1AQ10f0Q13O3g00UTS38pB1000Q2aQ15Q13f2O2pB1000pB1000pB1126f0fUfJf2O3pB2127pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MQ1ZQ1]Q1aQ1cQ1dQ1fQ1gQ1hQ2fQ2gQ2hQ2iQ2jQ2kQ2lQ2mQ2nQ2oQ2pQ2qQ2rQ2sQ2tQ10Q2ZQ10Q2uQ2vQ2wQ2xQ2yQ2{Q2|Q2}Q2~Q30Q31Q10Q32Q10Q11Q2]Q33Q15fQQ1>O2fOQ34Q35Q10Q28Q29O1Q2:Q29O1Q2<Q2=Q10O1Q2>Q2?Q10O1Q2@Q2AQ2AQ2BQ2CQ2?Q10O1Q2@Q2AQ2AQ2BQ2DQ10Q2FQ2Gg00V1Q10Q2HQ10Q1:O2g00VTQ1<O1O3O4Q2JO7S39Q2LQ2AO1Q39O8Q2MQ2OpB2123pB2124pB2125pB0126Q10Q1?Q15f1Q1>O2pB1000pB1126f0fUf1O2pB2127pB0128pB0129f1f0O2n2001000000121000000pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MO4pB212GQ15Q2cf;O1Q1=O2Q1ZQ1]Q1aQ1cQ1dQ1fQ1gQ1hQ2fQ2gQ2hQ2iQ2jQ2kQ2lQ2mQ2nQ2oQ2pQ2qQ2rQ2sQ2tQ10Q2ZQ10Q2uQ2vQ2wQ2xQ2yQ2{Q2|Q2}Q2~Q30Q31Q10Q32Q10Q11Q2]Q33Q15Q2cfQO1fNO2fOQ34Q35Q10Q10Q10g00W2Q29g00WRg00X>S3:Q10g00XgS3;Q10g00YPS3<Q3<Q3<Q3<g00YoS3=O1O1S3>O1O1O2Q3:Q10Q3;Q10Q3>O2Q3;Q10Q3=O2O3O3g00ZNO2Q28Q29O1O3Q2:Q29O1g00[:Q10Q2;Q10f2O2f1Q2;Q10f3O2O4Q2=Q10O1Q2>Q2?Q10O1Q2@Q2AQ2AQ2BQ2KQ2LQ2AO1Q2>Q2?Q10O1Q2@Q2AQ2AQ2BQ36Q2?Q10O1Q2@Q2AQ2AQ2BQ2CQ2?Q10O1Q2@Q2AQ2AQ2BQ2DQ10Q2EQ10Q1;Q19O1O2S3?Q37Q2^O4Q2JO7O6Q2LQ2AO1Q2>Q2?Q10O1Q2@Q2AQ2AQ2BQ2CQ2?Q10O1Q2@Q2AQ2AQ2BQ2DQ10Q2IQ2_Q2EQ10Q18Q19O1O2S3@O4Q2JO7Q2LQ2AO1Q2>Q2?Q10O1Q2@Q2AQ2AQ2BQ2CQ2?Q10O1Q2@Q2AQ2AQ2BQ2DQ10Q2^Q2_Q3?O4Q2JO7Q2LQ2AO1Q2CQ2?Q10O1Q2@Q2AQ2AQ2BQ2DQ10Q2FQ2GQ3@O4Q2JO7O8O8O8O8Q2MQ2OpB2123pB2124pB2125pB0126i2S4__x2pB012Si2T4__x3pB012TQ10Q10Q10Q2PQ1AQ10f3Q13O3Q38pB1000Q1MQ12Q13f5O2Q15f4f5O2pB1000pB1000pB1000pB1000pB1126pB112SpB112Tf0fUfRQ2cfUO1fIfJfMf2O7pB2127i2U3H11pB012UpB0128f1f0O2n2001000000121000000pB212:pB212;pB2129pB212<pB212=pB212>pB212?pB212ApB212BpB212@pB212CpB212DpB212EpB212FpB212HpB212IpB212JpB212KpB212LpB212MpB212GO4i2V2NZpB012Vf0O1i2W1si2X1nn200112W00021112Q1112XpB212WO4Q1AQ1GQ2RQ1OO3Q1SQ1GQ2RQ1GQ1AQ1GQ1HQ1If<f7O2f0O2Q1HQ1If;f7O2S3Af0O2O3pB0120Q1FQ1GQ2RQ1GQ1AQ1Gf0Q1HQ3AQ2RO2O3pB0120Q1FQ1GQ2RQ1GQ1AQ1GQ2Rf0O3pB0120Q1RQ1GQ2RO2Q1HQ1UQ2RO2g00[XS3BQ1UO1O6Q1HQ1If;f6O2S3CQ2RO2Q3BQ3CO1O6Q1If9f6O2f0O6pB212GpB012Nf0O1n200212000000021100011000i2Y2b1pB212Yi2Z2b0pB212ZQ1IQ1Ef5f4O2f1O2g00\8S3Df5f4f1O3O6Q1IQ1Ef6f4O2f1O2Q3Df6f4f1O3O6i2[2HnpB012[pB012XO3i2\1EpB012\pB012OpB012PpB0120pB012Ro").
Qed.

Lemma lxor_mod32 : forall a c, (Z.lxor a c) mod 2^32 = Z.lxor (a mod 2^32) (c mod 2^32).
Proof. intros a c. apply SymEx2Expr.lxor_mod. lia. Qed.

Lemma swrap32_mod64_mod32 : forall v, (bv_swrap 32 v mod 2^64) mod 2^32 = v mod 2^32.
Proof.
  intros v. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma hash_mach : forall s ih c, 0 <= ds_hash_shift s < 32 -> 0 <= ds_hash_mask s < 2^31 ->
  Z.land (Z.lxor (bv_swrap 32 (Z.shiftl ih (ds_hash_shift s mod 32)) mod 18446744073709551616) (c mod 18446744073709551616)) (ds_hash_mask s)
  = update_hash s ih c.
Proof.
  intros s ih c Hs Hm. unfold update_hash. rewrite (Z.mod_small (ds_hash_shift s) 32) by lia.
  apply land_low_irrel; [exact Hm|]. rewrite !lxor_mod32. change 18446744073709551616 with (2^64).
  rewrite swrap32_mod64_mod32, wrap32_mod, Z.mod_mod by lia. f_equal.
  apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

Lemma update_hash_range : forall s ih c, 0 <= ds_hash_mask s -> 0 <= update_hash s ih c <= ds_hash_mask s.
Proof. intros s ih c Hm. unfold update_hash. rewrite Z.land_comm. apply SymEx2Expr.land_upper. exact Hm. Qed.

Lemma shl32_shr31 : forall h, 0 <= h < 2^32 -> Z.shiftr (Z.shiftl h 32 mod 18446744073709551616) 31 = 2 * h.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Definition ILI (X : deflate_state) : Prop :=
  0 <= ds_strstart X /\ 0 <= ds_ins_h X < 2^31 /\ ds_hash_mask X = 32767 /\ ds_w_mask X = 32767 /\ 0 <= ds_hash_shift X < 32
  /\ (forall j, 0 <= j < 65536 -> 0 <= arr_get (ds_window X) j < 256)
  /\ (forall j, 0 <= j < 32768 -> 0 <= arr_get (ds_head X) j < 65536).

Lemma ILI_step : forall X mi, ILI X ->
  ILI (insl_st X mi) /\ ds_strstart (insl_st X mi) = ds_strstart X + 1 /\ ds_prev_length (insl_st X mi) = ds_prev_length X - 1.
Proof.
  intros X mi (Hs & Hih & Hhm & Hwm & Hsh & Hwb & Hhb).
  unfold ILI, insl_st, RefDeflSlow2.ins_str. destruct (ds_strstart X + 1 <=? mi); dsred.
  - pose proof (update_hash_range (set_strstart X (ds_strstart X + 1)) (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 1 + 2)) ltac:(dsred; lia)) as Hh.
    dsred in Hh. rewrite Hhm in Hh.
    set (h := update_hash _ _ _) in *.
    repeat match goal with |- _ /\ _ => split end; try assumption; try lia; try reflexivity.
    intros j Hj; rewrite arr_get_set; destruct (_ && _); [pose proof (wrap16_range (ds_strstart X + 1)); lia | apply Hhb; exact Hj].
  - repeat match goal with |- _ /\ _ => split end; try assumption; try lia; try reflexivity.
Qed.

Lemma slow_insert_last : forall X mi, ds_prev_length X = 1 -> deflate_slow_insert 1 X mi = insl_st X mi.
Proof.
  intros X mi H. rewrite deflate_slow_insert_step. cbv zeta.
  replace (ds_prev_length (insl_st X mi)) with 0 by (unfold insl_st; dsred; lia). reflexivity.
Qed.

Lemma slow_insert_more : forall n X mi, ds_prev_length X = Z.of_nat (S (S n)) ->
  deflate_slow_insert (S (S n)) X mi = deflate_slow_insert (S n) (insl_st X mi) mi.
Proof.
  intros n X mi H. rewrite deflate_slow_insert_step. cbv zeta.
  replace (ds_prev_length (insl_st X mi) =? 0) with false; [reflexivity|].
  symmetry. apply Z.eqb_neq. unfold insl_st. dsred. lia.
Qed.
