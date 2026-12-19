(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_sto_ole.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_dkit Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
     RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_sto_ole () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3eqbI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_avail_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Peano2le00C47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cs_out_revC47Corelib4Init9Datatypes3fstI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=cset_total_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<cset_next_inI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState5cstrm00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_wrapK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cset_adlerC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7cs_emitC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=cset_avail_inC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface9arr_sliceC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8cs_inputC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz;adler32_updC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8cs_adlerK47Corelib7Numbers7BinNums8positive02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz9crc32_updC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap64C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_total_inC47Corelib4Init5Logic8eq_ind_rC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith4Znat5Nat2Z6inj_leK47Corelib4Init5Logic2eq01C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P:Zg_sto_ole6fst_prC47Corelib4Init3Nat3addC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P<Zg_sto_model<olen_cs_emitC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz8read_bufK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz6rb_dst02C47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_block_startC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;set_matchesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_updC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk3MINC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>RefDeflStored67st_wupd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation OL s := (length (cs_out_rev (ds_strm s))).

Lemma fst_pr : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma snd_pr : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma ole_fp_tail : forall s len, (OL s <= OL (fp_tail s len))%nat.
Proof.
  intros s len. unfold fp_tail. cbv zeta.
  destruct (ds_pending s - len =? 0); dsred; rewrite olen_cs_emit; dsred; lia.
Qed.

Lemma ole_fp : forall s, (OL s <= OL (flush_pending s))%nat.
Proof.
  intros s. rewrite flush_pending_eq. cbv zeta. destruct (bits_keep s) as (E & _).
  destruct (fp_len (tr_flush_bits s) =? 0).
  - rewrite E. lia.
  - eapply Nat.le_trans; [| apply ole_fp_tail]. rewrite E. lia.
Qed.

Lemma ole_emit1 : forall s flush, (OL s <= OL (st_emit1 s flush))%nat.
Proof.
  intros s flush. unfold st_emit1.
  eapply Nat.le_trans; [| apply ole_fp].
  destruct (sb_patch_keep (tr_stored_block s None 0 (sb_lastv s flush)) (sb_len s)) as (E2 & _). rewrite E2.
  destruct (sb_keep s None 0 (sb_lastv s flush)) as (E1 & _). rewrite E1. lia.
Qed.

Lemma ole_lcopy : forall s len, (OL s <= OL (st_lcopy s len))%nat.
Proof. intros s len. unfold st_lcopy. dsred. rewrite olen_cs_emit. dsred. lia. Qed.

Lemma ole_copy : forall s left len, (OL s <= OL (fst (st_copy s left len)))%nat.
Proof. intros s left len. unfold st_copy. destruct (negb (left =? 0)); [rewrite ?fst_pr; apply ole_lcopy| rewrite ?fst_pr; lia]. Qed.

Lemma ole_read_buf_out : forall s n, (OL s <= OL (fst (read_buf s RB_next_out n)))%nat.
Proof.
  ltac2:(KReplay.run1 (kr_t_Zg_sto_ole ()) [] "p%1p%2p'2g0000S10g001US11g0023S12g002PS13Q11g0030S14f0g003MS15g004nS16f1O1O1S17O2f0Q17n0100000020000S18g006KS19O2S1:Q13Q13g006iS1;g007CS1<Q11g007cS1=Q16f3O1O1O2S1>Q1<Q11Q1=Q16g009CS1?Q10Q11Q13g009`Q10Q11O2S1@f0g00:@S1AQ10Q11f3Q19O4Q1AQ10Q11g00:`S1Bf3g00<>S1Cg00=aS1DQ13g00?CS1EQ12g00@`S1Ff3O1g00B=S1Gg00B[S1HO1O2g00C@S1Ig00D`S1Jg00F=S1KQ16f3O1g00G`S1LQ15Q16f3O1O1S1MQ13Q11Q14f2Q1MO2f2Q1Mn0100000020000S1NO2O2S1Og00H=S1PQ11g00IVS1QQ1OO1g00K4S1RQ1OO1Q1NO4S1SO2S1Tg00LTS1Ug00N2S1VQ1TO1S1WQ1SO2O2S1XQ13Q1EQ12Q1Ff3O1Q1Gg00OPS1YQ1HO1O1S1ZO2S1[Q1IQ1Tg00P5S1\Q1WQ1SO2O2Q1Tn0100000020101n0100000020101S1]g00QQS1^Q1RQ1]O1Q1NO2O2S1_g00QnS1`Q1^g00SDS1aQ1_O1Q1NO2O1O2O2Q1NO4n0100000020001O3O1O1O2O2f0g00TeS1bQ10f2Q10Q1;Q1>Q1<Q11Q1=Q16f0O1O1O2S1cO2i201dpB0120g00UCS1dQ1;Q1<Q11Q1=Q16f2O1O1O2S1eQ1eO2g00UnS1fg00VJS1gQ1eO1S1hQ1hO2g00VjS1ig00WOS1jQ11Q1;Q1gQ1fg00WnS1kQ1eQ1hg00XPS1lQ11Q1hO2S1mQ1eQ1hQ1mO<g00XjS1nQ1eO1Q1fQ19Q1hO2Q11g00YOS1og00YoS1pO1g00Z[S1qQ1pO1g00[;S1rQ11f1O2g00[YS1sQ11O1g00\7S1tg00\[S1uQ11O1g00]FS1vg00]eS1wQ1wg00^ES1xg00^eS1yQ11g00_PS1zQ11Q1HO2S1{g00`3S1|Q1{O4g00`ZS1}O7g00a:Q1uQ11O1Q1xO2S1~g00a\f0f2Q1lQ13g00bNS20O2g00bnQ13g00cHf0f2O2Q20O3dg00d4Q11Q19f1O3O4S21i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124Q11Q1ff0f0O2pB1124f0Q1gQ1<Q11Q1=Q16f4O1O1O2S22O1S23O1i257__arithpB2125i264cstrpB2126O4Q1?Q10Q11Q1AQ10Q11f2Q19O4O3g00dSS24Q10Q11f2Q19O4O6Q12Q1Ff2O1Q1GQ1HO1O2Q13Q13Q1;Q22Q1<Q11Q1=Q16Q1?Q10Q11Q1AQ10Q11Q1Bf4Q1CQ1DQ13Q1Ef0Q1IQ1JQ1KQ16f4O1Q1LQ15Q16f4O1O1S25Q13Q11Q14f3Q25O2f3Q25n0100000020000S26O2O2S27Q1PQ11Q1QQ27O1Q1RQ27O1Q26O4S28O2S29Q1UQ1VQ29O1S2:Q28O2O2Q13Q1EQ12Q1Ff4O1Q1ZO2Q1IQ29Q1\Q2:Q28O2O2S2;Q29n0100000020101n0100000020101S2<Q1^Q1RQ2<O1Q26O2O2S2=Q1`Q1^Q1aQ2=O1Q26O2O1O2O2Q26O4O3O1O1O2O2f0Q1bQ10Q1Bf3Q1CQ1DQ1XQ1^Q1RQ1XO1Q1NO2O2S2>Q1`Q1^Q1aQ2>O1Q1NO2O1O2O2S2?Q10Q1;Q22Q1cO2pB0120Q1bQ1jg00emS2@Q1<Q11Q1=Q1OO1O2Q1<Q11Q1PQ11Q1QQ16f3O1O1Q1RQ16f3O1O1Q1NO4S2AO2S2BO2S2CQ1jQ1;Q22f0O2i271npB0127Q1dQ1;Q1>Q2@Q1>Q2BO2S2DO2Q1fQ1gQ1>O1S2EQ1^Q2EQ1gQ2BO1S2FO2S2GO2Q1iQ1jQ11Q1;Q1gQ1fQ1kQ1>Q2EQ1lQ11Q2EO2S2HQ2DQ2Gg00fDS2IQ1jQ1jQ1jQ11Q11Q11g00fjS2JQ1gQ1gQ1gQ1^g00gJS2KQ1>Q2EQ2HQ2BQ2FQ1lQ11Q2FO2OBO<Q1nQ1>O1Q1fQ19Q2EO2Q1nQ1<Q11Q1PQ11Q1QQ16f4O1O1Q1RQ16f4O1O1Q26O4S2LO2S2MO1Q1fQ19Q1gQ2MO1S2NO2Q11Q11Q1oQ1pO1Q1qQ1pO1g00gmQ11Q1rQ11f2O2f1g00hKQ11O1O4Q1sQ11O1g00hiQ1uQ11O1Q1vQ1wQ1wQ1xQ1tQ1uQ11O1Q1vQ1wQ1wQ1xQ1yQ11g00iMQ11Q19O2Q1|Q1zQ11Q1YQ1HO1O2S2OO4Q1}O7g00j0Q1wO1Q1tQ1uQ11O1Q1vQ1wQ1wQ1xQ1yQ11Q1{Q1|g00jRQ11Q1{Q2OO3O4Q1}O7O8Q1~Q21pB2121pB2122pB2123pB0124i284__x2pB0128S2PQ11Q11Q1fQ19f1O2Q1ff1Q1^f1f2O2O2pB1000pB1124pB1128S2Qf0Q1gQ1<Q11Q1PQ11Q1QQ16f6O1O1Q1RQ16f6O1O1Q13Q11Q14f5Q15Q16f6O1O1S2RO2f5Q2Rn0100000020000O4O2O1Q1gQ1<Q11Q1=Q16f6O1O1O2O1f1O3pB2125i295cstr0pB2129pB2126O4Q1;Q1>Q2CO2eQ1<Q11Q1=Q1JQ1OQ2AO2O1O2g00k5S2SQ1OQ2AO2O6Q1;Q1>Q1<Q11Q1=Q16Q2?O1O1O2O2eQ1?Q10Q11Q1AQ10Q11Q2?Q1NO4O3Q24Q10Q11Q2?Q1NO4O6Q1[Q13Q13Q1;Q1<Q11Q1=Q16f5O1O1O2S2TQ1<Q11Q1=Q16Q1?Q10Q11Q1AQ10Q11Q1Bf5Q1CQ1DQ13Q1Ef0Q1IQ1JQ1KQ16f5O1Q1LQ15Q16f5O1O1S2UQ13Q11Q14f4Q2UO2f4Q2Un0100000020000S2VO2O2S2WQ1PQ11Q1QQ2WO1Q1RQ2WO1Q2VO4S2XO2S2YQ1\Q1VQ2YO1Q2XO2O2Q2Yn0100000020101S2ZQ1^Q1RQ2ZO1Q2VO2O2S2[Q1`Q1^Q1aQ2[O1Q2VO2O1O2O2Q2VO4O3O1O1O2O2f0Q1bQ10Q1Bf4Q1CQ1DQ2;Q1^Q1RQ2;O1Q26O2O2S2\Q1`Q1^Q1aQ2\O1Q26O2O1O2O2S2]Q10Q1;Q2TQ1cO2pB0120S2^Q1bQ1jQ2@Q1<Q11Q1=Q27O1O2Q2MO2S2_Q1jQ1;Q2Tf0O2pB0127Q1dQ1;Q22Q2@Q22Q2MO2S2`O2Q1fQ23Q1^Q23Q2NO2S2aO2Q1iQ1jQ11Q1;Q1gQ1fQ1kQ22Q23Q1lQ11Q23O2S2bQ2`Q2aQ2IQ1jQ1jQ1jQ11Q11Q11Q2JQ1gQ1gQ1gQ1^Q2KQ22Q23Q2bQ2MQ2NQ1lQ11Q2NO2OBO<Q1nQ22O1Q1fQ19Q23O2Q1nQ1<Q11Q1PQ11Q1QQ16f5O1O1Q1RQ16f5O1O1Q2VO4O2S2cO1Q1fQ19Q1gQ2cO1O2Q2PQ2Qf0Q1gQ1<Q11Q1PQ11Q1QQ16f7O1O1Q1RQ16f7O1O1Q13Q11Q14f6Q15Q16f7O1O1S2dO2f6Q2dn0100000020000O4O2O1Q1gQ1<Q11Q1=Q16f7O1O1O2O1f1O3pB2125pB2129pB2126O4Q1;Q22Q2_O2eQ1<Q11Q1=Q1JQ27Q2LO2O1O2Q2SQ27Q2LO2O6S2eQ1;Q22Q1<Q11Q1=Q16Q2]O1O1O2O2eQ1?Q10Q11Q1AQ10Q11Q2]Q26O4O3Q24Q10Q11Q2]Q26O4O6Q1bQ10Q1Bf4Q1CQ1DQ29Q1^Q1RQ29O1Q26O2O2S2fQ1`Q1^Q1aQ2fO1Q26O2O1O2O2S2gQ2^Q2eQ1;Q22Q1<Q11Q1=Q16Q2gO1O1O2O2eQ1?Q10Q11Q1AQ10Q11Q2gQ26O4O3Q24Q10Q11Q2gQ26O4O6i2:1bn0112:01020101pB212:n0112:01020101pB212:n0112:01020101pB212:Q1;Q1<Q11Q1=Q16f1O1O1O2S2hQ1<Q11Q1=Q16Q1?Q10Q11Q13Q1@Q1:Q1AQ10Q11f1Q19O4Q1AQ10Q11Q1Bf1Q1CQ1DQ13Q1EQ12Q1Ff1O1Q1GQ1HO1O2Q1IQ1JQ1KQ16f1O1Q1LQ17Q18O2O2S2iQ1PQ11Q1QQ2iO1Q1RQ2iO1Q18O4S2jO2S2kQ1UQ1VQ2kO1S2lQ2jO2O2Q13Q1EQ12Q1Ff1O1Q1ZO2Q1IQ2kQ1\Q2lQ2jO2O2Q2kn0100000020101n0100000020101S2mQ1^Q1RQ2mO1Q18O2O2S2nQ1`Q1^Q1aQ2nO1Q18O2O1O2O2Q18O4n0100000020001O3O1O1O2O2eQ1;Q2hQ1<Q11Q1=Q16Q1?Q10Q11g00lWf1g00n2f0O3O3O1O1O2O2epB0127i2;1spB012;o").
Qed.

Lemma ole_read_buf_win : forall s off n, OL (fst (read_buf s (RB_window off) n)) = OL s.
Proof.
  intros s off n. unfold read_buf. cbv beta iota zeta.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [rewrite ?fst_pr; reflexivity|].
  dsred. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; rewrite ?fst_pr; dsred; reflexivity.
Qed.

Lemma ole_rdo : forall s n, (OL s <= OL (st_rdo s n))%nat.
Proof.
  intros s n. unfold st_rdo. destruct (negb (n =? 0)); [| lia].
  destruct (read_buf s RB_next_out n) as [s1 k] eqn:E.
  pose proof (ole_read_buf_out s n) as H. rewrite E, ?fst_pr in H. dsred. exact H.
Qed.

Lemma ole_trip : forall s flush, (OL s <= OL (st_trip s flush))%nat.
Proof.
  intros s flush. unfold st_trip. cbv zeta.
  eapply Nat.le_trans; [apply (ole_emit1 s flush)|].
  eapply Nat.le_trans; [apply (ole_copy _ (sb_left s) (sb_len s))|]. apply ole_rdo.
Qed.

Lemma ole_loop : forall f s flush mb, (OL s <= OL (fst (deflate_stored_loop f s flush mb)))%nat.
Proof.
  induction f as [|f IH]; intros s flush mb; [cbn [deflate_stored_loop]; rewrite ?fst_pr; lia|].
  rewrite sloop_S'. destruct (sb_broke s flush mb); [rewrite ?fst_pr; lia|].
  destruct (sb_lastv s flush =? 0); [| rewrite ?fst_pr; apply ole_trip].
  eapply Nat.le_trans; [apply (ole_trip s flush)| apply IH].
Qed.

Lemma ole_wupd : forall s used, OL (st_wupd s used) = OL s.
Proof.
  ltac2:(KReplay.run1 (kr_t_Zg_sto_ole ()) [] "p%1p%2p'2g0000S10g001US11g00oMg0023f0g006KS12O2O1g002PS13Q13g00bnS14g00WOS15g007CS16Q11g007cS17g004nS18Q13Q10f0g00okS19Q13Q10g011PS1:g011mS1;f3O1f2O2g013LS1<g014lS1=g016NS1>g017nS1?f3g00B=S1@g00OPg00B[S1AO1O1S1BO2S1Cg019OS1DQ11g01:fS1EQ1CO1Q12g00H=S1FQ11g00IVS1GQ18Q1CO1S1HO1g00G`S1Ig00K4S1JQ1HO1Q1;Q1CO1S1KO2Q1KO4O4O2S1LQ1;Q1LO1O2S1Mg01<ES1NQ1MO1O2S1OQ1<Q1=Q1>Q13Q10Q1:Q1Ig01=fS1Pf3O1Q1Nf3O1O2f2O2S1QQ13Q10g0030S1RQ1NQ13Q10Q1Rg01?JS1SQ1>Q1=f3Q1IQ1Nf3O1Q1;f3O1O2O2S1Tg01@jS1UQ11Q1EQ1TO1S1VQ12Q1VQ1;Q1TO1Q1NQ1TO1O6O2S1WO1S1XQ1BO2Q1?Q1Wg00QQS1YQ1XQ1@Q1AO1O2O2Q1Wn0100000020101S1ZO1S1[g01BBS1\Q1ZO1O2Q1<Q1ZQ1[O2Q1Zn0100000020101f3n0100000020100S1]Q1DQ11Q1EQ1]O1Q1NQ1]O1Q1FQ11Q1GQ18Q1]O1S1^O1Q1IQ1JQ1^O1f2O2f2O4O4O2S1_Q1YQ1NQ1_O1f2O2O2S1`Q1YQ1\Q1`O1S1ag01CaS1bf2g01E8S1cQ1IQ1;Q1`O1Q1aO2O1O2O2O2S1dn0100000020101S1eQ1NQ1eO1O2f3n0100000020100O1O1O2Q16Q11Q17Q18f3O1O1O2S1fO3f0Q1:Q1;f2O1f1O2Q13Q13Q14Q15Q16Q11Q17Q18Q19Q13Q10f0Q1<Q1=Q1>Q1?f4Q1BO2S1gQ1DQ11Q1EQ1gO1Q12Q1FQ11Q1GQ18Q1gO1S1hO1Q1IQ1JQ1hO1Q1;Q1gO1S1iO2Q1iO4O4O2S1jQ1;Q1jO1O2S1kQ1NQ1kO1O2Q1<Q1=Q1>Q13Q10Q1:Q1IQ1Pf4O1Q1Nf4O1O2f3O2Q13Q10Q1RQ1NQ13Q10Q1RQ1SQ1>Q1=f4Q1IQ1Nf4O1Q1;f4O1O2O2S1lQ1UQ11Q1EQ1lO1S1mQ12Q1mQ1;Q1lO1Q1NQ1lO1O6O2S1nO1S1oQ1BO2Q1?Q1nQ1YQ1oQ1@Q1AO1O2O2Q1nn0100000020101S1pO1S1qQ1\Q1pO1O2Q1<Q1pQ1qO2Q1pn0100000020101S1rf4n0100000020100S1sQ1DQ11Q1EQ1sO1Q1NQ1sO1Q1FQ11Q1GQ18Q1sO1S1tO1Q1IQ1JQ1tO1f3O2f3O4O4O2S1uQ1YQ1NQ1uO1f3O2O2S1vQ1YQ1\Q1vO1S1wQ1bf3Q1cQ1IQ1;Q1vO1Q1wO2O1O2O2O2n0100000020101S1xQ1NQ1xO1O2O1O1O2Q16Q11Q17Q18f4O1O1O2S1yO3f0g00XPS1zQ15Q1fO2Q14Q15Q16Q11Q17Q18Q19Q1OQ1NQ1OO1O2O1O1O2Q1fO3eQ1QQ13Q13Q14Q15Q16Q11Q17Q18Q19Q1<Q1=Q1>Q13Q10f0Q13Q10Q1RQ1NQ13Q10Q1RQ1SQ1>Q1=f5Q1IQ1Nf5O1Q1;f5O1O2S1{O2S1|Q1UQ11Q1EQ1|O1S1}Q12Q1}Q1;Q1|O1Q1NQ1|O1O6O2S1~O1S20Q1BO2Q1?Q1~Q1YQ20Q1@Q1AO1O2O2Q1~n0100000020101S21O1S22Q1\Q21O1O2Q1<Q21Q22O2Q21n0100000020101f5n0100000020100S23Q1DQ11Q1EQ23O1Q1NQ23O1Q1FQ11Q1GQ18Q23O1S24O1Q1IQ1JQ24O1f4O2f4O4O4O2S25Q1YQ1NQ25O1f4O2O2S26Q1YQ1\Q26O1S27Q1bf4Q1cQ1IQ1;Q26O1Q27O2O1O2O2O2S28Q1NQ28O1O2O1O1O2Q16Q11Q17Q18f5O1O1O2S29O3f0Q1RQ1Sf4O1Q1BO2Q13Q13Q14Q15Q16Q11Q17Q18Q13Q10Q1RQ1NQ13Q10f0Q1?Q1>Q1=f6Q1IQ1Nf6O1Q1;f6O1O2S2:O2Q1UQ11Q1Ef6O1Q12Q1Ef6O1Q1;f6O1Q2:O6O2S2;Q1YQ1Sf6O1Q1@Q1AO1O2O2S2<Q2;n0100000020000S2=O1S2>Q1\Q2=O1O2Q1<Q2=Q2>O2Q2=n0100000020101O1O1O2Q16Q11Q17Q18f6O1O1O2S2?O3f0Q1RQ1{Q1\f5O1O2S2@Q13Q13Q14Q15Q16Q11Q17Q18Q13Q10f0Q1<Q1?Q1>Q1=f7Q1IQ1Nf7O1Q1;f7O1O2S2AO2Q1UQ11Q1Ef7O1Q12Q1Ef7O1Q1;f7O1Q2AO6O2S2BQ1YQ1Sf7O1Q1@Q1AO1O2O2S2CQ2AO2Q2Cn0100000020000O1O1O2Q16Q11Q17Q18f7O1O1O2S2DO3f0Q1zQ15Q2?O2S2EQ14Q15Q16Q11Q17Q18Q1<Q2<Q2:O2O1O1O2Q2?O3eQ2EQ14Q15Q16Q11Q17Q18Q2<O1O1O2Q2?O3ei201bn0112001020101pB2120Q14Q15Q16Q11Q17Q18Q13Q10Q1RQ1NQ1?Q1>Q1|Q1UQ11Q1Ef5O1Q12Q1Ef5O1Q1;f5O1Q1{O6O2S2FQ1YQ1Sf5O1Q1@Q1AO1O2O2S2GO1S2HQ1\Q2GO1O2Q1<Q2GQ2HO2Q2Gn0100000020100O1O1O2Q29O3eQ2@Q13Q13Q14Q15Q16Q11Q17Q18Q13Q10f0Q1<Q2BQ2AO2Q2Bn0100000020000O1O1O2Q2DO3f0Q2EQ14Q15Q16Q11Q17Q18Q1<Q2;Q2:O2O1O1O2Q2?O3eQ2EQ14Q15Q16Q11Q17Q18Q2;O1O1O2Q2?O3en0112001020101pB2120Q14Q15Q16Q11Q17Q18Q13Q10Q1RQ1NQ2FO1S2IQ1\Q2FO1O2Q1<Q2FQ2IO2Q2Fn0100000020100O1O1O2Q29O3en0112001020101pB2120Q14Q15Q16Q11Q17Q18Q19Q1<Q1=Q1>Q1rQ1DQ11Q1EQ1rO1Q1NQ1rO1Q1FQ11Q1GQ18Q1rO1S2JO1Q1IQ1JQ2JO1f3O2f3O4O4O2S2KQ1YQ1NQ2KO1f3O2O2S2LQ1YQ1\Q2LO1S2MQ1bf3Q1cQ1IQ1;Q2LO1Q2MO2O1O2O2O2S2NQ1NQ2NO1O2O1O1O2Q1yO3eQ1zQ15Q1yO2Q14Q15Q16Q11Q17Q18Q19Q1<Q1=Q1>f4Q1DQ11Q1Ef4O1Q1Nf4O1Q1FQ11Q1GQ18f4O1O1Q1IQ1JQ18f4O1O1f3O2f3O4O4O2S2OQ1YQ1NQ2OO1f3O2O2S2PQ1YQ1\Q2PO1S2QQ1bf3Q1cQ1IQ1;Q2PO1Q2QO2O1O2O2O2S2RQ1NQ2RO1O2O1O1O2Q1yO3en0112001020101pB2120Q14Q15Q16Q11Q17Q18Q19Q1dQ1NQ1dO1O2O1O1O2Q1fO3en0112001020101pB2120Q1zQ15Q16Q11Q17Q18f2O1O1O2O2n0112001020100pB2120Q14Q15Q16Q11Q17Q18g01FNf1f0O2O1O1O2Q16Q11Q17Q18f1O1O1O2O3ei214usedpB0121i221spB0122o").
Qed.

Lemma ole_hw : forall s, OL (hw_st s) = OL s.
Proof. intros s. unfold hw_st. destruct (_ <? _); dsred; reflexivity. Qed.

Lemma ole_slide3 : forall s have, OL (fst (st_slide3 s have)) = OL s.
Proof.
  intros s have. unfold st_slide3. destruct (_ && _); [|rewrite ?fst_pr; reflexivity]. cbv zeta.
  destruct (ds_matches _ <? 2); dsred; destruct (_ <? ds_insert _); rewrite ?fst_pr; dsred; reflexivity.
Qed.

Lemma ole_fillw : forall s have, OL (st_fillw s have) = OL s.
Proof.
  intros s have. unfold st_fillw. destruct (negb (have =? 0)); [|reflexivity].
  destruct (read_buf s (RB_window (ds_strstart s)) have) as [s1 k] eqn:E.
  pose proof (ole_read_buf_win s (ds_strstart s) have) as H. rewrite E, ?fst_pr in H. dsred. exact H.
Qed.

Lemma ole_final : forall s flush, (OL s <= OL (fst (st_final s flush)))%nat.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); rewrite ?fst_pr; [|lia].
  eapply Nat.le_trans; [| apply ole_fp]. dsred.
  match goal with |- (_ <= length (cs_out_rev (ds_strm (tr_stored_block ?a ?b ?c ?d))))%nat => destruct (sb_keep a b c d) as (E & _); rewrite E end.
  lia.
Qed.
