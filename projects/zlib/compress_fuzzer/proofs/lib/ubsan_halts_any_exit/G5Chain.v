(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees CresChain
  CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import
  SwWin SwFill SwTally SwChain SwLm SwInv SwEv.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_G5Chain () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate3DSt00I47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate8d_statusC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate:INIT_STATEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate6d_wrapK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4list00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees5ts_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate4d_tsK47Corelib4Init9Datatypes4list01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8ZBitsOut8bw_validK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate;ls_strstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate4d_lsC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate;zs_availoutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate6d_strmC47Corelib4Init5Logic8eq_ind_rI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate5DfOut00I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate<FINISH_STATEC47Corelib4Init9Datatypes4negbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Chunk4zlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate5zs_inK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate5DfOut01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base;Z_BUF_ERRORC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate;setD_statusC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate:BUSY_STATEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate=flush_pendingC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate;zlib_headerC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4Z_OKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate>setD_lastflushK47Corelib7Numbers7BinNums1Z03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate;deflate_runC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base8Z_FINISHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate:GZIP_STATEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate;gzip_headerK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate9setD_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate:setZ_adlerC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Checksum9adler32_zK47Corelib4Init9Datatypes4bool01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate7setD_tsI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees3TSt00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate;putShortMSBC56Stdlib6ZArith6BinInt1Z4landC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate8zs_adlerK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z6shiftlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base:Z_DEFLATEDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Chunk9dg_w_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate5d_cfgC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3lebC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate>Z_HUFFMAN_ONLYC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Chunk;dg_strategyC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Chunk8dg_levelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate;PRESET_DICTC56Stdlib6ZArith6BinInt1Z6moduloK47Corelib4Init9Datatypes4list02C47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base2u8K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2eq01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees3TSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees8ts_treesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:ts_maxcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:ts_blcountC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees7ts_heapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:ts_heaplenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:ts_heapmaxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees8ts_depthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees9ts_symbufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:ts_symnextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees9ts_optlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:ts_statlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:ts_matchesK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8ZBitsOut2BW01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees6set_bwI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8ZBitsOut<bw_put_shortC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8ZBitsOut;bw_put_byteC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees=tr_flush_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate8setZ_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate6zs_outC47Corelib5Lists7ListDef6firstnC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate=setZ_availoutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate=setZ_totaloutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate;zs_totaloutC47Corelib5Lists7ListDef5skipnC56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z2ltI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K46Stdlib9micromega=RingMicromega3Op201C47Corelib4Init5Logic3notK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C46Stdlib4Bool4Bool<andb_false_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Deflate<deflate_body".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac dsimp :=
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm
       zs_in zs_done zs_out zs_availout zs_totalin zs_totalout zs_adler
       zs_datatype
       setZ_in setZ_done setZ_out setZ_availout setZ_totalin setZ_totalout
       setZ_adler setZ_datatype
       fst snd].

(** ** A1: the entry checks pass and [deflate_body] runs *)

Lemma deflate_entry : forall s,
  d_status s <> FINISH_STATE ->
  zs_availout (d_strm s) <> 0 ->
  bw_out (ts_bw (d_ts s)) = [] ->
  deflate Z_FINISH s = deflate_body Z_FINISH (setD_lastflush Z_FINISH s).
Proof.
  intros s Hst Havo Hbw.
  unfold deflate.
  change (Z.ltb Z_BLOCK Z_FINISH) with false.
  change (Z.ltb Z_FINISH 0) with false.
  cbn [orb].
  rewrite (proj2 (Z.eqb_neq (d_status s) FINISH_STATE) Hst).
  cbn [andb].
  rewrite (proj2 (Z.eqb_neq (zs_availout (d_strm s)) 0) Havo).
  cbv iota.
  assert (Ebw : zlen (bw_out (ts_bw (d_ts (setD_lastflush Z_FINISH s)))) = 0)
    by (dsimp; rewrite Hbw; reflexivity).
  rewrite Ebw.
  change (Z.eqb 0 0) with true. cbn [negb]. cbv iota.
  change (negb (Z.eqb Z_FINISH Z_FINISH)) with false.
  rewrite !andb_false_r.
  cbv iota. reflexivity.
Qed.

(** ** A2: the zlib header (INIT state, wrap 1) is written and drained *)

Lemma deflate_body_header : forall s,
  d_status s = INIT_STATE ->
  d_wrap s = 1 ->
  bw_out (ts_bw (d_ts s)) = [] ->
  bw_valid (ts_bw (d_ts s)) = 0 ->
  ls_strstart (d_ls s) = 0 ->
  2 <= zs_availout (d_strm s) ->
  deflate_body Z_FINISH s
  = deflate_run Z_FINISH (flush_pending (zlib_header s)).
Proof.
  ltac2:(KReplay.run1 (kr_t_G5Chain ()) [] "p%1p%2p%3p%4p%5p'2g0000S10g001MS11g001gS12g002ES13f0O1g003eS14O3Q11Q12g005GS15f1O1g006eS16g007CS17O1O3Q11g007hS18Q12O1g008HS19g009gS1:g00;BS1;f2O1O1O1g00<^S1<Q12O1O3Q11Q12g00=>S1=Q1:Q1;f3O1O1O1g00>_S1>O3Q11Q12g00?=S1?g00@`S1@f4O1O1Q1>O3g00B<S1AQ16g00BXS1BQ17O1O1S1Cg00C=S1Dg00D`S1Ef5O1O1O2g00F>S1FQ12Q14Q12Q11g00F\S1Gg00H;S1HQ1Gg00H[S1Ig00I9S1Jf0g00IVS1KO2g00K:S1LQ1Jg00KXS1Mg00M2S1NQ1Ef7O1O1O1Q1>O2O1S1OO2g00NOS1Pg00OnS1Qf7O2S1RQ1HQ1GQ1JQ13Q1HQ10Q1IQ1Jf0Q14O2S1SQ1JQ15f7O1Q1>O2O2g00QNS1Tg00S1S1Uf7O2S1Vf7n0100000020000S1WO1S1XQ14O2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;g00TSS1Yg00V8S1ZQ1WO1O1S1[O1O1O1O1Q1>O2O1Q1Pg00W[S1\g00Y4S1]g00ZZS1^Q17O1Q1[O2O2g00[8S1_g00\[S1`Q1[O2n0100000020000Q1HQ1GQ1JQ1Xg00^8S1aO2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1Yg00_ZS1bQ1WO1O1S1cO1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q1cO2O2Q1_Q1`Q1cO2n0100000020000Q1_Q1`Q1WO2n0100000020100n0100000020101n0100000020001Q1_Q1`Q1YQ1Zf7O1O1S1dO2S1eO3i201zpB0120Q1FQ12Q16Q17O1Q12Q11Q1GQ1HQ1GQ1IQ1JQ14Q1KO2Q1OO2Q1RQ1HQ1GQ1JQ13Q1HQ10Q1IQ1JQ14Q14O2S1fQ1Jf0Q1>O2S1gO2Q1Vf7n0100000020000S1hO1S1iQ14O2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1ZQ1hO1O1S1jO1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q1jO2O2Q1_Q1`Q1jO2n0100000020000Q1HQ1GQ1JQ1iQ1aO2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1bQ1hO1O1S1kO1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q1kO2O2Q1_Q1`Q1kO2n0100000020000Q1_Q1`Q1hO2n0100000020100n0100000020101n0100000020001Q1eO3pB0120Q1FQ1Hg00a=S1lQ1HQ11Q1GQ1HQ1GQ1JQ13Q1HQ10f0Q1Vf7n0100000020000S1mO1S1nQ14O2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1ZQ1mO1O1S1oO1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q1oO2O2Q1_Q1`Q1oO2n0100000020000Q1HQ1GQ1JQ1nQ1aO2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1bQ1mO1O1S1pO1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q1pO2O2Q1_Q1`Q1pO2n0100000020000Q1_Q1`Q1mO2n0100000020100n0100000020101Q1eO3i211bpB0121Q1FQ12Q14Q12Q11Q1GQ1HQ1GQ1SQ1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1dO1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q1dO2O2Q1en0100000020000Q1HQ1GQ1Jf0Q1aO2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1bf7O1O1S1qO1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q1qO2O2Q1_Q1`Q1qO2n0100000020000Q1_Q1`f7O2n0100000020000n0100000020000Q1eO3pB0120Q1FQ12Q1>Q12g00a]S1rQ12Q12Q1rQ12Q12Q11Q18Q12O1Q19Q1:Q1;Q1TQ1Ug00b7S1sg00cXS1tg00e:Q1>g00f\S1uQ1<Q12O1O3S1vQ1Ef9O1O2g00g<S1wQ1Hg00h[S1xQ1LQ1Jf2Q1>O2O1S1yg00j6S1zg00kYS1{g00l7S1|Q1Ef9O1O1S1}Q16g00mWS1~Q1~Q1~Q1~Q1~Q1~Q1~Q1~Q1~Q1~Q1~Q1~Q1~Q1~Q1~Q17O1O1S20O1O1S21O1O1O1S22O1O1O1O1O1O1O1O1O1S23O2Q1zg00n<S24Q1}Q16Q1BQ1BQ1BQ1BQ17O1O1S25O1S26O1O1S27O2Q1zg00n\S28g00o9S29Q1HQ12Q1yg00oVS2:Q2:g0103S2;Q29g010SS2<Q2;Q28g0122S2=g013QS2>f9O1O1Q16Q26O1S2?O2Q16Q25O1S2@O2O2Q2?O2Q2;Q1HQ12g014nS2Ag015KS2Bg015hS2Cg017NS2DQ2>f9O1O1O2g018oS2Eg019LS2FQ2>f9O1O1S2GQ1CO2O2Q1>Q1HQ12Q2EQ2GQ16Q1BQ1~Q17O1O1O1S2HO2Q16Q17O1Q1HQ12Q1JQ2GQ2HO2Q1CQ16Q1~Q17O1O1S2In0100000020000n0100000020000n0100000020000Q2HO2O2S2Jg01:jS2KO2Q2Jn0100000020101S2LQ16Q21O1S2MO2g01<MS2NQ2LQ2MO2O2Q1;f9O1O2S2OO2O2Q2On0100000020101f9O2O2O2O1O1O1g01<mS2PQ12f1Q2PQ12f0Q1<Q12O1O3S2QO3S2RO3i222b1pB0122O2i232b0pB0123O2pB0120Q1FQ18Q12O1Q1<Q12O1Q18Q12O1Q1rQ12Q12Q1rQ12Q12Q11Q18Q12O1g01=MS2SQ12Q2SQ12f2Q2PQ12g01=jS2TQ24Q28Q29Q2JQ2MO2Q2NQ2JQ2MO2O2S2UQ2?O2O1Q1<Q12O1O3O3Q2PQ12Q2TQ1{Q2UQ16Q22O1S2VO2O1Q1<Q12O1O3O3Q2RO3pB0122O2pB0123O2i241lpB0124g01?AS2WQ12Q12Q1rQ12Q12Q11Q18Q12O1Q2PQ12Q2TQ24Q28Q29Q2:Q2;Q29Q2<Q2;Q28Q2=Q2>f8O1O1Q2?O2Q2@O2O2Q2?O2Q2;Q1HQ12Q2AQ2BQ2CQ2DQ2>f8O1O1O2Q2EQ2FQ2>f8O1O1S2XQ1CO2O2Q1>Q1HQ12Q2EQ2XQ2HO2Q16Q17O1Q1HQ12Q1JQ2XQ2HO2Q1CQ2In0100000020000n0100000020000n0100000020000Q2HO2O2S2YQ2MO2Q2NQ2YQ2MO2O2S2ZQ2?O2O1S2[Q2PQ12Q2TQ1{Q2ZQ2VO2O1Q1<Q12O1O3S2\O3Q2RO3pB0122O2pB0123Q2TQ24Q28Q29Q2:Q2;Q29Q2<Q2;Q28Q2=Q2>f6O1O1Q2?O2Q2@O2O2Q2?O2Q2;Q1HQ12Q2AQ2BQ2CQ2DQ2>f6O1O1O2Q2EQ2FQ2>f6O1O1S2]Q1CO2O2Q1>Q1HQ12Q2EQ2]Q2HO2Q16Q17O1Q1HQ12Q1JQ2]Q2HO2Q1CQ2In0100000020000n0100000020000n0100000020000Q2HO2O2S2^Q2MO2Q2NQ2^Q2MO2O2S2_Q2?O2O1S2`Q2WQ12Q12Q11Q18Q12O1Q2PQ12Q2TQ24Q28Q29Q2:Q2;Q29Q2<Q2;Q28Q2=Q2>f7O1O1Q2?O2Q2@O2O2Q2?O2Q2;Q1HQ12Q2AQ2BQ2CQ2DQ2>f7O1O1O2Q2EQ2FQ2>f7O1O1S2aQ1CO2O2Q1>Q1HQ12Q2EQ2aQ2HO2Q16Q17O1Q1HQ12Q1JQ2aQ2HO2Q1CQ2In0100000020000n0100000020000n0100000020000Q2HO2O2S2bQ2MO2Q2NQ2bQ2MO2O2S2cQ2?O2O1S2dQ2PQ12Q2TQ1{Q2cQ2VO2O1Q1<Q12O1O3O3Q2PQ12Q2dQ2QO3O3pB0122Q2TQ1{Q2_Q2VO2O1S2eg01?[S2fQ18Q12O1Q2PQ12Q2`Q2PQ12Q2eQ1<Q12O1O3O3O2O4O4Q1rQ12Q12Q1rQ12Q12Q11Q18Q12O1Q2SQ12Q2SQ12Q1<Q12O1Q2PQ12Q2[Q1<Q12O1O3S2gO3Q2\O3Q2RO3pB0122O2pB0123O2eQ19Q1:Q1;f6O1O1O1f3O6Q1rQ12Q12Q1rQ12Q12Q11Q18Q12O1Q19Q1:g01@5S2hg01APS2iQ1;f8O1O1g01BnS2jQ1;f8O1O1g01DNS2kQ1;f8O1O1g01EnS2lQ1;f8O1O1g01GKS2mQ1;f8O1O1g01HkS2nQ1;f8O1O1g01JKS2oQ1;f8O1O1g01KiS2pQ1;f8O1O1g01MHS2qQ1;f8O1O1g01NhS2rQ1;f8O1O1g01PGS2sQ1;f8O1O1g01QgS2tQ1;f8O1O1g01SGS2uQ2SQ12Q19Q2uQ2SQ12Q19Q1:Q1;f8O1O1S2vO1Q2gO3g01TdS2wQ2vO1Q1=Q2vO1O3S2xO1Q2\O3Q2wQ2xO1Q1=Q2xO1O3O=O1O1Q2RO3pB0122O2pB0123O2eQ1rQ12Q12Q1rQ12Q12Q11Q18Q12O1Q19Q1:Q1zQ2ZQ1;f8O1O2S2yO1O1Q2RO3pB0122O2pB0123O2eQ1rQ12Q12Q1rQ12Q12Q11Q18Q12O1Q19Q1:Q1;Q1TQ1UQ1sQ1tQ1vQ1Ef8O1O2S2zQ1wQ2yf8O2O2O2O1O1O1Q2RO3pB0122O2pB0123O2eQ1rQ12Q12Q1rQ12Q12Q11Q18Q12O1Q19Q1:Q1;Q1TQ1UQ1sQ2zQ1wQ1HQ1xQ1lQ1zQ1{Q1|Q1Ef8O1O1S2{Q23O2S2|Q1zQ24Q2{Q27O2S2}Q1zQ28Q29Q1HQ12Q1lQ2:Q2YQ2KO2S2~Q2Yn0100000020101S30Q2MO2Q2NQ30Q2MO2O2Q1;f8O1O2S31O2O2Q31n0100000020101f8O2O2O2O1O1O1Q2RO3pB0122O2pB0123O2eQ1?Q1@f6O1O1f1O6Q1rQ12Q12Q1rQ12Q12Q11Q18Q12O1Q19Q1:Q1;Q1TQ1UQ1sQ2zQ1wQ1HQ1xQ1LQ1JQ1?Q1@f8O1O1Q1>O2O1S32Q1zQ2|Q1zQ2}Q1zQ28Q29Q1HQ12Q32Q2~Q2Yn0100000020101S33Q2MO2Q2NQ33Q2MO2O2Q1;f8O1O2S34O2O2Q34n0100000020101f8O2O2O2O1O1O1Q2RO3pB0122O2pB0123O2eQ1rQ12Q12Q1rQ12Q12Q11Q18Q12O1Q19Q1:Q1;Q1Zf8O1O1O1O1Q2RO3pB0122O2pB0123O2S35eQ35Q1rQ12Q12Q1rQ12Q12Q11Q18Q12O1Q19Q1:Q1;Q1Zf9O1O1O1O1Q2RO3pB0122O2pB0123Q11Q1GQ1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1Zf8O1O1S36O1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q36O2O2Q1_Q1`Q36O2S37n0100000020000Q37O3f0Q12Q1rQ12Q12Q11Q18Q12O1Q19Q1:Q1;Q1Zf;O1O1O1O1Q2RO3pB0122O2Q1rQ12Q12Q11Q18Q12O1Q19Q1:Q1;Q1Zf<O1O1O1O1Q2PQ12f2Q2QO3O3pB0122Q11Q1GQ1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1Zf<O1O1S38O1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q38O2O2Q1_Q1`Q38O2S39n0100000020000Q39O3f0Q12Q11Q18Q12O1Q19Q1:Q1;Q1Zf>O1O1O1O1Q2PQ12f4Q2QO3O3Q2fQ12Q1DQ1Ef?O1O1S3:O2Q11Q12Q1DQ1EQ1TQ1UQ1sQ1tQ1vQ1Ef?O1O2Q1wQ1HQ1xQ1LQ1JQ1?Q1@f?O1O1Q1>O2O1S3;Q1zQ1{Q1|Q1Ef?O1O1S3<Q23O2Q1zQ24Q3<Q27O2Q1zQ28Q29Q1HQ12Q3;Q2:Q2:Q2;Q29Q2<Q2;Q28Q2=Q2>f?O1O1Q2?O2Q2@O2O2Q2?O2Q2;Q1HQ12Q2AQ2BQ2CQ2DQ2>f?O1O1O2Q2EQ2FQ2>f?O1O1S3=Q1CO2O2Q1>Q1HQ12Q2EQ3=Q2HO2Q16Q17O1Q1HQ12Q1JQ3=Q2HO2Q1CQ2In0100000020000n0100000020000n0100000020000Q2HO2O2S3>Q2KO2Q3>n0100000020101S3?Q2MO2Q2NQ3?Q2MO2O2Q1;f?O1O2S3@O2O2Q3@n0100000020101f?O2O2O2O1O1Q3:O3S3AeQ3AeQ11Q12Q1DQ1EQ1Zf?O1O1O1Q3:O3S3BeQ3BQ1FQ12Q1>Q12Q11Q12Q1=Q1:Q1;Q1TQ1UQ1sQ1tQ1vQ1EfAO1O2Q1wQ1HQ1xQ1LQ1gO1S3CQ1zQ1{Q1|Q1EfAO1O1S3DQ23O2Q1zQ24Q3DQ27O2Q1zQ28Q29Q1HQ12Q3CQ2:Q2:Q2;Q29Q2<Q2;Q28Q2=Q2>fAO1O1Q2?O2Q2@O2O2Q2?O2Q2;Q1HQ12Q2AQ2BQ2CQ2DQ2>fAO1O1O2Q2EQ2FQ2>fAO1O1S3EQ1CO2O2Q1>Q1HQ12Q2EQ3EQ2HO2Q16Q17O1Q1HQ12Q1JQ3EQ2HO2Q1CQ2In0100000020000n0100000020000n0100000020000Q2HO2O2S3FQ2KO2Q3Fn0100000020101S3GQ2MO2Q2NQ3GQ2MO2O2Q1;fAO1O2S3HO2O2Q3Hn0100000020101fAO2O2O2O1O1O1Q1=Q1:Q1;fAO1O1O1S3IO3pB0120Q2fQ12Q1=Q1:Q1;f@O1O1S3JO1S3KO2Q11Q12Q1=Q1:Q2hQ2iQ1;f@O1O1Q2jQ1;f@O1O1Q2kQ1;f@O1O1Q2lQ1;f@O1O1Q2mQ1;f@O1O1Q2nQ1;f@O1O1Q2oQ1;f@O1O1Q2pQ1;f@O1O1Q2qQ1;f@O1O1Q2rQ1;f@O1O1Q2sQ1;f@O1O1Q2tQ1;f@O1O1Q2uQ2SQ12Q19Q2uQ2SQ12Q19Q3JO1Q2PQ12Q2TQ24Q28Q29Q2:Q2;Q29Q2<Q2;Q28Q2=Q2>f@O1O1Q2?O2Q2@O2O2Q2?O2Q2;Q1HQ12Q2AQ2BQ2CQ2DQ2>f@O1O1O2Q2EQ2FQ2>f@O1O1S3LQ1CO2O2Q1>Q1HQ12Q2EQ3LQ2HO2Q16Q17O1Q1HQ12Q1JQ3LQ2HO2Q1CQ2In0100000020000n0100000020000n0100000020000Q2HO2O2S3MQ2MO2Q2NQ3MQ2MO2O2S3NQ2?O2O1Q1<Q12O1O3O3Q2wQ3JO1Q3KO3S3OO1Q2PQ12Q2TQ1{Q3NQ2VO2O1Q1<Q12O1O3O3Q2wQ3OO1Q1=Q3OO1O3O=O1O1Q3KO3eQ11Q12Q1=Q1:Q1zQ3NQ1;f@O1O2S3PO1O1Q3KO3eQ11Q12Q1=Q1:Q1;Q1TQ1UQ1sQ1tQ1vQ1Ef@O1O2S3QQ1wQ3Pf@O2O2O2O1O1O1Q3KO3eQ11Q12Q1=Q1:Q1;Q1TQ1UQ1sQ3QQ1wQ1HQ1xQ1lQ1zQ1{Q1|Q1Ef@O1O1S3RQ23O2S3SQ1zQ24Q3RQ27O2S3TQ1zQ28Q29Q1HQ12Q1lQ2:Q3MQ2KO2S3UQ3Mn0100000020101S3VQ2MO2Q2NQ3VQ2MO2O2Q1;f@O1O2S3WO2O2Q3Wn0100000020101f@O2O2O2O1O1O1Q3KO3eQ1?Q1@f@O1O1S3Xf;O6Q11Q12Q1=Q1:Q1;Q1TQ1UQ1sQ3QQ1wQ1HQ1xQ1LQ1JQ3XQ1>O2O1S3YQ1zQ3SQ1zQ3TQ1zQ28Q29Q1HQ12Q3YQ3UQ3Mn0100000020101S3ZQ2MO2Q2NQ3ZQ2MO2O2Q1;f@O1O2S3[O2O2Q3[n0100000020101f@O2O2O2O1O1O1Q3KO3eQ11Q12Q1=Q1:Q1;Q1Zf@O1O1S3\O1O1Q3KO3S3]eQ3]Q1FQ12Q3IQ12Q11Q18Q12O1Q19Q1:g01VCS3^Q1Hg01W_S3_Q1Jf0Q27O2Q2uQ19g01Y<S3`Q2wQ1:Q1;Q1ZfBO1O1S3aO1S3bO1S3cQ3bO2O1Q1>Q1>O3Q1HQ3_Q2BQ2?f0O2Q2uQ19g01ZaS3dQ3cQ3bO2O1Q24Q3cQ2?O2Q28f0Q2?O2O3Q3bn0100000020000n0100000020001Q3aO2O1O1Q2PQ12f8Q2PQ12f4Q1<Q12O1O3O3S3eO3pB0120S3fQ1FQ12Q1>Q3ff2Q11Q18Q12O1Q19Q1:Q3^Q1HQ3_Q1JQ1>Q27O2Q2uQ19Q3`Q2wQ1:Q1;Q1ZfAO1O1S3gO1S3hO1S3iQ3hO2O1Q1>Q1>O3Q1HQ3_Q2BQ2?Q1>O2Q2uQ19Q3dQ3iQ3hO2O1Q24Q3iQ2?O2Q28Q1>Q2?O2O3Q3hn0100000020000n0100000020001Q3gO2O1O1Q2PQ12f7Q2PQ12f3Q1<Q12O1O3O3S3jO3S3keQ3keQ3If=O6Q1=Q3hO1f0O6i254Hbv'pB2125Q11Q18Q12O1Q19Q1:g01\ES3lQ3\O1S3mO1S3nO1S3oQ2PQ12f6Q2PQ12f2Q1<Q12O1O3O3O3S3peQ3pQ1FQ18Q12O1Q3jQ18Q12O1Q11Q12Q1MQ19Q1:Q1;Q1HQ10Q1JQ1HQ12Q2EQ1DQ1EQ1ZfBO1O1S3qO1S3rQ1Mf0O1O2Q3rQ1Mf0O1n0100000020000S3sQ1>O2Q1wQ3lQ3aO1S3tQ1ZfBO1O2S3uQ1sg01]hS3vQ2SQ12g01_HS3wQ3qO1S3xg01`fS3yQ12g01aES3zQ3sO1S3{f0O3O3g01aeS3|Q28Q3rQ3sO2g01cJS3}Q29g01doS3~Q3qO1S40Q3sO2Q3qO2O2O2Q1wQ3^Q2ug01fRS41Q12Q3{f0O3Q2wQ1:Q3tO1S42O1S43Q1=Q42O1S44O3Q3tO2Q1ZfBO1O2O2n0100000020001O1O1O1O1Q1>O3pB0124Q1FQ12Q1DQ1EfAO1O1S45Q12Q11Q12Q1MQ19Q1:Q1;Q1HQ10Q1JQ1HQ12Q2Ef0Q1CO2f0Q1Cn0100000020000S46Q1>O2Q3uQ1sQ3vQ2SQ12Q3xQ3yQ12Q3zQ46O1S47Q3eO3O3Q3|Q28f0Q46O2Q3}Q29Q40Q46O2Q3qO2O2O2Q1wQ3^Q2uQ41Q12Q47Q3eO3Q43Q44O3Q3tO2Q1ZfBO1O2O2n0100000020001O1O1O1O1Q1>O3pB0120g01g0Q45Q1CO2g01gRS48g01h6S49Q45Q1CO2Q1AQ1CQ45O2Q2EQ45Q1CO2O3Q2EQ1DQ1EfBO1O1Q1CO2Q1HQ48Q49Q1DQ1EfCO1O1S4:Q1CO2Q1AQ1CQ4:O2Q11Q12Q1MQ19Q1:Q1;Q1HQ10Q1JQ1HQ12f1Q1DQ1EfEO1O1S4;Q1Cn0100000020000S4<Q1>O2Q1wQ3lQ1;Q1ZfEO1O1O1S4=Q1ZfEO1O2Q1sQ3vQ2SQ12Q3wQ1EQ1ZfEO1O1S4>O1Q3yQ12Q3zQ4<O1S4?Q2PQ12f;Q2PQ12f7Q1<Q12O1O3O3S4@O3O3Q3|Q28Q4;Q4<O2Q3}Q29Q3~Q4>O1Q4<O2Q4>O2O2O2Q1wQ3^Q2uQ41Q12Q4?Q4@O3Q2wQ1:Q4=O1S4AO1Q1=Q4AO1O3Q4=O2Q1ZfEO1O2O2n0100000020001O1O1O1O1Q1>O3f1Q49Q1DQ1EfDO1O1S4BQ1CO2p-0Q12Q1<g01hRS4CO1Q18Q4CO1g01i>S4DQ12g01i\S4EQ12O1f1Q4DQ12Q4EQ12O1f1g01j:Q12f1O2O4O4g01jXS4FQ12O1g01k6S4Gg01kZS4HQ12O1g01lES4Ig01ldS4JQ4Jg01mDS4Kg01mdS4LQ4HQ12O1Q4IQ4JQ4JQ4Kg01nHS4MQ12g01o3Q12Q20O2S4Ng01oVg020=S4OQ12Q1CO2S4PO4g020`S4QO7g021@S4RQ4JO1Q4GQ4HQ12O1Q4IQ4JQ4JQ4KQ4LQ4HQ12O1Q4IQ4JQ4JQ4KQ4MQ12Q4Pg021bQ4NO4Q4QO7Q4RQ4JO1g022IS4SQ4HQ12O1Q4IQ4JQ4JQ4Kf3O6O8O8g022mQ4HQ12O1Q4KO2S4Tg023Of0f2Q2fQ1HQ1uO2Q11Q1Hg024Af0f2O2Q1uO3dg024mQ12Q1>f1O3O4S4Ui264__ffpB2126i278__varmappB2127i285__witpB2128i294__x1pB0129i2:4__p1pB012:p-0Q12Q49f0Q1CO2Q1AQ1Cf1O2f3pB1000pB1000pB1129pB112:f0Q11Q12Q1MQ19Q1:Q1;Q1HQ10Q1JQ1DQ1EfFO1O1S4VQ1>O2Q1wQ3lQ1;Q1ZfFO1O1O1S4WQ1ZfFO1O2Q1sQ3vQ2SQ12Q3wQ1EQ1ZfFO1O1S4XO1Q3yQ12Q3zQ4VO1S4YQ2PQ12f<Q2PQ12f8Q1<Q12O1O3O3S4ZO3O3Q3|Q28Q4VQ4VO2Q3}Q29Q3~Q4XO1Q4VO2Q4XO2O2O2Q1wQ3^Q2uQ41Q12Q4YQ4ZO3Q2wQ1:Q4WO1S4[O1Q1=Q4[O1O3Q4WO2Q1ZfFO1O2O2n0100000020001O1O1O1O1Q1>O3Q4Vf1f@O4i2;7__arithpB212;i2<1HpB012<f0O1Q1AQ1CQ4BO2g025LQ1CQ1>O2g025nS4\Q11Q12Q1CQ1>O3S4]Q1JQ1CQ1>O2S4^O2Q4^Q1HQ4\Q4]Q11Q12Q1MQ19Q1:Q1;Q1HQ10f1Q1wQ3lQ1;Q1ZfIO1O1O1S4_Q1ZfIO1O2Q1sQ3vQ2SQ12Q3wQ1EQ1ZfIO1O1S4`O1Q3yQ12Q3zQ1CO1S4aQ2PQ12f?Q2PQ12f;Q1<Q12O1O3O3S4bO3O3Q3|Q28Q1DQ1EfIO1O1Q1CO2Q3}Q29Q3~Q4`O1Q1CO2Q4`O2O2O2Q1wQ3^Q2uQ41Q12Q4aQ4bO3Q2wQ1:Q4_O1S4cO1Q1=Q4cO1O3Q4_O2S4dQ1ZfIO1O2O2S4en0100000020001O1O1O1O1Q1>O3f1Q4]p-0Q1<Q4CO1Q18Q4CO1Q4EQ12O1Q4FQ12O1Q4GQ4HQ12O1Q4IQ4JQ4JQ4KQ4LQ4HQ12O1Q4IQ4JQ4JQ4KQ4MQ12Q4Pg026QQ4OQ12Q1>O2O4Q4QO7Q4RQ4JO1Q4SQ4HQ12O1Q4IQ4JQ4JQ4Kf2O6O8Q4TQ4UpB2126pB2127pB2128pB012:p-0Q4]f1pB1000pB112:f0Q11Q12Q1MQ19Q1:Q1;Q1wQ3lQ1;Q1ZfJO1O1O1Q1ZfJO1O2O1O1O1O1Q1>O3f1O2pB212;i2=1EpB012=f0O1g0278Q4]O1Q2fQ12Q1>O2Q11Q12Q1MQ41Q12g027QS4fQ4fg0280O1O1Q4bO3O1Q1>O3eQ11Q12Q1MQ19Q1:Q4dO1O1O1Q1>O3eQ11Q12Q1MQ19Q1:Q1;Q4eO1O1O1O1Q1>O3epB012=f0O1i2>1ri2?1ei2@1nn10212112>01021112?1112@pB2121pB212>pB012<f0O1n200212100001021100011000i2A2b2pB212ApB2121Q1DQ1EQ1ZfAO1O1O1f1O6Q19Q1:Q3lQ3gO1O1O1f0O6i2B3HfbpB212BQ11Q12Q1MQ19Q1:Q1;Q1HQ10Q1JQ1HQ12Q2EQ1DQ1EQ1Zf@O1O1S4gO1S4hQ1MQ3oO1S4iO2Q4hQ4in0100000020000S4jQ1>O2Q1wQ3mQ1Zf@O1O2Q1sQ3vQ2SQ12Q3wQ4gO1Q3yQ12Q3zQ4jO1S4kQ3oO3O3Q3|Q28Q4hQ4jO2Q3}Q29Q3~Q4gO1Q4jO2Q4gO2O2O2Q1wQ3^Q2uQ41Q12Q4kQ3oO3Q2wQ3nO1Q1=Q3nO1O3Q3mO2Q1Zf@O1O2O2n0100000020001O1O1O1O1Q1>O3eQ11Q12Q1MQ19Q1:Q1;Q1YQ1Zf@O1O1O1O1O1O1Q1>O3S4leQ4lQ1FQ12Q1>Q12Q11Q1GQ1HQ1GQ3CQ1PQ1\Q1]Q1^Q17O1Q1YQ1ZfBO1O1S4mO2O2Q1_Q1`Q4mO2S4nn0100000020000Q4nO3pB0120Q2fQ1GQ1_Q1`Q1YQ1ZfAO1O1S4oO2S4pO2Q11Q1GQ4pQ4pO3eQ11Q1GQ1HQ1GQ1LQ1uO1Q1PQ1\Q1]Q1^Q17O1Q4oO2O2Q4pn0100000020000Q4pO3eQ1MQ19Q1:Q1;Q4oO1O1O1O1f0O6i2C8HdrainedpB212Ci2D5Havo'pB212Di2E5HpendpB012EpB0122f1f0O2i2F1xn200100000012112F000pB012<pB0123f1f0O2n200100000012112F000pB212EQ11Q1GQ1HQ1GQ1uQ1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1Zf6O1O1S4qO1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q4qO2O2Q1_Q1`Q4qO2S4rn0100000020000S4sQ1HQ1GQ1JQ14Q1aO2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1bf6O1O1S4tO1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q4tO2O2Q1_Q1`Q4tO2n0100000020000S4uQ1_Q1`f6O2S4vn0100000020000n0100000020000Q4rO3eQ13f6O1f5O6Q11Q1GQ1HQ1GQ1JQ13f6O1Q14O2S4wQ4sQ1HQ1GQ1JQ13f6O1Q1aO2Q4uQ4vn0100000020000n0100000020000Q4rO3eQ1IQ1fQ1lO2S4xg028OQ1fO1O6Q11Q1GQ1HQ1GQ1IQ1lQ1LQ1JQ1MQ1NQ1Ef6O1O1O1Q1>O2O1S4yO2Q1PQ1Qf6O2S4zQ1HQ1GQ1JQ13Q1HQ10Q4xQ1TQ1Uf6O2S4{f6n0100000020000S4|O1S4}Q14O2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1ZQ4|O1O1S4~O1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q4~O2O2Q1_Q1`Q4~O2n0100000020000Q1HQ1GQ1JQ4}Q1aO2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1bQ4|O1O1S50O1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q50O2O2Q1_Q1`Q50O2n0100000020000Q1_Q1`Q4|O2n0100000020100n0100000020101n0100000020001Q4rO3eQ15f6O1f4O6Q13f6O1f5O6Q11Q1GQ1HQ1GQ1IQ1JQ13f6O1Q1KO2Q4yO2Q4zQ1HQ1GQ1JQ13Q1HQ10Q1IQ4wQ1JQ15f6O1Q1>O2O2Q4{f6n0100000020000S51O1S52Q14O2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1ZQ51O1O1S53O1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q53O2O2Q1_Q1`Q53O2n0100000020000Q1HQ1GQ1JQ52Q1aO2Q1HQ1GQ1LQ1JQ1MQ19Q1:Q1;Q1YQ1bQ51O1O1S54O1O1O1O1Q1>O2O1Q1PQ1\Q1]Q1^Q17O1Q54O2O2Q1_Q1`Q54O2n0100000020000Q1_Q1`Q51O2n0100000020100n0100000020101n0100000020001Q4rO3eQ11Q1Gg028oQ1`f6O2Q4rO3ei2G4HavopB012Gi2H3HsspB012Hi2I3HbvpB012Ii2J3HbwpB012Ji2K5HwrappB012Ki2L3HstpB012Li2M1spB012Mo").
Qed.


(** ** A3: the BUSY run dispatches to [deflate_slow] and plumbs its result *)

Lemma dispatch_slow : forall s,
  4 <= dg_level (d_cfg s) ->
  dg_level (d_cfg s) <> 0 ->
  dg_strategy (d_cfg s) = 0 ->
  dispatch Z_FINISH s = deflate_slow Z_FINISH s.
Proof.
  intros s Hl4 Hl0 Hstrat.
  unfold dispatch. cbv zeta.
  rewrite (proj2 (Z.eqb_neq (dg_level (d_cfg s)) 0) Hl0).
  rewrite Hstrat.
  change (Z.eqb 0 Z_HUFFMAN_ONLY) with false.
  change (Z.eqb 0 Z_RLE) with false.
  cbv iota.
  unfold cfg_func.
  rewrite (proj2 (Z.eqb_neq (dg_level (d_cfg s)) 0) Hl0).
  rewrite (proj2 (Z.leb_gt (dg_level (d_cfg s)) 3) ltac:(lia)).
  cbv iota. reflexivity.
Qed.

(** The [deflate_run] arms at BUSY, one lemma per [BlockState] the slow
    path can return at [Z_FINISH]. *)

Lemma deflate_run_arm : forall s bs sa,
  d_status s = BUSY_STATE ->
  dispatch Z_FINISH s = (bs, sa) ->
  deflate_run Z_FINISH s
  = match bs with
    | NeedMore =>
        DfRet Z_OK (if Z.eqb (zs_availout (d_strm sa)) 0
                    then setD_lastflush (-1) sa else sa)
    | FinishStarted =>
        DfRet Z_OK
          (if Z.eqb (zs_availout (d_strm (setD_status FINISH_STATE sa))) 0
           then setD_lastflush (-1) (setD_status FINISH_STATE sa)
           else setD_status FINISH_STATE sa)
    | FinishDone =>
        if Z.leb (d_wrap (setD_status FINISH_STATE sa)) 0
        then DfRet Z_STREAM_END (setD_status FINISH_STATE sa)
        else deflate_trailer (setD_status FINISH_STATE sa)
    | BlockDone =>
        let sc := setD_ts (tr_stored_block [] 0 0 (d_ts sa)) sa in
        let se := flush_pending sc in
        if Z.eqb (zs_availout (d_strm se)) 0
        then DfRet Z_OK (setD_lastflush (-1) se)
        else if Z.leb (d_wrap se) 0 then DfRet Z_STREAM_END se
             else deflate_trailer se
    end.
Proof.
  intros s bs sa Hst Edisp.
  unfold deflate_run.
  rewrite Hst.
  change (Z.eqb BUSY_STATE FINISH_STATE) with false.
  cbn [andb]. cbv iota.
  change (Z.eqb BUSY_STATE INIT_STATE) with false.
  cbn [andb]. cbv iota.
  rewrite ?Hst.
  change (Z.eqb BUSY_STATE INIT_STATE) with false. cbv iota.
  change (Z.eqb BUSY_STATE GZIP_STATE) with false. cbv iota.
  change (negb (Z.eqb Z_FINISH Z_NO_FLUSH)) with true.
  change (Z.eqb BUSY_STATE FINISH_STATE) with false.
  cbn [negb andb].
  rewrite !orb_true_r.
  cbv iota.
  rewrite Edisp.
  cbv beta iota zeta.
  destruct bs.
  - reflexivity.
  - (* BlockDone: reduce the flush-selector at Z_FINISH *)
    change (Z.eqb Z_FINISH Z_PARTIAL_FLUSH) with false.
    change (negb (Z.eqb Z_FINISH Z_BLOCK)) with true.
    change (Z.eqb Z_FINISH Z_FULL_FLUSH) with false.
    cbv iota.
    change (negb (Z.eqb Z_FINISH Z_FINISH)) with false.
    cbv iota. reflexivity.
  - change (negb (Z.eqb Z_FINISH Z_FINISH)) with false. cbv iota.
    reflexivity.
  - reflexivity.
Qed.


(** ** A4: the zlib trailer — four adler bytes, drained, [Z_STREAM_END] *)

Lemma deflate_trailer_zlib : forall s,
  d_wrap s = 1 ->
  bw_out (ts_bw (d_ts s)) = [] ->
  bw_valid (ts_bw (d_ts s)) = 0 ->
  4 <= zs_availout (d_strm s) ->
  let ad := zs_adler (d_strm s) in
  let tb := [u8 (Z.shiftr (Z.shiftr ad 16) 8);
             u8 (Z.land (Z.shiftr ad 16) 255);
             u8 (Z.shiftr (Z.land ad 65535) 8);
             u8 (Z.land (Z.land ad 65535) 255)] in
  let s' := setD_wrap (-1)
              (flush_pending
                 (setD_ts (putShortMSB (Z.land ad 65535)
                             (putShortMSB (Z.shiftr ad 16) (d_ts s))) s)) in
  deflate_trailer s = DfRet Z_STREAM_END s'
  /\ zs_out (d_strm s') = zs_out (d_strm s) ++ tb
  /\ d_wrap s' = -1
  /\ zs_in (d_strm s') = zs_in (d_strm s)
  /\ zs_done (d_strm s') = zs_done (d_strm s)
  /\ zs_adler (d_strm s') = zs_adler (d_strm s)
  /\ zs_totalin (d_strm s') = zs_totalin (d_strm s).
Proof.
  intros s Hwrap Hbw Hbv Havo.
  cbv zeta.
  set (ad := zs_adler (d_strm s)) in *.
  set (tst := putShortMSB (Z.land ad 65535)
                (putShortMSB (Z.shiftr ad 16) (d_ts s))) in *.
  set (sc := setD_ts tst s) in *.
  assert (Hpend : bw_out (ts_bw tst)
                  = [u8 (Z.shiftr (Z.shiftr ad 16) 8);
                     u8 (Z.land (Z.shiftr ad 16) 255);
                     u8 (Z.shiftr (Z.land ad 65535) 8);
                     u8 (Z.land (Z.land ad 65535) 255)]).
  { unfold tst, putShortMSB, set_bw, bw_put_byte.
    cbn [ts_bw bw_out].
    rewrite Hbw. reflexivity. }
  assert (Hval : bw_valid (ts_bw tst) = 0).
  { unfold tst, putShortMSB, set_bw, bw_put_byte.
    cbn [ts_bw bw_valid]. exact Hbv. }
  assert (Ects : d_ts sc = tst) by reflexivity.
  assert (Ecstrm : d_strm sc = d_strm s) by reflexivity.
  (* the flushed queue and moved bytes *)
  assert (Hfb : bw_out (ts_bw (tr_flush_bits (d_ts sc)))
                = bw_out (ts_bw tst)).
  { unfold tr_flush_bits, bw_flush.
    rewrite Ects, Hval.
    change (Z.ltb 0 0) with false. cbv iota.
    cbn [set_bw ts_bw bw_out]. reflexivity. }
  destruct (flush_pending_frame sc)
    as (Fls & Fcfg & Fwrap & Fstat & Fin & Fdone & Fad & Fti & Fdt
        & Fsb & Fsn & Ftr & Favo).
  (* the drained shape of [flush_pending sc] *)
  assert (Hflush :
      zs_out (d_strm (flush_pending sc)) = zs_out (d_strm s)
        ++ [u8 (Z.shiftr (Z.shiftr ad 16) 8);
            u8 (Z.land (Z.shiftr ad 16) 255);
            u8 (Z.shiftr (Z.land ad 65535) 8);
            u8 (Z.land (Z.land ad 65535) 255)]
      /\ bw_out (ts_bw (d_ts (flush_pending sc))) = []).
  { unfold flush_pending. cbv zeta.
    rewrite Hfb, Hpend.
    match goal with
    | |- context [zlen ?L] => change (zlen L) with 4
    end.
    rewrite Ecstrm.
    destruct (Z.ltb_spec (zs_availout (d_strm s)) 4) as [H|H]; [lia|].
    change (Z.eqb 4 0) with false. cbv iota.
    dsimp.
    cbn [set_bw ts_bw bw_out].
    change (Z.to_nat 4) with 4%nat.
    cbn [skipn firstn].
    split; reflexivity. }
  destruct Hflush as (Hout & Hempty).
  repeat apply conj.
  - (* the equation *)
    unfold deflate_trailer. cbv zeta.
    rewrite Hwrap.
    change (Z.eqb 1 2) with false. cbv iota.
    fold ad. fold tst. fold sc.
    assert (Ewsc : d_wrap sc = 1) by (unfold sc; dsimp; exact Hwrap).
    rewrite Fwrap, Ewsc.
    change (Z.ltb 0 1) with true. cbv iota.
    dsimp.
    rewrite Hempty.
    change (zlen (@nil Z)) with 0.
    change (Z.eqb 0 0) with true. cbn [negb]. cbv iota.
    reflexivity.
  - dsimp. exact Hout.
  - dsimp. reflexivity.
  - dsimp. rewrite Fin, Ecstrm. reflexivity.
  - dsimp. rewrite Fdone, Ecstrm. reflexivity.
  - dsimp. rewrite Fad, Ecstrm. reflexivity.
  - dsimp. rewrite Fti, Ecstrm. reflexivity.
Qed.

Print Assumptions deflate_entry.
Print Assumptions deflate_body_header.
Print Assumptions dispatch_slow.
Print Assumptions deflate_run_arm.
Print Assumptions deflate_trailer_zlib.
