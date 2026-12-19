(* SPDX-License-Identifier: MIT *)
(** * ZReproG6H — the bound fit, part H: one flush event fits the budget.


    [tr_flush_block_len]: whichever arm the level>=1, strategy-0
    dispatcher takes at a walk snapshot, the bit writer grows by at most
    [8*stored_len + 40] bits of [ceil8] potential.
      * STORED   — part B's exact cost (align + 32 + bytes), 40 on the nose.
      * STATIC   — the stored guard's failure caps the byte cost at
                   [stored_len + 3]; part G's SL dominates the arm's data
                   bits EXACTLY (static trees are [LenB], so part C's
                   walk applies directly).
      * DYNAMIC  — same shape through OL + 6.  The dispatch trees are the
                   GUARDED scanned trees (a 65535 sentinel at maxc+1), so
                   part C's global-[LenB] [compress_block_len] does NOT
                   apply; the per-token-width variant here does, using the
                   [tok_widths_ok] window part G exports.

    Then [flush_block_only_acct] threads it through part A's
    [flush_pending] conservation.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Chunk ZBitsOut BwStream Trees BtWin CbEmit CbFold ClStream
  SendItems SendGo SendGoWf ScanCount ScanBase HuffCover Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import ZReproL0 SwTally
  BtFrame G3DynA ZReproG6A ZReproG6B ZReproG6C ZReproG6D ZReproG6E
  ZReproG6F ZReproG6G.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproG6H () := "C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4Tree00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4CbSt00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A3bwvC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4c_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7tok_encC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbFold6tok_atC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4c_sxC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6G=tok_widths_okC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z4landK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z6shiftlK47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z8eqb_specK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes7reflect00I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3eqbI47Corelib4Init9Datatypes4bool00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3Tok00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3Tok01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3Tok02I47Corelib4Init5Logic3and00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A5zbitsI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6CbStep00C56Stdlib6ZArith6BinInt1Z3ltbK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6CbStep01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4CbSt01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9send_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;extra_dbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6d_codeC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;extra_lbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;length_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8LITERALSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut<bw_send_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;base_lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9base_distK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6CbStep02C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6C8tok_costC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A?zbits_send_codeK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5t_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8Buf_sizeK47Corelib4Init5Logic3and01C47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk9MIN_MATCHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk9MAX_MATCHI47Corelib4Init9Datatypes4prod00I46Stdlib;setoid_ring<Ring_polynom5PExpr00K47Corelib4Init9Datatypes4list02C46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr06K46Stdlib;setoid_ring<Ring_polynom5PExpr05K46Stdlib;setoid_ring<Ring_polynom5PExpr03K47Corelib4Init5Logic4True01C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z7quotremI46Stdlib;setoid_ring<Ring_polynom3Mon00I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring<Ring_polynom:norm_substC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init5Logic6eq_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit;lcode_rangeK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega3Op205C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit4znthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec;length_baseC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec<length_extraC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit>DcodeRange_allK46Stdlib9micromega7EnvRing5PExpr04C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec9dist_baseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec:dist_extraC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6CAextra_lbits_rangeC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6CAextra_dbits_rangeK46Stdlib9micromega=RingMicromega3Op201C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A?zbits_send_bitsK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit6cb_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7cb_step".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Static-table lengths fit the LenB window (for the static arm).
   ========================================================================== *)

Definition g6_stl15_at (v : Z) : bool :=
  (0 <=? t_len static_ltree v) && (t_len static_ltree v <=? 15).

Lemma g6_stl15_all : forallb g6_stl15_at (zseq 286 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma static_ltree_LenB : LenB static_ltree 286.
Proof.
  intros v Hv.
  pose proof (forallb_zseq' g6_stl15_at 286 286 v
                ltac:(vm_compute; reflexivity) g6_stl15_all Hv) as H.
  unfold g6_stl15_at in H.
  apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Definition g6_std15_at (v : Z) : bool :=
  (0 <=? t_len static_dtree v) && (t_len static_dtree v <=? 15).

Lemma g6_std15_all : forallb g6_std15_at (zseq 30 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma static_dtree_LenB : LenB static_dtree 30.
Proof.
  intros v Hv.
  pose proof (forallb_zseq' g6_std15_at 30 30 v
                ltac:(vm_compute; reflexivity) g6_std15_all Hv) as H.
  unfold g6_std15_at in H.
  apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

(* ==========================================================================
   2.  The per-token-widths compress_block bit walk (guarded trees).
   ========================================================================== *)

Lemma cb_step_len_tok : forall sym symnext lt dt st,
  bwv (c_bw st) ->
  tok_enc (tok_at sym (c_sx st)) ->
  tok_widths_ok lt dt (tok_at sym (c_sx st)) ->
  zbits (c_bw (cb_out (cb_step sym symnext lt dt st)))
    = zbits (c_bw st) + tok_cost lt dt (tok_at sym (c_sx st))
  /\ bwv (c_bw (cb_out (cb_step sym symnext lt dt st))).
Proof.
  ltac2:(KReplay.run1 (kr_t_ZReproG6H ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2g0000g001HS10g001fS11Q11g003AS12g004\S13g005jS14f0O1O1g007CS15g008_S16f5g00:;S17f1O1O2O1g00;TS18f4f3Q16f6Q17f2O1O2O3g00<lS19g00=IS1:f7Q17f3O1O1g00=gS1;g00>ES1<Q1<Q1<Q1<Q1<Q1<Q1<g00>jS1=O1O1S1>O1S1?O1O1O1O1O1S1@O2g00?OS1AQ1:f7Q19Q17f3O1Q1;Q1=O1O2O1Q1@O2Q1;g00?oS1BQ1BQ1BQ1=O1O1S1CO1S1DO1S1EO2O2S1FQ10f8Q19Q17f4O1Q1;Q1BQ1=O1O1S1GO2O1Q10g00@TS1Hf1g00A6S1IO2g00ATS1Jg00B7S1KQ10f1Q1IO3g00BQS1Lf1Q1IO2O2Q1Lf2Q1IO2g00BnS1MQ1JQ1KQ10f3Q1IO3Q15Q1Mg00CNS1Nf1g00DhS1Of4O1g00FBS1PQ19f4Q1;Q1<Q1=O1O1S1QO2f5O2S1Rn0100000020000O1Q18f<f;Q1MQ1Nf2Q1Of5O1Q1PQ19f5Q1QO2f6O2S1Sn0100000020000O3g00G\S1TQ1KQ10g00H7S1UQ14g00IGS1VQ12Q1MQ1Vg00JdS1WQ19Q17f;O1Q1QO2S1Xf>O2S1Yg00KAS1Zg00L^S1[Q1XQ1Mg00N9S1\f3g00OUS1]f6f=Q14f;O1O3S1^Q1MQ1\Q1Lg00Q3S1_g00RSS1`g00SnS1af7Q1;Q1=O1O2S1bO1S1cO1S1dQ1IO2Q1]Q1cf<Q1MQ1\Q1Lg00TKS1eg00UkS1ff6O1O1S1gQ1IO2Q1]Q19Q19Q1ff6O1g00WKS1hO2Q1;Q1=O1O2f=Q14f;O1O3S1ig00XhS1jQ1af6g00ZLS1kQ1ff6O1O1O2Q1gQ1iO3n0100000020000O3S1lQ1jQ1aQ1bg00[lS1mQ1cO1O2Q1dQ1lO3n0100000020101n0100000020001O2S1nO1g00]JS1oQ1nO1n0100000020101f0f0i201ri211sn0112000021012110121O1S1pO1Q19Q1UQ14f;O1O1S1qg00^gS1rf=f<Q1MQ1Nf3Q1Of6O1Q1PQ19f6Q1QO2S1sf7O2n0100000020000O3O2O3Q13Q1pO1O2i222HwpB1122i232HepB1123f1Q1KQ10f4Q1IO3S1tQ15Q1Of4O1O1Q18f<f;Q1Of5O1O3g00`:S1uf6f=Q14f;O1f:g00aTS1vQ10f?Q19Q17f;O1Q1GO2O1S1wO2Q1KQ10f6Q1wO3S1xeQ1xQ1vQ10Q19Q1:f@Q17f<O1O1Q1@O2Q1AQ1:f@Q19Q17f<O1Q1;Q1=O1O2O1Q1@O2Q1EO2O2S1yO2Q1KQ10f8Q1yO3S1zeQ1zQ10g00anS1{g00bNS1|O1g00c:S1}Q1|O1g00cZS1~Q10f1O2S20g00d8S21Q10O1g00dVS22g00e:S23Q10O1g00eeS24g00fDS25Q25g00fdS26g00gDS27Q23Q10O1Q24Q25Q25Q26g00ghS28Q23Q10O1Q24Q25Q25Q26g00hLS29Q10g00i7S2:Q10Q1IO2S2;g00iZS2<g00jAS2=Q10Q1=O2S2>O4g00jdS2?O7S2@Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q2>Q2<Q2:Q10Q1;Q1?O1S2AO2O4Q2?O7O7g00kDS2BQ25O1Q27Q23Q10O1Q24Q25Q25Q26Q2@Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q2>Q2<Q2:Q10Q1;Q1BQ1DO1S2CO1S2DO2O4Q2?O7O7S2EO8g00kfQ23Q10O1Q26O2S2Fg00lHf0f2Q1vQ1Mg00m:S2GO2S2HQ1KQ1Mg00mZf0f2O2Q2GO3dg00nFQ10Q1If1O3O4S2Ii244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127S2JQ10Q1Tg00neS2KQ1If0O2S2LQ2Kf0Q2AO2O2Q1TQ2KQ1If1O2Q2Kf1Q2DO2O2pB1000pB1127S2Mf0g00oAS2Nf@f9O2S2Of3O2i287__arithpB2128i298heq_distpB2129i2:6heq_lcpB212:Q1TQ2KQ1IQ2Nf=f6O2S2PO2Q2KQ2Pg010[S2QO2O2eO5Q1TQ1KQ10Q1UQ1^O1Q19Q1qQ2PO2O3Q13Q1^O1O2Q1TQ1KQ10Q1UQ1]f7f>Q14f<O1O3S2RO1Q19Q1UQ14f<O1O1S2SQ2Nf>f7O2O2O3Q13Q2RO1Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17f=O1Q1QO2S2Tf@O2Q1ZQ1[Q2TQ1]f8f?Q14f=O1O3O2S2UO1Q1oQ2UO1n0100000020000f0f0n0112000021012110121O1S2VO1Q19Q1UQ14f=O1O1Q2Nf?f8O2O2O3Q13Q2VO1O2f0Q1KQ10Q1UQ1]f9f@Q14f>O1O3O1Q19Q1UQ14f>O1O1Q2OO2O3Q13Q1]f:fAQ14f?O1O3O1Q1WQ19Q17f@O1Q1QO2S2WfCO2S2XQ1MQ1MQ1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1Vf0Q1ZQ1[Q19Q17fBO1Q1QO2Q1]f=fDQ14fBO1O3O2S2YO1Q1oQ2YO1n0100000020000f0f0n0112000021012110121O1S2ZO1Q19Q1UQ14fBO1O1Q2NfDf=O2O2O3Q13Q2ZO1O2f0g012;S2[Q1KQ10Q1UQ1]f<fCQ14fAO1O3S2\O1Q19Q1UQ14fAO1O1Q2NfCf<O2O2S2]O3Q13Q2\O1f2f1O4Q1TQ1KQ10Q1UQ14Q1[Q19Q17fAO1Q1QO2Q2\O2O1S2^O1Q2]O3Q13Q2^O1O2eS2_Q2_i2;1bn0112;01020101pB212;i2<2HvpB012<i2=2HzpB012=f1f0O2n2001000010121000000i2>1apB212>Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1YQ1ZQ1[Q1XQ1^O2S2`O1Q1oQ2`O1n0100000020000f0f0n0112000021012110121O1S2aO1Q19Q1qQ1rf=f<Q1Of6O1O3O2O3Q13Q2aO1O2epB0122pB0123i2?1EpB012?f0O1g012VS2bQ1tO1Q15Q1RO1Q18f<f;Q1SO3Q1TQ1TQ2Kg012oS2cQ1sO2Q2KQ1sg014MS2dO2O2Q1TQ2KQ1;Q1=O1f7O2Q2Kf7Q1;Q1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ2CO1O1S2eO1O1S2fO1O1O1O1O1O1O1O1S2gO2O2Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17f<O1Q1QO2S2hf?O2Q1ZQ1[Q2hQ1MQ1\Q1LQ1_Q1`Q1af8Q1;Q1=O1O2S2iO1S2jO1S2kQ1IO2Q1]Q2jf=Q1MQ1\Q1LQ1eQ1ff7O1O1S2lQ1IO2Q1]Q19Q19Q1ff7O1Q1hO2Q1;Q1=O1O2f>Q14f<O1O3S2mQ1jQ1af7Q1kQ1ff7O1O1O2Q2lQ2mO3n0100000020000O3S2nQ1jQ1aQ2iQ1mQ2jO1O2Q2kQ2nO3n0100000020101O2S2oO1Q1oQ2oO1n0100000020101f0f0n0112000021012110121O1S2pO1Q19Q2SQ1rf>f=Q1PQ19f7Q1QO2f8O2O3O2O3Q13Q2pO1O2f1Q1TQ2KQ2cQ19f8Q1QO2S2qO2Q2KQ2qQ2dO2O2Q1TQ2KQ2cQ19f9Q1QO2S2rO2Q2KQ2rQ2dO2Q1TQ2KQ1;Q1=O1f;O2Q2Kf;Q2gO2O2Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ2XQ1ZQ1[Q2WQ1MQ1\Q1LQ1_Q1`Q1af<Q1;Q1=O1O2S2sO1S2tO1S2uQ1IO2Q1]Q2tfAQ1MQ1\Q1LQ1eQ1ff;O1O1S2vQ1IO2Q1]Q19Q19Q1ff;O1Q1hO2Q1;Q1=O1O2fBQ14f@O1O3S2wQ1jQ1af;Q1kQ1ff;O1O1O2Q2vQ2wO3n0100000020000O3S2xQ1jQ1aQ2sQ1mQ2tO1O2Q2uQ2xO3n0100000020101O2S2yO1Q1oQ2yO1n0100000020101f0f0n0112000021012110121O1S2zO1Q19Q1UQ14f@O1O1Q1rfBfAQ1PQ19f;Q1QO2S2{f<O2O3O2O3Q13Q2zO1O2pB1000f0Q2KQ2cQ2{O2Q2KQ19f<Q1QO2Q2dO2Q1TQ2KQ1;Q1=O1f>O2Q2Kf>Q2gO2O2Q1TQ2KQ1;Q1=O1f?O2Q2Kf?Q2gO2Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17fDO1Q1QO2S2|fGO2Q1ZQ1[Q2|Q1MQ1\Q1LQ1_Q1`Q1af@Q1;Q1=O1O2S2}O1S2~O1S30Q1IO2Q1]Q2~fEQ1MQ1\Q1LQ1eQ1ff?O1O1S31Q1IO2Q1]Q19Q19Q1ff?O1Q1hO2Q1;Q1=O1O2fFQ14fDO1O3S32Q1jQ1af?Q1kQ1ff?O1O1O2Q31Q32O3n0100000020000O3S33Q1jQ1aQ2}Q1mQ2~O1O2Q30Q33O3n0100000020101O2S34O1Q1oQ34O1n0100000020101f0f0n0112000021012110121O1S35O1Q19Q1UQ14fDO1O1Q1rfFfEQ1PQ19f?Q1QO2f@O2O3O2O3Q13Q35O1O2f0Q2KQ1;Q1=O1fAO2Q2KfBQ2gO2Q1{g015kS36g016KS37Q10O1Q37Q10O1O2S38O1S39Q1}Q38O1S3:g0175S3;Q10fCQ1{Q10O1O3Q1}Q10O1g017US3<g018DS3=f0f1g0193S3>Q10Q1=O2S3?g019]Q10g01:GS3@Q10Q3?g01;1Q10Q1QO2S3AO3Q3AO3S3Bg01;[S3CQ2HQ1KQ1Mg01<7Q10Q1IQ1;Q1=O1Q19g01<hS3DQ1ag01=ES3EQ1Lg01=bS3Ff1O:S3GQ1}Q36Q36Q10g01>CO2g01>kQ10O1O2O1S3Hg01?SS3IQ10Q1Lg01@9S3JQ10Q1IQ1;Q1=O1Q19Q3DQ1aQ3EQ1LQ3FQ3=f0Q3?O<Q3JQ10Q1IQ1;Q1=O1Q19Q3DQ1aQ3EQ1LQ3FQ3=f0Q3BO<O4i2@3lmppB212@Q2GO3dO7S3Ki2A7fv_listpB212Ai2B8hyp_listpB212BQ1KQ10fBQ1aQ19fBQ1QO2Q1QO2O3S3LeQ3Lg01@fS3MQ10Q1aQ19fCQ1QO2Q1QO2Q10Q1TQ1TQ2KQ1IQ2NfKQ19Q19Q1ff0O1Q1hO2Q1;Q1=O1O2S3NO2S3OO2Q2KQ3OQ2AO2O2Q1TQ2KQ1IQ2NfJQ1`Q1afEQ1;Q1=O1O2O1O2S3PO2Q2KQ3PQ2AO2O2S3QO2i2C1zpB012Cf=fCf0O6Q1TQ1TQ2KQ1IQ2NfJQ19Q19Q1ffCO1Q1hO2Q1;Q1=O1O2O2S3RO2Q2KQ3RQ2AO2O2Q1TQ2KQ1IQ2NfIQ1`Q1afDQ1;Q1=O1O2O1O2S3SO2Q2KQ3SQ2AO2O2O2Q1TQ1TQ2KQ1IQ2NfKQ19Q19Q1ffDO1Q1hO2Q1;Q1=O1O2O2S3TO2Q2KQ3TQ2AO2O2Q3QQ1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17fJO1Q1QO2S3UfMO2Q1ZQ1[Q3UQ1MQ1\Q1LQ1_Q1`Q1afFQ1;Q1=O1O2S3VO1S3WO1S3XQ1IO2Q1]Q3WfKQ1MQ1\Q1LQ1eQ1ffEO1O1S3YQ1IO2Q1]Q19Q19Q1ffEO1Q1hO2Q1;Q1=O1O2fLQ14fJO1O3S3ZQ1jQ1afEQ1kQ1ffEO1O1O2Q3YQ3ZO3n0100000020000O3S3[Q1jQ1aQ3VQ1mQ3WO1O2Q3XQ3[O3n0100000020101O2S3\O1Q1oQ3\O1n0100000020101f0f0n0112000021012110121O1S3]O1Q19Q1UQ14fJO1O1Q1rfLfKQ1PQ19fEQ1QO2fFO2O3O2O3Q13Q3]O1O2f0Q1TQ2KQ1IQ2NfMQ19Q19Q1ffFO1Q1hO2Q1;Q1=O1O2O2S3^O2Q2KQ3^Q2AO2O2Q1TQ2KQ1IQ2NfMQ1`Q1afHQ1;Q1=O1O2O1O2S3_O2Q2KQ3_Q2AO2O2Q39Q3:Q3;Q10fIQ1{Q10O1O3Q1}Q10O1Q3KpB212ApB212BQ1KQ10fHQ1aQ19fHQ1QO2S3`Q1QO2S3aO3S3beQ3bg01ADQ10fIQ10Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17fOO1Q1QO2S3cfRO2Q1ZQ1[Q3cQ1MQ1\Q1LQ1_Q1`Q1afKQ1;Q1=O1O2S3dO1S3eO1S3fQ1IO2Q1]Q3efPQ1MQ1\Q1LQ1eQ1ffJO1O1S3gQ1IO2Q1]Q19Q19Q1ffJO1Q1hO2Q1;Q1=O1O2fQQ14fOO1O3S3hQ1jQ1afJQ1kQ1ffJO1O1O2Q3gQ3hO3n0100000020000O3S3iQ1jQ1aQ3dQ1mQ3eO1O2Q3fQ3iO3n0100000020101O2S3jO1Q1oQ3jO1n0100000020101f0f0n0112000021012110121O1S3kO1Q19Q1UQ14fOO1O1Q19Q19Q19Q2NfQQ3NO2Q1eQ1ff0O1O1O2Q2NfPQ3eO2O2Q3fO2O2O3Q13Q3kO1O2pB012Cg01A`fIQ1vQ10fRQ19Q17fNO1Q1GO2O1S3lO2Q1KQ10fIQ3lO3S3meQ3mQ1vQ10Q19Q1:fSQ17fOO1O1Q1@O2Q1AQ1:fSQ19Q17fOO1Q1;Q1=O1O2O1Q1@O2Q1EO2O2S3nO2Q1KQ10fKQ3nO3S3oeQ3oQ10Q1{Q1|O1Q1}Q1|O1Q20Q21Q10O1Q22Q23Q10O1Q24Q25Q25Q26Q28Q23Q10O1Q24Q25Q25Q26Q29Q10g01CAS3pQ10Q2>Q2:Q10Q1QO2S3qO3S3rQ2<Q2:Q10Q1;Q1BQ1<Q2eO1O1O1S3sO2O4Q2?O7Q2BQ25O1Q22Q23Q10O1Q24Q25Q25Q26Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q3qQ2<Q3rO4Q2?O7Q2BQ25O1Q27Q23Q10O1Q24Q25Q25Q26Q2@Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q2>g01CdS3tQ2:Q10Q1;Q2fO1S3uO2O4Q2?O7O7O8O8Q2FQ2IpB2124pB2125pB2126pB0127Q10Q2KQ19f0Q1QO2Q3sO2Q2KQ1QQ19f1Q1QO2O2Q1TQ2KQ1If2O2g01DKS3vf2Q3uO2O2pB1000pB1000pB1127f0fLf?f@O3pB2128pB2129pB212:O2Q1TQ1TQ2KQ1IQ1ffIO1O2Q3vQ1ffIO1Q1;Q1<Q1BQ1>O1O1O1S3wO2O2Q1TQ1TQ2Kg01DgS3xg01FAS3yQ1ffIO1O2S3zQ19fIQ1QO2S3{O2Q3vQ3{Q19Q3zg01GgS3|Q1GQ3xg01HDS3}Q1ffIO1O2S3~O2O2O2O2Q2KQ3~Q2DO2O2O2Q1TQ1TQ2KQ1IQ1ffJO1O2Q3vQ1ffJO1Q3wO2O2Q1TQ1TQ2KQ3xQ3yQ1ffJO1O2S40Q19fJQ1QO2S41O2Q3vQ41Q19Q40Q3|Q1GQ3xQ3}Q1ffJO1O2S42O2O2O2O2Q2KQ42Q2DO2O2Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17fPO1Q1QO2S43fSO2Q1ZQ1[Q43Q1MQ1\Q1LQ1_Q1`Q1afLQ1;Q1=O1O2S44O1S45O1S46Q1IO2Q1]Q45fQQ1MQ1\Q1LQ1eQ1ffKO1O1S47Q1IO2Q1]Q19Q19Q1ffKO1Q1hO2Q1;Q1=O1O2S48fRQ14fPO1O3S49Q1jQ1afKQ1kQ1ffKO1O1O2Q47Q49O3n0100000020000O3S4:Q1jQ1aQ44Q1mQ45O1O2Q46Q4:O3n0100000020101O2S4;O1Q1oQ4;O1n0100000020101f0f0n0112000021012110121O1S4<O1Q19Q1UQ14fPO1O1Q19Q19Q19Q2NfRQ48O2Q47O2Q2NfQQ45O2O2Q46O2O2O3Q13Q4<O1O2f0Q1TQ2KQ1IQ1ffLO1O2Q3vQ1ffLO1Q3wO2O2Q1TQ1TQ2KQ3xQ3yQ1ffMO1O2S4=Q19fMQ1QO2S4>O2Q3vQ4>Q19Q4=Q3|Q1GQ3xQ3}Q1ffMO1O2S4?O2O2O2O2Q2KQ4?Q2DO2O2g01IkQ1afOQ1;Q1=O1O2S4@Q1vQ10fWQ19Q17fSO1Q1GO2O1S4AO2Q1KQ10fNQ4AO3S4BeQ4BQ1vQ10Q19Q1:fXQ17fTO1O1Q1@O2Q1AQ1:fXQ19Q17fTO1Q1;Q1=O1O2O1Q1@O2Q1EO2O2S4CO2Q1KQ10fPQ4CO3S4DeQ4DQ1TQ2KQ1IQ1ffPO1O2Q3vQ1ffPO1Q3wO2Q1TQ2KQ1IQ1afRQ1;Q1=O1O2S4EO2Q3vQ4EQ2gO2O2f3Q2KQ1IQ1ffRO1O2Q3vQ1ffSO1Q3wO2Q10Q1{Q1|O1Q1}Q1|O1Q20Q21Q10O1Q22Q23Q10O1Q24Q25Q25Q26Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q2>Q2<Q2:Q10Q2gO2S4FO4Q2?O7Q2BQ25O1Q22Q23Q10O1Q24Q25Q25Q26Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q2:Q10Q1;Q1=O1O2S4GQ2<Q2>O4Q2?O7Q2BQ25O1Q27Q23Q10O1Q24Q25Q25Q26Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q2;Q2<g01KOQ10Q2>Q4GO3S4HO4Q2?O7Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q4HQ3tQ4FO4Q2?O7O7O8O8Q2FQ2IpB2124pB2125pB2126pB0127Q10Q2Kf0Q2gO2Q2KQ1;Q1=O1f1O2Q1TQ2KQ1IQ1af2Q1;Q1=O1O2S4IO2Q3vQ4IQ2gO2O2pB1000pB1000pB1127f0fVfCfDO3pB2128i2D2H0pB012Di2E1HpB012Ef1f0O2n2001000000121000000pB2129pB212:O2Q1TQ1TQ2KQ1IQ1`Q4@O1S4JO2Q3vQ4JQ1;Q1BQ1?O1O1S4KO2O2Q1TQ1TQ2KQ3xg01L2S4LQ4JO2S4MQ19Q4@Q1;Q1=O1O2S4NO2Q3vQ4NQ19Q4MQ3|Q1GQ3xg01MVS4OQ4JO2S4PO2O2O2O2Q2KQ4PQ2DO2O2O2Q1TQ1TQ2KQ1IQ1`Q1afPQ1;Q1=O1O2S4QO1S4RO2Q3vQ4RQ4KO2O2Q1TQ1TQ2KQ3xQ4LQ4RO2S4SQ19Q4QQ1;Q1=O1O2S4TO2Q3vQ4TQ19Q4SQ3|Q1GQ3xQ4OQ4RO2S4UO2O2O2O2Q2KQ4UQ2DO2O2Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17fUO1Q1QO2S4VfXO2Q1ZQ1[Q4VQ1MQ1\Q1LQ1_Q1`Q1afQQ1;Q1=O1O2S4WO1S4XO1S4YQ1IO2Q1]Q4XfVQ1MQ1\Q1LQ1eQ1ffPO1O1S4ZQ1IO2Q1]Q19Q19Q1ffPO1Q1hO2Q1;Q1=O1O2S4[fWQ14fUO1O3S4\Q1jQ1afPQ1kQ1ffPO1O1O2Q4ZQ4\O3n0100000020000O3S4]Q1jQ1aQ4WQ1mQ4XO1O2Q4YQ4]O3n0100000020101O2S4^O1Q1oQ4^O1n0100000020101f0f0n0112000021012110121O1S4_O1Q19Q1UQ14fUO1O1Q19Q19Q19Q2NfWQ4[O2Q4ZO2Q2NfVQ4XO2O2Q4YO2O2O3Q13Q4_O1O2f0Q1TQ2KQ1IQ1`Q4EO1S4`O2Q3vQ4`Q4KO2O2Q1TQ1TQ2KQ3xQ4LQ1`Q1afSQ1;Q1=O1O2S4aO1S4bO2S4cQ19Q4aQ1;Q1=O1O2S4dO2Q3vQ4dQ19Q4cQ3|Q1GQ3xQ4OQ4bO2S4eO2O2O2O2Q2KQ4eQ2DO2O2g01O;Q1ffSO1f6O2Q1TQ2KQ1IQ1eQ1ffSO1O1S4fO2Q2KQ4fQ2DO2O2g01PWQ1`Q1afUQ1;Q1=O1O2O1S4gf2O2Q1TQ2KQ1IQ1_Q4gO1S4hO2Q2KQ4hQ2DO2O2Q1uQ19Q19Q1ffUO1Q1hO2Q1;Q1=O1O2S4if\Q14fZO1fYQ1vQ10f^Q19Q17fZO1Q1GO2O1S4jO2Q1KQ10fUQ4jO3S4keQ4kQ1vQ10Q19Q1:f_Q17f[O1O1Q1@O2Q1AQ1:f_Q19Q17f[O1Q1;Q1=O1O2O1Q1@O2Q1EO2O2S4lO2Q1KQ10fWQ4lO3S4meQ4mQ1TQ2KQ1IQ1`Q1afXQ1;Q1=O1O2S4nO1S4oO2Q3vQ4oQ4KO2Q1TQ2KQ1IQ2Nf_Q19Q19Q1ffXO1Q1hO2Q1;Q1=O1O2S4pO2S4qO2Q2KQ4qQ2DO2O2f5Q2KQ1IQ1`Q1afZQ1;Q1=O1O2O1O2Q3vQ1`Q1af[Q1;Q1=O1O2O1Q4KO2Q1TQ2KQ1IQ1ff[O1O2Q3vQ1ff[O1Q3wO2Q1TQ2KQ1IQ2NfcQ19Q19Q1ff\O1Q1hO2Q1;Q1=O1O2O2S4rO2Q2KQ4rQ2DO2O2f>Q2KQ1IQ1ff]O1O2Q3vQ1ff^O1Q3wO2Q2JQ2Mf0Q2NfgQ19Q19Q1ff`O1Q1hO2Q1;Q1=O1O2O2fIO2pB2128i2F2H2pB012Fi2G2H1pB012Gf1f0O2n2001000000121000000pB012DpB012Ef1f0O2n2001000000121000000pB2129pB212:Q1TQ2KQ1IQ2Nf\Q4iO2S4sO2Q2KQ4sQ2QO2O2eO5Q1TQ1KQ10Q1UQ1]Q4if\Q14fZO1O3S4tO1Q19Q1UQ14fZO1O1Q4sO2O3Q13Q4tO1O2Q1TQ1KQ10Q1UQ1]Q19Q19Q1ffVO1Q1hO2Q1;Q1=O1O2S4uf]Q14f[O1O3S4vO1Q19Q1UQ14f[O1O1Q2Nf]Q4uO2O2O3Q13Q4vO1Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17f\O1Q1QO2S4wf_O2Q1ZQ1[Q4wQ1MQ1\Q1LQ1_Q4oO1S4xQ1IO2Q1]Q4of]Q1MQ1\Q1LQ1eQ1ffWO1O1S4yQ1IO2Q1]Q19Q19Q1ffWO1Q1hO2Q1;Q1=O1O2S4zf^Q14f\O1O3S4{Q1jQ1afWQ1kQ1ffWO1O1O2Q4yQ4{O3n0100000020000O3S4|Q1jQ1aQ4nQ1mQ4oO1O2Q4xQ4|O3n0100000020101O2S4}O1Q1oQ4}O1n0100000020101f0f0n0112000021012110121O1S4~O1Q19Q1UQ14f\O1O1Q19Q19Q19Q2Nf^Q4zO2Q4yO2Q2Nf]Q4oO2O2Q4xO2O2O3Q13Q4~O1O2f0Q1KQ10Q1UQ1]Q4pf_Q14f]O1O3O1Q19Q1UQ14f]O1O1Q4qO2O3Q13Q1]Q19Q19Q1ffYO1Q1hO2Q1;Q1=O1O2f`Q14f^O1O3O1Q1]Q19Q19Q1ffZO1Q1hO2Q1;Q1=O1O2faQ14f_O1O3Q1\Q1HQ1eQ1ff[O1O1S50Q1IO2Q1JQ1KQ10Q50Q1IO3Q1LQ50Q1IO2S51O2Q1LQ1eQ1ff\O1O1S52Q1IO2S53Q1MQ1JQ1KQ10Q1eQ1ff]O1O1S54Q1IO3Q1TQ1KQ10Q1UQ1MQ1\f1f4Q1jQ1af_Q1kQ1ff_O1O1O2S55Q1eQ1ff_O1O1S56f4O3S57n0100000020000S58O1Q19Q1Uf4O1Q56O2O3Q13Q58O1O2f1Q1KQ10Q1eQ1ff^O1O1S59Q1IO3S5:Q3MQ10Q1IQ10Q1TQ1KQ10Q1Uf5O1Q19Q1Uf5O1f0O2O3Q13f5O1O2pB012CS5;Q2[Q1KQ10Q1Uf4O1Q19Q1Uf4O1Q1IO2O3S5<Q13f4O1Q1vQ10fhQ19Q17fdO1Q1GO2O1S5=O2Q1KQ10f_Q5=O3S5>eS5?Q5>Q1vQ10Q19Q1:fiQ17feO1O1Q1@O2Q1AQ1:fiQ19Q17feO1Q1;Q1=O1O2O1Q1@O2Q1EO2O2S5@O2Q1KQ10faQ5@O3S5AeS5BQ5AQ1TQ2KQ1IQ1`Q1afbQ1;Q1=O1O2O1S5CO2S5DQ3vQ5CQ4KO2S5EQ1KQ10Q1Uf7O1Q19Q1Uf7O1Q1IO2O3S5Ff?Q2KQ1IQ1`Q1afdQ1;Q1=O1O2S5GO1S5HO2S5IQ3vQ1`Q1afeQ1;Q1=O1O2O1S5JQ4KO2S5KQ1TQ2KQ1IQ1ffeO1O2S5LQ3vQ1ffeO1Q3wO2S5MQ1KQ10Q1Uf;O1Q19Q1Uf;O1Q1IO2O3S5NfHQ2KQ1IQ1ffgO1O2S5OQ3vQ1ffhO1Q3wO2S5PQ10Q1{Q1|O1Q1}Q1|O1Q20Q21Q10O1Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q2>g01R3S5QQ3pQ10Q2>Q2;O3O4Q2?O7Q2FQ2IpB2124pB2125pB2126pB0127Q10Q1KQ10f0Q19f0Q1IO2O3pB1127f0Q1Uf?O1O1pB2128S5RpB012FpB012Gf1f0O2n2001000000121000000pB012DpB012Ef1f0O2n2001000000121000000pB2129pB212:f5O4Q56f0O6i2H2E2pB012Hf0O1Q2bQ5:O1g01RZS5SQ55Q56f4f5Q5?Q5>Q5BQ5AQ1TQ5DQ5EQ1TQ2KQ1IQ1eQ1ffbO1O1S5TO2Q2KQ5TQ2DO2O2f?Q5IQ5KQ1TQ5LQ5MQ1TQ2KQ1IQ1eQ1fffO1O1S5UO2Q2KQ5UQ2DO2O2fHQ5OQ5PQ10Q10Q1{Q1|O1Q1}Q1|O1g01T4Q10g01TRQ10O1f1Q1~Q10f2O2O4Q21Q10O1Q22Q23Q10O1Q24Q25Q25Q26Q2EQ2BQ25O1Q22Q23Q10O1Q24Q25Q25Q26g01U0Q23Q10O1Q24Q25Q25Q26Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q2=Q10Q1<Q1=O1O2S5VQ5QQ2;O4Q2?O7O6Q2BQ25O1Q22Q23Q10O1Q24Q25Q25Q26Q28Q23Q10O1Q24Q25Q25Q26Q29Q10Q4GQ2<Q5VO4Q2?O7Q2BQ25O1Q2EO8O8O8Q2FQ2IpB2124pB2125pB2126pB0127i2I4__x2pB012IS5WQ10Q10Q1TQ2LQ2Kf0Q2DO2O2Q1KQ10f2Q1IO3g01UTpB1000Q2KQ1;Q1=O1f3O2Q1TQ2KQ1If3O2Q2Kf3Q2DO2O2pB1000pB1000pB1000pB1127pB112IS5Xf0fkQ1eQ1ffjO1O1fFfffYO5pB2128pB012FpB012Gf1f0O2n2001000000121000000pB012DpB012Ef1f0O2n2001000000121000000pB2129pB212:Q1TQ2KQ1IQ56O2Q2KQ56Q2QO2O2eO5pB012Hf0O1i2J1ei2K1nn10212;12000021112J1112KpB212;pB2120Q1TQ1KQ10Q1UQ1MQ1\Q51f0Q1jQ1af[Q1kQ1ff[O1O1O2Q50f0O3n0100000020000S5YO1Q19Q1Uf0O1Q50O2O3Q13Q5YO1O2Q1TQ1KQ10Q1UQ1MQ1\Q53f1Q1jQ1af\Q1kQ1ff\O1O1O2Q52f1O3n0100000020000S5ZO1Q19Q1Uf1O1Q52O2O3Q13Q5ZO1Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17fbO1Q1QO2S5[feO2Q1ZQ1[Q5[Q1MQ1\Q1LQ1_Q1`Q1af^Q1;Q1=O1O2S5\O1S5]O1S5^Q1IO2Q1]Q5]fcQ1MQ1\Q1LQ54Q1IO2f2Q1jQ1af]Q1kQ1ff]O1O1O2Q54f2O3n0100000020000O3S5_Q1jQ1aQ5\Q1mQ5]O1O2Q5^Q5_O3n0100000020001O2S5`O1Q1oQ5`O1n0100000020101f0f0n0112000021012110121O1S5aO1Q19Q1UQ14fbO1O1Q19Q19Q19Q2NfdQ19Q19Q1ff]O1Q1hO2Q1;Q1=O1O2O2Q54O2Q2NfcQ5]O2O2Q5^O2O2O3Q13Q5aO1O2f0Q1KQ10Q1UQ1MQ1\Q1LQ59Q1IO2f3Q1jQ1af^Q1kQ1ff^O1O1O2Q59f3O3n0100000020000O1Q19Q1Uf3O1Q59O2O3Q13Q1MQ1\Q1LQ56Q1IO2f4Q57n0100000020000O1Q1MQ1\Q1LQ1eQ1ff`O1O1S5bQ1IO2f5Q1jQ1af`Q1kQ1ff`O1O1O2Q5bf5O3n0100000020000Q1\Q1uQ5Cfgf0f1Q1vQ10fjQ19Q17ffO1Q1GO2O1S5cO2Q1KQ10faQ5cO3S5deQ5dQ1vQ10Q19Q1:fkQ17fgO1O1Q1@O2Q1AQ1:fkQ19Q17fgO1Q1;Q1=O1O2O1Q1@O2Q1EO2O2S5eO2Q1KQ10fcQ5eO3S5feQ5fQ1TQ5IQ3vQ5HQ4KO2Q1TQ2KQ1IQ2NfjQ5JO2S5gO2Q2KQ5gQ2DO2O2fAQ2KQ1IQ1`Q1affQ1;Q1=O1O2O1S5hO2Q3vQ1`Q1afgQ1;Q1=O1O2O1S5iQ4KO2Q1TQ5OQ3vQ1ffgO1Q3wO2Q1TQ2KQ1IQ2NfnQ1`Q1afiQ1;Q1=O1O2S5jO1S5kO2S5lO2Q2KQ5lQ2DO2O2fJQ2KQ1IQ1ffiO1O2Q3vQ1ffjO1Q3wO2Q2JQ2Mf0Q2NfrQ1`Q1afmQ1;Q1=O1O2O1O2fTO2pB2128pB012FpB012Gf1f0O2n2001000000121000000pB012DpB012Ef1f0O2n2001000000121000000pB2129pB212:Q1TQ2KQ1IQ2NfgQ5CO2S5mO2Q2KQ5mQ2QO2O2eO5Q1TQ1KQ10Q1UQ1]Q5Cfgf0O3S5nO1Q19Q1Uf0O1Q5mO2O3Q13Q5nO1O2Q1TQ1KQ10Q1UQ1]Q1`Q1afcQ1;Q1=O1O2O1S5ofhf1O3S5pO1Q19Q1Uf1O1Q2NfhQ5oO2O2O3Q13Q5pO1Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17fhO1Q1QO2S5qfkO2Q1ZQ1[Q5qQ1MQ1\Q1LQ1_Q5HO1S5rQ1IO2Q1]Q5Hfif2O3S5sQ1jQ1aQ5GQ1mQ5HO1O2Q5rQ5sO3n0100000020000O2S5tO1Q1oQ5tO1n0100000020101f0f0n0112000021012110121O1S5uO1Q19Q1UQ14fhO1O1Q19Q19Q19Q2NfjQ19Q19Q1ffcO1Q1hO2Q1;Q1=O1O2O2Q1eQ1ffcO1O1O2Q2NfiQ5HO2O2Q5rO2O2O3Q13Q5uO1O2f0Q1KQ10Q1UQ1]Q5Jfjf3O3O1Q19Q1Uf3O1Q5gO2O3Q13Q1]Q5hfkf4O3O1Q1]Q5iflf5O3Q1\Q1HQ1_Q1`Q1afhQ1;Q1=O1O2S5vO1S5wO1S5xQ1IO2Q1JQ1KQ10Q5xQ1IO3Q1LQ5xQ1IO2S5yO2Q1LQ1_Q5kO1S5zQ1IO2S5{Q1MQ1JQ1KQ10Q1_Q1`Q1afjQ1;Q1=O1O2S5|O1S5}O1S5~Q1IO3Q1TQ1KQ10Q1UQ1MQ1\f1f4Q1jQ1aQ1aflQ1;Q1=O1O2S60Q1mQ1`Q60O1S61O1O2S62Q1_Q61O1S63f4O3S64n0100000020000S65O1Q19Q1Uf4O1Q63O2O3Q13Q65O1O2f1Q1KQ10Q1_Q1`Q1afkQ1;Q1=O1O2S66O1S67O1S68Q1IO3S69Q3MQ10Q1IQ5;Q2[Q5<Q13f4O1Q1vQ10ftQ19Q17fpO1Q1GO2O1S6:O2Q1KQ10fkQ6:O3S6;eS6<Q6;Q1vQ10Q19Q1:fuQ17fqO1O1Q1@O2Q1AQ1:fuQ19Q17fqO1Q1;Q1=O1O2O1Q1@O2Q1EO2O2S6=O2Q1KQ10fmQ6=O3S6>eS6?Q6>Q1TQ2KQ1IQ1`Q1afnQ1;Q1=O1O2S6@O1S6AO2S6BQ3vQ6AQ4KO2S6CQ5FfKQ2KQ1IQ1`Q1afpQ1;Q1=O1O2O1O2S6DQ3vQ1`Q1afqQ1;Q1=O1O2O1Q4KO2S6EQ1TQ2KQ1IQ1ffqO1O2S6FQ3vQ1ffqO1Q3wO2S6GQ5NfTQ2KQ1IQ1ffsO1O2S6HQ3vQ1fftO1Q3wO2S6IQ5RpB012FpB012Gf1f0O2n2001000000121000000pB012DpB012Ef1f0O2n2001000000121000000pB2129pB212:f5O4Q63f0O6i2L2E4pB012Lf0O1Q2bQ69O1Q5SQ62Q63f4f5Q6<Q6;Q6?Q6>Q1TQ6BQ6CQ1TQ2KQ1IQ1_Q1`Q1afoQ1;Q1=O1O2S6JO1S6KO1S6LO2Q2KQ6LQ2DO2O2fKQ6DQ6EQ1TQ6FQ6GQ1TQ2KQ1IQ1_Q1`Q1afsQ1;Q1=O1O2O1O1S6MO2Q2KQ6MQ2DO2O2fTQ6HQ6IQ5WQ5Xf0fwQ1_Q1`Q1afwQ1;Q1=O1O2O1O1fQfrfeO5pB2128pB012FpB012Gf1f0O2n2001000000121000000pB012DpB012Ef1f0O2n2001000000121000000pB2129pB212:Q1TQ2KQ1IQ63O2Q2KQ63Q2QO2O2eO5pB012Lf0O1n10212;12001021112J1112KpB212;pB2120Q1TQ1KQ10Q1UQ1MQ1\Q5yf0Q1jQ1aQ5vQ1mQ5wO1O2Q5xf0O3n0100000020000S6NO1Q19Q1Uf0O1Q5xO2O3Q13Q6NO1O2Q1TQ1KQ10Q1UQ1MQ1\Q5{f1Q1jQ1aQ5jQ1mQ5kO1O2Q5zf1O3n0100000020000S6OO1Q19Q1Uf1O1Q5zO2O3Q13Q6OO1Q1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17fnO1Q1QO2S6PfqO2Q1ZQ1[Q6PQ1MQ1\Q1LQ5~Q1IO2f2Q1jQ1aQ5|Q1mQ5}O1O2Q5~f2O3n0100000020000O2S6QO1Q1oQ6QO1n0100000020000f0f0n0112000021012110121O1S6RO1Q19Q1UQ14fnO1O1Q19Q19Q19Q2NfpQ19Q19Q1ffiO1Q1hO2Q1;Q1=O1O2O2Q1eQ1ffiO1O1O2Q2NfoQ5}O2O2Q5~O2O2O3Q13Q6RO1O2f0Q1KQ10Q1UQ1MQ1\Q1LQ68Q1IO2f3Q1jQ1aQ66Q1mQ67O1O2Q68f3O3n0100000020000O1Q19Q1Uf3O1Q68O2O3Q13Q1MQ1\Q1LQ63Q1IO2f4Q64n0100000020000O1Q1WQ19Q17fqO1Q1QO2ftO2Q1MQ1MQ1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1Vf0Q1ZQ1[Q19Q17fsO1Q1QO2Q1MQ1\Q1LQ6LQ1IO2f7Q1jQ1aQ6JQ1mQ6KO1O2Q6Lf7O3n0100000020000O2S6SO1Q1oQ6SO1n0100000020000f0f0n0112000021012110121O1S6TO1Q19Q1UQ14fsO1O1S6UQ19Q19Q19Q2NfuQ19Q19Q1ffnO1Q1hO2Q1;Q1=O1O2O2S6VQ1eQ1ffnO1O1S6WO2Q2NftQ6KO2S6XO2Q6LO2O2S6YO3Q13Q6TO1O2f0Q2[Q1KQ10Q1UQ1MQ1\Q1LQ1_Q6AO1S6ZQ1IO2f6Q1jQ1aQ6@Q1mQ6AO1O2Q6Zf6O3n0100000020000S6[O1S6\Q19Q1UQ14frO1O1S6]Q19Q19Q19Q2NftQ19Q19Q1ffmO1Q1hO2Q1;Q1=O1O2O2S6^Q1eQ1ffmO1O1S6_O2Q2NfsQ6AO2S6`O2Q6ZO2O2S6aO3Q13Q6[O1Q3MQ10Q19Q1Uf6O1Q6ZO2Q10Q1KQ10f0Q6YO3pB012CQ3MQ10Q19Q1Uf<O1Q6`O2Q10Q1KQ10Q19f0Q6LO2Q6YO3pB012CQ3MQ10Q19Q1UfBO1Q6_O2Q10Q1KQ10Q19Q19f0Q6XO2Q6LO2Q6YO3pB012CQ3MQ10Q19Q6]Q6^O2S6bQ10Q1KQ10Q19Q19Q19f0Q6WO2Q6XO2Q6LO2Q6YO3pB012CQ39Q3:Q3;Q10Q6UQ3;Q10Q6VQ3;Q10Q6WQ3;Q10Q6XQ3;Q10Q6LQ1{Q10O1O3O3O3O3O3Q1}Q10O1Q3<Q3=f0f1Q3@Q10Q3@Q10Q3@Q10Q3@Q10Q3?Q3>Q10Q1BQ1=O1O2S6cO3Q3>Q10Q1<Q1=O1O2S6dO3Q3>Q10Q1CO2S6eO3Q3>Q10Q1<Q1BQ1=O1O1O2S6fO3S6gQ3@Q10Q3?Q3@Q10Q3@Q10Q3@Q10Q6cQ6dO3Q6eO3Q6fO3O3S6hQ3CQ2HQ1KQ1MQ3GQ3HQ3IQ10Q1LQ3JQ10Q1IQ1;Q1=O1Q19Q3DQ1aQ3EQ1LQ3FQ3=f0Q6gO<Q3JQ10Q1IQ1;Q1=O1Q19Q3DQ1aQ3EQ1LQ3FQ3=f0Q6hO<O4pB212@Q2GO3dO7pB212ApB212BQ1KQ10Q19Q19Q19Q6bQ6_O2Q6`O2Q6ZO2Q6aO3eQ1UfBO1fDO6Q1Uf<O1f>O6Q1Uf6O1f8O6Q6\f2O6f1O4Q1TQ1KQ10Q1UQ14Q1[Q19Q17frO1Q1QO2Q6[O2O1S6iO1Q6aO3Q13Q6iO1O2eS6jQ6jn0112;01020101pB212;i2M2V4pB012Mi2N2Z4pB012Nf1f0O2n2101000010121000000i2O2S4pB212Oi2P2b3pB212Pi2Q2V3pB012Qi2R2Z3pB012Rf1f0O2n2001000010121000000pB212>i2S2b2pB212Si2T2V2pB012Ti2U2Z2pB012Uf1f0O2n2001000010121000000i2V2S2pB212Vi2W2b1pB212Wi2X2V1pB012Xi2Y2Z1pB012Yf1f0O2n2001000010121000000pB212>i2Z3HedpB212Zi2[3HelpB212[i2\2_HpB012\i2]3HdcpB012]f1f0O2n2011000010121000000i2^1dpB212^pB012\i2_2HcpB012_f1f0O2n2011000010121000000pB212>Q1aQ3{Q1QO2f0O6pB212EQ1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17fMO1Q1QO2S6kfPO2Q1ZQ1[Q6kQ1MQ1\Q1LQ1_Q1`Q1afIQ1;Q1=O1O2S6lO1S6mO1S6nQ1IO2Q1]Q6mfNQ1MQ1\Q1LQ1eQ1ffHO1O1S6oQ1IO2Q1]Q19Q19Q1ffHO1Q1hO2Q1;Q1=O1O2fOQ14fMO1O3S6pQ1jQ1afHQ1kQ1ffHO1O1O2Q6oQ6pO3n0100000020000O3S6qQ1jQ1aQ6lQ1mQ6mO1O2Q6nQ6qO3n0100000020101O2S6rO1Q1oQ6rO1n0100000020101f0f0n0112000021012110121O1S6sO1S6tQ19Q1UQ14fMO1O1S6uQ19Q19Q19Q2NfOQ19Q19Q1fQ3aO1S6vQ1hO2Q1;Q1=O1O2O2Q1eQ6vO1O2Q2NfNQ6mO2O2Q6nO2O2O3Q13Q6sO1S6wO2eQ1TQ1KQ10Q6tQ19Q6uQ1rfOfNQ1PQ3`fIO2O3O2O3Q6wO2ei2`3HwDpB012`i2a3HwLpB012af1f0O2n2001000010121000000pB2122pB212Ei2b3Hd1pB012bi2c3Hd0pB012cf1f0O2n2001000010121000000pB012Ei2d3Hl1pB012di2e3Hl0pB012ef1f0O2n2001000010121000000pB012Ef1f0O2n2001000010121000000pB0122pB0123pB012?f0O1n10212;12001021112J1112Kf5f4O2pB212;pB2120i2f2lcpB212fi2g4distpB212gQ1TQ1KQ10Q1UQ14Q1VQ12Q1MQ1VQ1WQ19Q17f3O1Q1QO2S6xf6O2Q1ZQ1[Q6xQ1MQ1\Q1LQ1FQ1IO2S6yQ1]f7Q19Q17f3O1Q1GO2O1S6zf5Q14f3O1O3Q1MQ1\Q1LQ1_Q1`Q1aQ1FQ1;Q1=O1O2S6{O1S6|O1S6}Q1IO2Q1]Q6|f4Q1MQ1\Q1LQ1eQ1fQ6zO1S6~O1S70Q1IO2Q1]Q19Q19Q6~Q1hO2Q1;Q1=O1O2f5Q14f3O1O3S71Q1jQ1aQ6zQ1kQ6~O1O2Q70Q71O3n0100000020001O3S72Q1jQ1aQ6{Q1mQ6|O1O2Q6}Q72O3n0100000020101n0100000020001O2S73O1Q1oQ73O1n0100000020101f0f0n0112000021012110121O1S74O1Q19Q1UQ14f3O1O1S75Q1rf5f4Q1MQ1NQ6yQ1OQ6zO1Q1PQ19Q6zQ1QO2Q1FO2n0100000020001O3O2S76O3Q13Q74O1O2eQ1TQ1KQ10Q1UQ14g01V1g01WMf7f6f5f4f3O5O1O1S77O1S78Q76O3Q13Q77O1S79O2eQ1TQ1KQ10Q78Q19Q75Q1rf5f4Q16f7Q17f3O1O2O3O2O3Q79O2epB0122pB0123i2h2HbpB012hi2i2stpB012ii2j2dtpB012ji2k2ltpB012ki2l7symnextpB012li2m3sympB012mo").
Qed.

Lemma cb_loop_len_tok : forall toks t sym symnext lt dt st0,
  bwv (c_bw st0) ->
  BufToks sym (c_sx st0) symnext (t :: toks) ->
  cEnc (t :: toks) ->
  Forall (tok_widths_ok lt dt) (t :: toks) ->
  exists st',
    cb_loop (S (length toks)) sym symnext lt dt st0 = Some st'
    /\ zbits (c_bw st') = zbits (c_bw st0) + toks_cost lt dt (t :: toks)
    /\ bwv (c_bw st').
Proof.
  induction toks as [|t2 toks IH];
    intros t sym symnext lt dt st0 Hb Hbuf He Hw;
    inversion He as [|? ? Ht Hr]; subst;
    inversion Hw as [|? ? Htw Hrw]; subst;
    pose proof (buftoks_extent _ _ _ _ Hbuf) as Hext;
    destruct (buftoks_cons_inv _ _ _ _ _ Hbuf) as [Etok Htail].
  - cbn [length] in Hext.
    assert (Hw0 : tok_widths_ok lt dt (tok_at sym (c_sx st0)))
      by (rewrite <- Etok; exact Htw).
    assert (He0 : tok_enc (tok_at sym (c_sx st0)))
      by (rewrite <- Etok; exact Ht).
    destruct (cb_step_len_tok sym symnext lt dt st0 Hb He0 Hw0) as [Hz Hv].
    exists (cb_out (cb_step sym symnext lt dt st0)).
    split; [apply cb_loop_one; lia|].
    split; [|exact Hv].
    rewrite Hz, <- Etok. cbn [toks_cost]. ring.
  - cbn [length] in Hext.
    assert (Hw0 : tok_widths_ok lt dt (tok_at sym (c_sx st0)))
      by (rewrite <- Etok; exact Htw).
    assert (He0 : tok_enc (tok_at sym (c_sx st0)))
      by (rewrite <- Etok; exact Ht).
    destruct (cb_step_len_tok sym symnext lt dt st0 Hb He0 Hw0) as [Hz Hv].
    assert (Hlt3 : c_sx st0 + 3 < symnext) by (cbn [length] in Hext; lia).
    destruct (IH t2 sym symnext lt dt
                 (cb_out (cb_step sym symnext lt dt st0)) Hv
                 ltac:(rewrite cb_step_sx; exact Htail) Hr Hrw)
      as [st' [Hloop [Hz' Hv']]].
    exists st'.
    split.
    { cbn [length].
      rewrite (cb_loop_step_cont _ sym symnext lt dt st0 Hlt3).
      exact Hloop. }
    split; [|exact Hv'].
    rewrite Hz', Hz, <- Etok. cbn [toks_cost]. ring.
Qed.

Theorem compress_block_len_tok : forall sym symnext lt dt b toks,
  bwv b ->
  BufToks sym 0 symnext toks ->
  cEnc toks ->
  Forall (tok_widths_ok lt dt) toks ->
  0 <= t_len lt END_BLOCK <= 15 ->
  zbits (compress_block sym symnext lt dt b)
    = zbits b + toks_cost lt dt toks + t_len lt END_BLOCK
  /\ bwv (compress_block sym symnext lt dt b).
Proof.
  intros sym symnext lt dt b toks Hb Hbuf He Hw Heob.
  assert (Heob' : 0 <= t_len lt END_BLOCK <= Buf_size)
    by (unfold Buf_size; lia).
  pose proof (buftoks_extent _ _ _ _ Hbuf) as Hext.
  unfold compress_block. cbv zeta.
  destruct toks as [|t toks].
  - cbn [length] in Hext.
    replace (Z.eqb symnext 0) with true by (symmetry; apply Z.eqb_eq; lia).
    cbv beta iota.
    destruct (zbits_send_code END_BLOCK lt b Hb Heob') as [Hz Hv].
    split; [rewrite Hz; cbn [toks_cost]; ring | exact Hv].
  - cbn [length] in Hext.
    replace (Z.eqb symnext 0) with false by (symmetry; apply Z.eqb_neq; lia).
    cbv beta iota.
    destruct (cb_loop_len_tok toks t sym symnext lt dt
                {| c_sx := 0; c_bw := b |} Hb Hbuf He Hw)
      as [st' [Hloop [Hz' Hv']]].
    rewrite (cb_loop_fuel_mono (S (length toks)) (Z.to_nat symnext + 1)
               sym symnext lt dt _ st' ltac:(lia) Hloop).
    cbv beta iota.
    destruct (zbits_send_code END_BLOCK lt (c_bw st') Hv' Heob') as [Hz Hv].
    split; [|exact Hv].
    rewrite Hz, Hz'. cbn [c_bw]. ring.
Qed.

(* ==========================================================================
   3.  The dispatcher's bit cost, arm by arm.
   ========================================================================== *)

(* ==========================================================================
   2b.  Token-cost nonnegativity from per-token widths (for monotonicity).
   ========================================================================== *)

Lemma tok_cost_nonneg_tok : forall lt dt t,
  tok_enc t -> tok_widths_ok lt dt t -> 0 <= tok_cost lt dt t.
Proof.
  intros lt dt t He Hw.
  destruct t as [b | len dist]; cbn [tok_cost tok_widths_ok] in *.
  - lia.
  - destruct He as [[Hl0 Hl1] [Hd0 Hd1]].
    unfold MIN_MATCH in Hl0. unfold MAX_MATCH in Hl1.
    destruct Hw as [HwL HwD].
    destruct (lcode_range (len - 3) ltac:(lia)) as [Hc _].
    destruct (DcodeRange_all (dist - 1) ltac:(lia)) as [Hdc _].
    pose proof (extra_lbits_range (length_code (len - 3)) Hc).
    pose proof (extra_dbits_range (d_code (dist - 1)) Hdc).
    lia.
Qed.

Lemma toks_cost_nonneg_tok : forall lt dt toks,
  cEnc toks -> Forall (tok_widths_ok lt dt) toks ->
  0 <= toks_cost lt dt toks.
Proof.
  intros lt dt toks He Hw.
  induction toks as [|t r IH]; cbn [toks_cost]; [lia|].
  inversion He as [|? ? Ht Hr]; subst.
  inversion Hw as [|? ? Htw Hrw]; subst.
  pose proof (tok_cost_nonneg_tok lt dt t Ht Htw).
  pose proof (IH Hr Hrw). lia.
Qed.

(* ==========================================================================
   3.  The init_block + windup tail (shared by every arm).
   ========================================================================== *)

Lemma g6_flush_tail : forall s4 last budget b0,
  last = 0 \/ last = 1 ->
  bwv (ts_bw s4) ->
  0 <= budget ->
  zbits b0 <= zbits (ts_bw s4) ->
  ceil8 (zbits (ts_bw s4)) <= ceil8 (zbits b0) + budget ->
  zbits b0 <= zbits (ts_bw (if Z.eqb last 0 then init_block s4
                            else set_bw (bw_windup (ts_bw (init_block s4)))
                                   (init_block s4)))
  /\ ceil8 (zbits (ts_bw (if Z.eqb last 0 then init_block s4
                          else set_bw (bw_windup (ts_bw (init_block s4)))
                                 (init_block s4))))
     <= ceil8 (zbits b0) + budget
  /\ bwv (ts_bw (if Z.eqb last 0 then init_block s4
                 else set_bw (bw_windup (ts_bw (init_block s4)))
                        (init_block s4)))
  /\ (last = 1 -> bw_valid (ts_bw (if Z.eqb last 0 then init_block s4
                                   else set_bw (bw_windup (ts_bw (init_block s4)))
                                          (init_block s4))) = 0).
Proof.
  intros s4 last budget b0 Hl Hbwv Hbud Hmono Hstep.
  assert (Einit : ts_bw (init_block s4) = ts_bw s4) by reflexivity.
  pose proof (ceil8_ge (zbits b0)) as Hge0.
  pose proof (ceil8_ge (zbits (ts_bw s4))) as Hge4.
  destruct Hl; subst last; cbn [Z.eqb]; cbv iota.
  - (* last = 0 *)
    rewrite Einit.
    split; [exact Hmono|].
    split; [exact Hstep|].
    split; [exact Hbwv|].
    intro Hc; discriminate Hc.
  - (* last = 1: windup pads to the byte ceiling *)
    cbn [ts_bw set_bw]. rewrite Einit.
    destruct (zbits_windup (ts_bw s4) Hbwv) as (Hwz & Hwv & Hwbwv & _).
    split.
    { rewrite Hwz. lia. }
    split.
    { rewrite Hwz.
      rewrite (ceil8_aligned (ceil8 (zbits (ts_bw s4))) (ceil8_mod _)).
      exact Hstep. }
    split; [exact Hwbwv|].
    intros _. exact Hwv.
Qed.

(* ==========================================================================
   4.  Per-block budget, stored option available.
   ========================================================================== *)

Theorem tr_flush_block_len : forall ts toks dat stored_len last level dtype,
  bwv (ts_bw ts) ->
  last = 0 \/ last = 1 ->
  0 < level ->
  BufToks (ts_symbuf ts) 0 (ts_symnext ts) toks ->
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  ts_optlen ts = 0 ->
  ts_statlen ts = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees ts TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  zlen dat = stored_len ->
  0 <= stored_len ->
  let ts' := snd (tr_flush_block (Some dat) stored_len last level 0 dtype ts) in
  zbits (ts_bw ts) <= zbits (ts_bw ts')
  /\ ceil8 (zbits (ts_bw ts'))
     <= ceil8 (zbits (ts_bw ts)) + 8 * stored_len + 40
  /\ bwv (ts_bw ts')
  /\ (last = 1 -> bw_valid (ts_bw ts') = 0).
Proof.
  intros ts toks dat stored_len last level dtype
         Hbwv Hl Hlevel Hbuf Henc Hntoks Hol0 Hsl0 Hbl0 HFI HblZ HnnL HnnD
         Hdat Hsl0'.
  destruct (dispatch_counters ts toks Hol0 Hsl0 Hbl0 HFI Henc Hntoks HblZ
              HnnL HnnD)
    as (OL & SL & EOL & ESL & HOLr & HSLr & Hmbir & HmcLr & HmcDr
        & HgL & HgD & Hlen15L & Hlen15D & HnnL' & HnnD' & HLenBL
        & Hwtok & HeobW & HDYN & HSTA & _).
  pose proof (zbits_nonneg (ts_bw ts)) as Hzn.
  unfold tr_flush_block. cbv zeta.
  rewrite (proj2 (Z.ltb_lt 0 level) Hlevel).
  cbv iota.
  destruct (build_bl_tree (build_tree TK_D (build_tree TK_L ts)))
    as [mbi s2p] eqn:EP.
  cbn [fst snd].
  cbn [fst snd] in EOL, ESL, Hmbir, HmcLr, HmcDr, HgL, HgD, Hlen15L,
    Hlen15D, HnnL', HnnD', HLenBL, Hwtok, HeobW, HDYN, HSTA.
  assert (HF : TFrame s2p ts).
  { assert (Es2 : s2p = snd (build_bl_tree (build_tree TK_D
                              (build_tree TK_L ts))))
      by (rewrite EP; reflexivity).
    rewrite Es2.
    eapply tframe_trans; [apply build_bl_tree_frame|].
    eapply tframe_trans; apply build_tree_frame. }
  destruct HF as (Fsb & Fsn & Fbw & Fm).
  assert (Estatlenb : u64 (ts_statlen s2p + 3 + 7) / 8 = (SL + 10) / 8).
  { rewrite ESL. f_equal. unfold u64. rewrite Z.mod_small by lia. ring. }
  assert (Eoptlenb : u64 (ts_optlen s2p + 3 + 7) / 8 = (OL + 10) / 8).
  { rewrite EOL. f_equal. unfold u64. rewrite Z.mod_small by lia. ring. }
  assert (HSLd : 8 * ((SL + 10) / 8) <= SL + 10).
  { pose proof (Z.mul_div_le (SL + 10) 8 ltac:(lia)). lia. }
  assert (HOLd : 8 * ((OL + 10) / 8) <= OL + 10).
  { pose proof (Z.mul_div_le (OL + 10) 8 ltac:(lia)). lia. }
  assert (HSLge : SL + 3 <= 8 * ((SL + 10) / 8)).
  { pose proof (Z.mod_pos_bound (SL + 10) 8 ltac:(lia)).
    pose proof (Z.div_mod (SL + 10) 8 ltac:(lia)). lia. }
  assert (HOLge : OL + 3 <= 8 * ((OL + 10) / 8)).
  { pose proof (Z.mod_pos_bound (OL + 10) 8 ltac:(lia)).
    pose proof (Z.div_mod (OL + 10) 8 ltac:(lia)). lia. }
  (* the huffman-body bit costs *)
  assert (HstaticBody :
      zbits (ts_bw ts)
        <= zbits (compress_block (ts_symbuf s2p) (ts_symnext s2p)
                    static_ltree static_dtree
                    (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3
                       (ts_bw s2p)))
      /\ zbits (compress_block (ts_symbuf s2p) (ts_symnext s2p)
               static_ltree static_dtree
               (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3 (ts_bw s2p)))
         <= zbits (ts_bw ts) + 3 + SL
      /\ bwv (compress_block (ts_symbuf s2p) (ts_symnext s2p)
                static_ltree static_dtree
                (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3
                   (ts_bw s2p)))).
  { rewrite Fbw, Fsb, Fsn.
    destruct (zbits_send_bits (Z.shiftl STATIC_TREES 1 + last) 3 (ts_bw ts)
                Hbwv ltac:(unfold Buf_size; lia)) as [Z0 V0].
    destruct (compress_block_len (ts_symbuf ts) (ts_symnext ts)
                static_ltree static_dtree
                (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3 (ts_bw ts))
                toks V0 Hbuf Henc static_ltree_LenB static_dtree_LenB)
      as [Z1 V1].
    pose proof (toks_cost_nonneg static_ltree static_dtree toks
                  static_ltree_LenB static_dtree_LenB Henc) as Htcnn.
    pose proof (static_ltree_LenB 256 ltac:(lia)) as Heobnn.
    split; [|split; [|exact V1]]; rewrite Z1, Z0; unfold END_BLOCK in *; lia. }
  assert (HdynBody :
      zbits (ts_bw ts) <= zbits (dyn_bw last mbi s2p)
      /\ zbits (dyn_bw last mbi s2p) <= zbits (ts_bw ts) + 3 + OL + 6
      /\ bwv (dyn_bw last mbi s2p)).
  { unfold dyn_bw.
    destruct (zbits_send_bits (Z.shiftl DYN_TREES 1 + last) 3 (ts_bw s2p)
                ltac:(rewrite Fbw; exact Hbwv)
                ltac:(unfold Buf_size; lia)) as [Z0 V0].
    set (b0 := bw_send_bits (Z.shiftl DYN_TREES 1 + last) 3 (ts_bw s2p)) in *.
    assert (V0' : bwv (ts_bw (set_bw b0 s2p)))
      by (rewrite ts_bw_set_bw; exact V0).
    destruct (send_all_trees_len (ts_maxcode s2p TK_L + 1)
                (ts_maxcode s2p TK_D + 1) (mbi + 1) (set_bw b0 s2p) V0')
      as [Z2 V2].
    { cbn [ts_maxcode set_bw].
      replace (ts_maxcode s2p TK_L + 1 - 1) with (ts_maxcode s2p TK_L)
        by ring. lia. }
    { cbn [ts_maxcode set_bw].
      replace (ts_maxcode s2p TK_D + 1 - 1) with (ts_maxcode s2p TK_D)
        by ring. lia. }
    { lia. }
    { cbn [ts_maxcode ts_trees set_bw].
      replace (ts_maxcode s2p TK_L + 1 - 1) with (ts_maxcode s2p TK_L)
        by ring. exact HgL. }
    { cbn [ts_maxcode ts_trees set_bw].
      replace (ts_maxcode s2p TK_D + 1 - 1) with (ts_maxcode s2p TK_D)
        by ring. exact HgD. }
    { cbn [ts_maxcode ts_trees set_bw].
      intros i Hi.
      replace (ts_maxcode s2p TK_L + 1 - 1) with (ts_maxcode s2p TK_L) in Hi
        by ring.
      apply Hlen15L. exact Hi. }
    { cbn [ts_maxcode ts_trees set_bw].
      intros i Hi.
      replace (ts_maxcode s2p TK_D + 1 - 1) with (ts_maxcode s2p TK_D) in Hi
        by ring.
      apply Hlen15D. exact Hi. }
    { cbn [ts_trees set_bw]. exact HnnL'. }
    { cbn [ts_trees set_bw]. exact HnnD'. }
    { cbn [ts_trees set_bw]. exact HLenBL. }
    set (b3 := send_all_trees (ts_maxcode s2p TK_L + 1)
                 (ts_maxcode s2p TK_D + 1) (mbi + 1) (set_bw b0 s2p)) in *.
    assert (V2' : bwv b3) by (unfold b3; exact V2).
    destruct (compress_block_len_tok (ts_symbuf s2p) (ts_symnext s2p)
                (ts_trees s2p TK_L) (ts_trees s2p TK_D) b3 toks
                V2' ltac:(rewrite Fsb, Fsn; exact Hbuf) Henc Hwtok HeobW)
      as [Z1 V1].
    (* nonneg pieces for the monotonicity clause *)
    pose proof (toks_cost_nonneg_tok (ts_trees s2p TK_L) (ts_trees s2p TK_D)
                  toks Henc Hwtok) as Htcnn.
    assert (HBLnnL : 0 <= wsum (fun sy =>
              hid_zcount sy (items_syms (send_tree_items (ts_trees s2p TK_L)
                               (ts_maxcode s2p TK_L)))
              * (t_len (ts_trees s2p TK_BL) sy + extra_blbits sy)) 0 19).
    { apply wsum_nonneg. intros sy Hsy.
      assert (Hsy' : 0 <= sy < 19) by lia.
      pose proof (hid_nonneg sy (items_syms (send_tree_items
                    (ts_trees s2p TK_L) (ts_maxcode s2p TK_L)))).
      pose proof (HLenBL sy Hsy'). pose proof (extra_blbits_range sy Hsy').
      apply Z.mul_nonneg_nonneg; lia. }
    assert (HBLnnD : 0 <= wsum (fun sy =>
              hid_zcount sy (items_syms (send_tree_items (ts_trees s2p TK_D)
                               (ts_maxcode s2p TK_D)))
              * (t_len (ts_trees s2p TK_BL) sy + extra_blbits sy)) 0 19).
    { apply wsum_nonneg. intros sy Hsy.
      assert (Hsy' : 0 <= sy < 19) by lia.
      pose proof (hid_nonneg sy (items_syms (send_tree_items
                    (ts_trees s2p TK_D) (ts_maxcode s2p TK_D)))).
      pose proof (HLenBL sy Hsy'). pose proof (extra_blbits_range sy Hsy').
      apply Z.mul_nonneg_nonneg; lia. }
    split; [|split; [|exact V1]];
      rewrite Z1, Z2, ts_bw_set_bw, Z0, Fbw;
      cbn [ts_trees ts_maxcode set_bw];
      replace (ts_maxcode s2p TK_L + 1 - 1) with (ts_maxcode s2p TK_L) by ring;
      replace (ts_maxcode s2p TK_D + 1 - 1) with (ts_maxcode s2p TK_D) by ring;
      lia. }
  (* --- the guard, and the two possible arm bodies --- *)
  rewrite Estatlenb, Eoptlenb.
  replace (Z.eqb 0 Z_FIXED) with false by reflexivity.
  rewrite !orb_false_r.
  set (SLB := (SL + 10) / 8) in *.
  set (OLB := (OL + 10) / 8) in *.
  set (optlenb := if Z.leb SLB OLB then SLB else OLB) in *.
  assert (HSLdB : 8 * SLB <= SL + 10) by (unfold SLB; lia).
  assert (HOLdB : 8 * OLB <= OL + 10) by (unfold OLB; lia).
  assert (HSLgeB : SL + 3 <= 8 * SLB) by (unfold SLB; lia).
  assert (HOLgeB : OL + 3 <= 8 * OLB) by (unfold OLB; lia).
  destruct (Z.leb_spec (stored_len + 4) optlenb) as [Hg|Hg].
  - (* STORED arm chosen *)
    cbv iota.
    destruct (tr_stored_block_fits dat stored_len last s2p
                ltac:(rewrite Fbw; exact Hbwv) ltac:(symmetry; exact Hdat))
      as (Hal & Hstep & Hmono).
    set (s4 := tr_stored_block dat stored_len last s2p) in *.
    destruct (tr_stored_block_len dat stored_len last s2p
                ltac:(rewrite Fbw; exact Hbwv)) as (_ & Hval & Hwf).
    fold s4 in Hval, Hwf.
    rewrite Fbw in Hstep, Hmono.
    destruct (g6_flush_tail s4 last (8 * stored_len + 40) (ts_bw ts) Hl Hwf
                ltac:(lia) Hmono
                ltac:(rewrite Hal; lia)) as (T1 & T2 & T3 & T4).
    split; [exact T1|]. split; [lia|]. split; [exact T3 | exact T4].
  - (* huffman arm chosen: the stored guard FAILED, so optlenb <= stored_len + 3 *)
    cbv iota.
    assert (Hoptb : optlenb <= stored_len + 3) by lia.
    destruct (Z.eqb_spec SLB optlenb) as [Estat|Edyn].
    + (* STATIC arm *)
      cbn [ts_bw set_bw].
      destruct HstaticBody as (HsMono & HsB & HsV).
      set (b4 := compress_block (ts_symbuf s2p) (ts_symnext s2p)
                   static_ltree static_dtree
                   (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3
                      (ts_bw s2p))) in *.
      assert (Hstatb : SL <= 8 * stored_len + 21).
      { assert (SLB <= stored_len + 3) by lia. lia. }
      assert (Hmono4 : zbits (ts_bw ts) <= zbits (ts_bw (set_bw b4 s2p)))
        by (cbn [ts_bw set_bw]; exact HsMono).
      assert (Hstep4 : ceil8 (zbits (ts_bw (set_bw b4 s2p)))
                       <= ceil8 (zbits (ts_bw ts)) + (8 * stored_len + 40)).
      { cbn [ts_bw set_bw].
        eapply Z.le_trans; [apply ceil8_mono; exact HsB|].
        replace (zbits (ts_bw ts) + 3 + SL)
          with (zbits (ts_bw ts) + (3 + SL)) by ring.
        eapply Z.le_trans; [apply ceil8_add_le; lia|].
        assert (Hc : ceil8 (3 + SL) <= 3 + SL + 7)
          by (pose proof (ceil8_lt (3 + SL)); lia).
        lia. }
      destruct (g6_flush_tail (set_bw b4 s2p) last (8 * stored_len + 40)
                  (ts_bw ts) Hl ltac:(cbn [ts_bw set_bw]; exact HsV)
                  ltac:(lia) Hmono4 Hstep4) as (T1 & T2 & T3 & T4).
      split; [exact T1|]. split; [lia|]. split; [exact T3 | exact T4].
    + (* DYNAMIC arm *)
      cbn [ts_bw set_bw].
      destruct HdynBody as (HdMono & HdB & HdV).
      assert (Hdynb : OL <= 8 * stored_len + 21).
      { assert (Hob : optlenb = OLB).
        { unfold optlenb in *.
          destruct (Z.leb_spec SLB OLB) as [Hle|Hgt].
          - exfalso. apply Edyn. reflexivity.
          - reflexivity. }
        rewrite Hob in Hoptb. lia. }
      change (compress_block (ts_symbuf s2p) (ts_symnext s2p)
                (ts_trees s2p TK_L) (ts_trees s2p TK_D)
                (send_all_trees (ts_maxcode s2p TK_L + 1)
                   (ts_maxcode s2p TK_D + 1) (mbi + 1)
                   (set_bw (bw_send_bits (Z.shiftl DYN_TREES 1 + last) 3
                      (ts_bw s2p)) s2p)))
        with (dyn_bw last mbi s2p).
      assert (Hmono4 : zbits (ts_bw ts)
                       <= zbits (ts_bw (set_bw (dyn_bw last mbi s2p) s2p)))
        by (cbn [ts_bw set_bw]; exact HdMono).
      assert (Hstep4 : ceil8 (zbits (ts_bw (set_bw (dyn_bw last mbi s2p) s2p)))
                       <= ceil8 (zbits (ts_bw ts)) + (8 * stored_len + 40)).
      { cbn [ts_bw set_bw].
        eapply Z.le_trans; [apply ceil8_mono; exact HdB|].
        replace (zbits (ts_bw ts) + 3 + OL + 6)
          with (zbits (ts_bw ts) + (3 + OL + 6)) by ring.
        eapply Z.le_trans; [apply ceil8_add_le; lia|].
        assert (Hc : ceil8 (3 + OL + 6) <= 3 + OL + 6 + 7)
          by (pose proof (ceil8_lt (3 + OL + 6)); lia).
        lia. }
      destruct (g6_flush_tail (set_bw (dyn_bw last mbi s2p) s2p) last
                  (8 * stored_len + 40) (ts_bw ts) Hl
                  ltac:(cbn [ts_bw set_bw]; exact HdV)
                  ltac:(lia) Hmono4 Hstep4) as (T1 & T2 & T3 & T4).
      split; [exact T1|]. split; [lia|]. split; [exact T3 | exact T4].
Qed.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Print Assumptions compress_block_len_tok.
Print Assumptions tr_flush_block_len.
Unset Printing All.
