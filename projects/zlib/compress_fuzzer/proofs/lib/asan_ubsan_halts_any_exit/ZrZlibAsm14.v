(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits BwStream ZBitsIn Huff DeflateSpec
  InflateFast Inflate Deflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZRepro ZReproQ6A ZReproL0C ZReproL0E ZReproQ6I Q6AsmSupport
  Q6ZlibEntry Q6ZlibTail Q6DecSplit Q6HuffResidue ZReproQ6W.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require W2Stream.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZrZlibAsm.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import Q6AsmSupport14 Q6HuffResidue14 Q6ZlibEntry14 Q6ZlibTail14 Spec.PngModel.Inflate14 Spec.PngModel.Inflate14Iter ZRepro14 ZReproQ6W14.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZrZlibAsm14 () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6InfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6h_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5s_hdrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_stK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode01C47Corelib4Init5Logic3notI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6h_wrapK47Corelib7Numbers7BinNums1Z01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14:inf_step14K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep01C47Corelib4Init5Logic6eq_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14:inf_HEAD14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_FLAGSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_TIMEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6inf_OSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_EXLENC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_EXTRAC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_NAMEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate;inf_COMMENTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_HCRCC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_DICTIDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DICTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_TYPEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_TYPEDOC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_STOREDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_COPY_C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_COPYC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14;inf_TABLE14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14=inf_LENLENS14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14>inf_CODELENS14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14:inf_LEN_14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate149inf_LEN14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_LENEXTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DISTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate;inf_DISTEXTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_MATCHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_LITC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_CHECKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_LENGTHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DONEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_BADC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_MEMC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_SYNCC47Corelib4Init5Logic6eq_symI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5qmodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0=I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate2NB00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6inf_nbK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_brC47Corelib4Init9Datatypes4andbC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z4landC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_holdK47Corelib7Numbers7BinNums8positive01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7qset_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7qset_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9set_checkI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6IState00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7w_wbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5s_winC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9set_wbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Checksum7crc32_zK47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4list01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7h_checkK47Corelib4Init9Datatypes4list02C56Stdlib6ZArith6BinInt1Z6shiftrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn;br_initbitsK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode02C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6shiftlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn:br_bits_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4qbadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel;InflateFast@MSG_HEADER_CHECKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base:Z_DEFLATEDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel;InflateFastBMSG_UNKNOWN_METHODC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn;br_dropbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel;InflateFast?MSG_WINDOW_SIZEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6qcheckC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9set_flagsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8set_dmaxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Checksum9adler32_zK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0<K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0:K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5q_retI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn2BR00C47Corelib4Init5Logic7f_equalK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8set_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate3q_zC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_obC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5q_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Checksum:crc32_z_atK47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6qset_zC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8zset_msgK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0NI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_ind".

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Plumbing.
   ========================================================================== *)


(** [br_wf] of a zrq reader at any in-range position. *)

(** A HEAD step of a wrapped (wrap <> 0) stream preserves [q_ret]: every
    [InfCont] arm of [inf_HEAD] is a setter tower over [q]. *)
Lemma zl_head_ret14 : forall c q q',
  h_mode (s_hdr (q_st q)) = M_HEAD ->
  h_wrap (s_hdr (q_st q)) <> 0 ->
  inf_step14 c q = InfCont q' ->
  q_ret q' = q_ret q.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZrZlibAsm14 ()) [] "p%1p%2p%3p'2g0000g001US10Q10g0039S11g003SS12g0056S13g006YS14g008;S15f1O1O1O1g009\S16O3g00;?S17Q11g00;XS18g00<6S19Q14Q15f2O1O1O1g00=YS1:O3O1Q11g00>7S1;g00?]f4f3O2g00AFS1<f2O1O3g00BlS1=Q12Q13Q14Q15f4O1O1O1Q12Q11Q1;Q12Q1;f0g00CHS1>f6f5O2g00E1f5O1g00FWf5O1g00H<f5O1g00I_f5O1g00KEf5O1g00Lkf5O1g00NPf5O1g00P8f5O1g00Q]f6f5O2g00SDf6f5O2g00Tif6f5O2g00VNS1?f6f5O2g00X5f6f5O2g00Y\f5O1g00[Bf5O1g00\gf6f5O2g00^Qf6f5O2g00`=f6f5O2g00ajf5O1g00cSf5O1g00e;f5O1g00fbf5O1g00hGf5O1g00iof5O1g00kUf5O1g00m9f5O1g00n_f5O1g010Ff5O1g011kf5O1g013Of5O1g0153f5O1i201xn01120000P0000000000000000000000000000000000000000000000000000000000000000Q1<f4O1O3i211mpB0121f0Q16f2O6Q11Q1;Q1>f5f4O2Q1<f3O1O3g016Xg0174S1@g017TS1AQ19Q14Q15f5O1O1O1Q1:O2S1Bg0181S1CQ18Q18g018QQ11Q1@Q1Af1f0O2Q1CO3Q17Q11Q18f2f1O3O1S1DpB1000Q17Q11Q18f1f0O3O1Q11Q1@Q1Af2f1O2Q1CO3pB1000S1EQ1DQ11Q1@Q1Af3f2O2Q1CO3pB1000g018lf1f0O2f0n2001000000120000000i221ypB0122pB0120Q18Q18Q1EpB1122pB1120f0Q19Q14Q15f6O1O1O1S1FQ1:f3O3i232H0pB2123O4Q11Q1@Q1CQ1BO3g019MQ1@Q1AQ1FQ1:O2Q1@Q11Q1;Q1@Q1;f0Q1?f8g019kS1Gf7g01;MO2O2g01=0S1HQ1;g01>QS1Ig01@4S1Jg01@RS1KQ1KQ1KQ1Kg01A7S1LO1O1S1MO1S1NO1S1OO1S1Pg01A\S1Qf7O1O2S1RQ1@Q1;g01C=S1Sg01C[S1TQ1Ag01D9S1UQ19Q14Q15f8O1O1O1S1VQ1JQ1KQ1LO1O1S1WO2Q1:O2O1Q1Ag01DWS1Xf0O1Q1Jg01F;S1YQ1YQ1YQ1YQ1YQ1KQ1KQ1KQ1YQ1YQ1KQ1YQ1NO1O1O1O1O1O1O1O1O1O1O1O1O1S1ZO2S1[O2Q1<Q1Gg01F`S1\g01HDS1]f8g01IhS1^Q1^Q1@g01KNS1_Q1Ag01M3S1`g01NWS1aQ15f8O1O1O1S1bQ1:O2S1cg01P9S1dQ15f8O1Q1JQ1YQ1YQ1YQ1LO1O1O1S1eO1S1fO2Q15f8O1n0100000020000g01Q_S1gQ1:g01SDS1hQ1:g01SdS1iQ18O1O4S1jO2S1kQ1gg01TDS1lQ14Q1kO1O1Q1CQ1:g01UhS1mQ18Q1UQ1Xf0O1Q1JQ1YQ1YQ1YQ1YQ1eO1S1nO1O1O1O1S1oO2Q1mQ18Q1Ug01VHS1pQ1Xf0O1Q1JQ1NO1S1qO2S1rQ1oO2Q1iQ18O1O3O3S1sO4O2O2g01VhS1tf0O1O2g01XPS1uO2O1Q1@Q1;g01Z3S1vQ1AQ1UQ1VQ1JQ1LO1O2Q1:O2Q1TQ1Ag01ZPS1wg01[0S1xg01[MS1yg01[mS1zQ1qf0O2Q1qO2Q1rO2Q1JQ1nO1S1{O2Q1:O2O1S1|O2Q1<g01]TS1}Q1\f8f0O2S1~g01_5S20O2O1Q1@Q1;Q1TQ1AQ1zQ1JQ1MO1S21f0O2g01`fS22O2O1S23Q1<Q1}Q1~g01bJS24O2O1Q1@Q1;Q1vg01d=S25Q1fQ1xQ1zQ21g01dZS26Q21f0O2S27O2Q1qO2S28O2S29Q1SQ1TQ1cO1Q25Q1bQ28O2O2O2Q1<Q1}Q1\f8Q27O2g01fBS2:O2O1Q1<Q1\Q1Gg01h2S2;Q1]f8g01iUS2<g01k;S2=Q1@Q1_Q1cQ1dQ15f8O1Q28O2Q15f8O1n0100000020000Q1yQ1JQ1LO1Q28O2S2>O2Q1:O2O2g01l`Q1:Q1hQ1iQ18O1O3S2?O2Q1@Q12Q1AQ1UQ1XQ27O1Q1JQ1KQ1KQ1KQ1KQ1KQ1OO1O1O1O1O1O1S2@O2Q1:O2g01nGS2Ag01ojS2Bn0100000020000S2CO2Q1tQ27O1S2DO2O1n0100000020001n0100000020001n0100000020001n0100000020101g021MS2EQ1~O1i241bn0112000021112410124n0100000020001Q1<f6O1O3pB0124f1Q1Cf0O6Q11Q1;Q1HQ1;Q1IQ1PQ1Qf6O1O2Q1@Q1;Q1SQ1TQ1AQ1UQ19Q14Q15f7O1O1O1S2FQ1WO2Q1:O2O1Q1[O2Q1<Q1GQ1\Q1]f7Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f7O1O1O1S2GQ1:O2S2HQ1dQ15f7O1Q1fO2Q15f7O1n0100000020000Q1jO2S2IQ1gQ1lQ14Q2IO1O1Q1CQ1:Q1sO4O2O2Q1tf0O1O2Q1uO2O1Q1@Q1;Q1vQ1AQ1UQ2FQ1JQ1LO1O2Q1:O2Q1|O2Q1<Q1}Q1\f7f0O2S2JQ20O2O1Q1@Q1;Q23Q1<Q1}Q2JQ24O2O1Q1@Q1;Q1vQ29Q1SQ1TQ2HO1Q25Q2GQ28O2O2O2Q1<Q1}Q1\f7Q27O2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f7Q2<Q2=Q1@Q1_Q2HQ1dQ15f7O1Q28O2Q15f7O1n0100000020000Q2>O2Q1:O2O2Q2?O2Q2CO2Q2DO2O1n0100000020001n0100000020001n0100000020001n0100000020101Q2EQ2JO1n0112000021112410124Q1<f5O1O3Q1RQ1HQ1HQ11Q1;Q1HQ1;f0Q1@Q1;Q1SQ1TQ1AQ1UQ19Q14Q15f:O1O1O1S2KQ1WO2Q1:O2O1Q1[O2Q1<Q1GQ1\Q1]f:Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f:O1O1O1S2LQ1:O2S2MQ1dQ15f:O1Q1fO2Q15f:O1n0100000020000Q1jO2S2NQ1gQ1lQ14Q2NO1O1Q1CQ1:Q1sO4O2O2Q1tf0O1O2Q1uO2O1Q1@Q1;Q1vQ1AQ1UQ2KQ1JQ1LO1O2Q1:O2Q1|O2Q1<Q1}Q1\f:f0O2S2OQ20O2O1Q1@Q1;Q23Q1<Q1}Q2OQ24O2O1Q1@Q1;Q1vQ29Q1SQ1TQ2MO1Q25Q2LQ28O2O2O2Q1<Q1}Q1\f:Q27O2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f:Q2<Q2=Q1@Q1_Q2MQ1dQ15f:O1Q28O2Q15f:O1n0100000020000Q2>O2Q1:O2O2Q2?O2Q2CO2Q2DO2O1n0100000020001n0100000020001n0100000020001n0100000020101S2PQ2EQ2OO1S2Qn0112000021112410124Q1<f8O1O3Q11Q18g0233S2Rf9O1Q2Rf:O1O3i251HpB1125f0g024US2SQ11Q1;Q2PQ1<f9O1O3Q1SQ1TQ1AQ1UQ19Q14Q15f;O1O1O1Q1WO2Q1:O2O1Q1AQ1Xf1O1Q1ZO2O2Q1@Q1@Q11Q1;Q1@Q1;f0Q1<Q1GQ1\Q1]f=Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f=O1O1O1S2TQ1:O2S2UQ1dQ15f=O1Q1fO2Q15f=O1n0100000020000S2VQ1jO2S2WQ1gQ1lQ14Q2WO1O1Q1CQ1:Q1mQ18Q1UQ1Xf3O1Q1oO2Q1mQ18Q1UQ1pQ1Xf3O1Q1qO2S2XQ1oO2Q1iQ18O1O3O3S2YO4O2O2Q1tf3O1O2Q1uO2O1S2ZQ1@Q1;Q1vQ1AQ1UQ19Q14Q15f=O1O1O1Q1JQ1LO1O2Q1:O2Q1TQ1AQ1wQ1xQ1yQ1zQ1qf3O2Q1qO2Q2XO2Q1{O2Q1:O2O1O2S2[Q1<Q1}Q1\f=f3O2S2\Q20O2O1Q1@Q1;Q1TQ1AQ1zQ21f3O2Q22O2O1Q1<Q1}Q2\Q24O2O1Q1@Q1;Q1vQ25Q1fQ1xQ1zQ21Q26Q21f3O2S2]O2Q1qO2S2^O2Q1SQ1TQ2UO1Q25Q2TQ2^O2O2O2Q1<Q1}Q1\f=Q2]O2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f=Q2<Q2=Q1@Q1_Q2UQ1dQ15f=O1Q2^O2Q15f=O1n0100000020000Q1yQ1JQ1LO1Q2^O2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ2]O1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1tQ2]O1O2O1n0100000020001n0100000020001n0100000020001n0100000020101Q1<f<O1O3Q11Q18Q2Rf=O1Q2Rf>O1O3pB1125f0Q11Q1;Q1<Q1GQ1\Q1]f<Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f<O1O1O1S2_Q1:O2S2`Q1dQ15f<O1Q1fO2Q15f<O1n0100000020000Q1jO2S2aQ1gQ1lQ14Q2aO1O1Q1CQ1:Q1mQ18Q1UQ1Xf2O1Q1oO2Q1mQ18Q1UQ1pQ1Xf2O1Q1qO2S2bQ1oO2Q1iQ18O1O3O3O4O2O2Q1tf2O1O2Q1uO2O1Q1<f;O1O3g0266S2cQ1;Q10Q1;Q1;Q10f0f0g026SS2dg0287S2eQ15Q1\Q1]f?Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f?O1O1O1S2fQ1:O2S2gQ1dQ15f?O1Q1fO2Q15f?O1n0100000020000S2hQ1jO2S2iQ1gQ1lQ14Q2iO1O1Q1CQ1:Q1mQ18Q1UQ1Xf5O1Q1oO2Q1mQ18Q1UQ1pQ1Xf5O1Q1qO2Q1oO2Q1iQ18O1O3O3S2jO4O2O2Q1tf5O1O2S2kO1Q1uO2g029\S2lQ2kO1Q1QQ2kO1g02;<S2mQ2kO1g02<]S2nQ2kO1g02>>S2oQ2kO1Q2RQ2kO1O7S2pQ2dQ2eQ15Q1\Q1]f@Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f@O1O1O1S2qQ1:O2S2rQ1dQ15f@O1Q1fO2Q15f@O1n0100000020000Q1jO2S2sQ1gQ1lQ14Q2sO1O1Q1CQ1:Q1mQ18Q1UQ1Xf6O1Q1oO2Q1mQ18Q1UQ1pQ1Xf6O1Q1qO2Q1oO2Q1iQ18O1O3O3O4O2O2Q1tf6O1O2S2tO1Q1uO2Q2lQ2tO1Q1QQ2tO1Q2mQ2tO1Q2nQ2tO1Q2oQ2tO1Q2RQ2tO1O7Q2pQ2dQ2eQ15Q1\Q1]f>Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f>O1O1O1S2uQ1:O2S2vQ1dQ15f>O1Q1fO2Q15f>O1n0100000020000S2wQ1jO2S2xQ1gQ1lQ14Q2xO1O1Q1CQ1:Q1mQ18Q1UQ1Xf4O1Q1oO2Q1mQ18Q1UQ1pQ1Xf4O1Q1qO2Q1oO2Q1iQ18O1O3O3S2yO4O2O2Q1tf4O1O2S2zO1Q1uO2Q2lQ2zO1Q1QQ2zO1Q2mQ2zO1Q2nQ2zO1Q2oQ2zO1Q2RQ2zO1O7i261ii271qi281rn0112600051012711127211271281112101i291epB0129Q2ZQ1<f<O1f0O6Q11Q10Q1GQ1\Q1]f=Q1^Q1^Q2VQ1:O2g02?`S2{Q1:Q1:Q2YO3O2O2Q1tf3O1O2Q1uO2f<O3Q11Q10Q1GQ1\Q1]f>Q1^Q1^Q2wQ1:O2Q2{Q1:Q1:Q2yO3O2O2Q1tf4O1O2Q1uO2f=O3Q1=Q10Q1GQ1\Q1]f?Q1^Q1^Q2hQ1:O2Q2{Q1:Q1:Q2jO3O2O2Q1tf5O1O2Q1uO2Q10Q11Q18Q2Rf0O1Q2Rf@O1O3i2:2q'pB012:g02AHS2|Q18Q2Rf?O1O2f>f0O6pB0125f0O1pB2123pB0125Q11Q1;Q1@Q1;Q1vQ1AQ1UQ19Q14Q15f<O1O1O1Q1JQ1LO1O2Q1:O2Q1TQ1AQ1wQ1xQ1yQ1zQ1qf2O2Q1qO2Q2bO2Q1{O2Q1:O2O1O2Q1<Q1}Q1\f<f2O2S2}Q20O2O1Q1@Q1;Q1TQ1AQ1zQ21f2O2Q22O2O1Q1<Q1}Q2}Q24O2O1Q1@Q1;Q1vQ25Q1fQ1xQ1zQ21Q26Q21f2O2S2~O2Q1qO2S30O2Q1SQ1TQ2`O1Q25Q2_Q30O2O2O2Q1<Q1}Q1\f<Q2~O2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f<Q2<Q2=Q1@Q1_Q2`Q1dQ15f<O1Q30O2Q15f<O1n0100000020000Q1yQ1JQ1LO1Q30O2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ2~O1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1tQ2~O1O2O1n0100000020001n0100000020001n0100000020001Q1<f;O1O3Q2[Q1@Q1@Q11Q1;Q1@Q1;f0Q1<Q1}Q1\f?f5O2S31Q20O2S32O1S33Q1@Q1;Q1TQ1AQ1zQ21f5O2Q22O2O1S34Q1<Q1}Q31Q24O2O1Q1@Q1;Q1vQ25Q1fQ1xQ1zQ21Q26Q21f5O2S35O2Q1qO2S36O2Q1SQ1TQ2gO1Q25Q2fQ36O2O2O2Q1<Q1}Q1\f?Q35O2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f?Q2<Q2=Q1@Q1_Q2gQ1dQ15f?O1Q36O2Q15f?O1n0100000020000Q1yQ1JQ1LO1Q36O2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ35O1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1tQ35O1O2O1n0100000020001n0100000020001n0100000020001Q1<f>O1O3Q11Q18Q2Rf?O1Q2Rf@O1O3pB1125f0Q11Q1;Q1<Q1}Q1\f>f4O2S37Q20O2O1Q1<f=O1O3Q2cQ1;Q10Q1;Q1;Q10f0f0Q2dQ2eQ15g02AbS38Q1\fAf7O2S39g02CES3:Q2lQ39O1Q20O2O2S3;O1g02DjS3<O2Q2lQ3;O1Q1QQ3;O1Q2mQ3;O1Q2nQ3;O1Q2oQ3;O1Q2RQ3;O1O7S3=Q2dQ2eQ15Q38Q1\fBf8O2S3>Q3:Q2lQ3>O1S3?Q20O2O2S3@O1Q3<O2Q2lQ3@O1Q1QQ3@O1Q2mQ3@O1Q2nQ3@O1Q2oQ3@O1Q2RQ3@O1O7Q3=Q2dQ2eQ15Q38Q1\f@f6O2S3AQ3:Q2lQ3AO1Q20O2O2S3BO1Q3<O2Q2lQ3BO1Q1QQ3BO1Q2mQ3BO1Q2nQ3BO1Q2oQ3BO1Q2RQ3BO1O7n0112600051012711127211271281112101pB0129Q33Q1<f>O1f0O6Q11Q10Q32f>O3Q11Q10Q1}Q3AQ20O2f?O3Q1=Q10Q1}Q39Q20O2Q10Q11Q18Q2Rf0O1Q2RfBO1O3pB012:Q2|Q18Q2RfAO1O2f@f0O6pB0125f0O1pB2123pB0125Q11Q1;Q1@Q1;Q1TQ1AQ1zQ21f4O2Q22O2O1Q1<Q1}Q37Q24O2O1Q1@Q1;Q1vQ25Q1fQ1xQ1zQ21Q26Q21f4O2S3CO2Q1qO2S3DO2Q1SQ1TQ2vO1Q25Q2uQ3DO2O2O2Q1<Q1}Q1\f>Q3CO2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f>Q2<Q2=Q1@Q1_Q2vQ1dQ15f>O1Q3DO2Q15f>O1n0100000020000Q1yQ1JQ1LO1Q3DO2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ3CO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1tQ3CO1O2O1n0100000020001n0100000020001Q1<f=O1O3Q34Q1@Q1@Q11Q1;Q1@Q1;f0Q1<Q1}Q39Q24O2S3EO1S3FQ1@Q1;Q1vQ25Q1fQ1xQ1zQ21Q26Q21f7O2S3GO2Q1qO2S3HO2Q1SQ1TQ1AQ1`Q1aQ15fAO1O1O1S3IQ1:O2S3JO1Q25Q3IQ3HO2O2O2S3KQ1<Q1}Q1\fAQ3GO2Q2:O2O1Q1<Q1\Q1GQ2;Q1]fAQ2<Q2=Q1@Q1_Q3JQ1dQ15fAO1Q3HO2Q15fAO1n0100000020000Q1yQ1JQ1LO1Q3HO2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ3GO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1tQ3GO1O2O1n0100000020001n0100000020001Q1<f@O1O3Q11Q18Q2RfAO1Q2RfBO1O3pB1125f0Q11Q1;Q1<Q1}Q3AQ24O2O1Q1<f?O1O3Q2cQ1;Q10Q1;Q1;Q10f0f0Q2dQ2eQ15Q38Q1\fCf9O2S3LQ3:Q2lQ3LO1Q24O2O2S3MO1Q3<O2Q2lQ3MO1Q1QQ3MO1Q2mQ3MO1Q2nQ3MO1Q2oQ3MO1Q2RQ3MO1O7S3NQ2dQ2eQ15Q38Q1\fDf:O2S3OQ3:Q2lQ3OO1Q24O2O2S3PO1Q3<O2Q2lQ3PO1Q1QQ3PO1Q2mQ3PO1Q2nQ3PO1Q2oQ3PO1Q2RQ3PO1O7Q3NQ2dQ2eQ15Q38Q3>Q3:Q3?Q24O2O2S3QO1Q3<O2Q2lQ3QO1Q1QQ3QO1Q2mQ3QO1Q2nQ3QO1Q2oQ3QO1Q2RQ3QO1O7n0112600051012711127211271281112101pB0129Q3FQ1<f@O1f0O6Q11Q10Q3Ef@O3Q11Q10Q1}Q3>Q24O2fAO3Q1=Q10Q1}Q3LQ24O2Q10Q11Q18Q2Rf0O1Q2RfDO1O3pB012:Q2|Q18Q2RfCO1O2fBf0O6pB0125f0O1pB2123pB0125Q11Q1;Q1@Q1;Q1vQ25Q1fQ1xQ1zQ21Q26Q21f6O2S3RO2Q1qO2S3SO2Q1SQ1TQ2rO1Q25Q2qQ3SO2O2O2Q1<Q1}Q1\f@Q3RO2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f@Q2<Q2=Q1@Q1_Q2rQ1dQ15f@O1Q3SO2Q15f@O1n0100000020000Q1yQ1JQ1LO1Q3SO2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ3RO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1tQ3RO1O2O1n0100000020001Q1<f?O1O3Q3KQ1@Q1@Q11Q1;Q1@Q1;f0Q1<Q1}Q1\fCQ26Q21f9O2S3TO2Q2:O2S3UO1S3VQ1<Q1\Q1GQ2;Q1]fCQ2<Q2=Q1@Q1_Q1AQ1`Q1aQ15fCO1O1O1Q1:O2Q1dQ15fCO1Q1xQ1zQ21Q3TO2Q1qO2S3WO2Q15fCO1n0100000020000Q1yQ1JQ1LO1Q3WO2O2Q1:O2O2Q2?O2S3XQ1@Q12Q1AQ1UQ1XQ3TO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1tQ3TO1S3YO2O1S3Zn0100000020001Q1<fBO1O3Q11Q18Q2RfCO1Q2RfDO1O3pB1125f0Q11Q1;Q1<Q1}Q1\fBQ26Q21f8O2S3[O2Q2:O2O1Q1<fAO1O3Q2cQ1;Q10Q1;Q1;Q10f0f0Q2dQ2eQ15Q38Q1\fEQ26Q21f;O2S3\O2S3]Q3:Q2lQ3]O1Q2:O2O2S3^O1Q3<O2Q2lQ3^O1Q1QQ3^O1Q2mQ3^O1Q2nQ3^O1Q2oQ3^O1Q2RQ3^O1O7S3_Q2dQ2eQ15Q38Q1\fFQ26Q21f<O2S3`O2S3aQ3:Q2lQ3aO1Q2:O2O2S3bO1Q3<O2Q2lQ3bO1Q1QQ3bO1Q2mQ3bO1Q2nQ3bO1Q2oQ3bO1Q2RQ3bO1O7Q3_Q2dQ2eQ15Q38Q1\fDQ26Q21f:O2S3cO2S3dQ3:Q2lQ3dO1Q2:O2O2S3eO1Q3<O2Q2lQ3eO1Q1QQ3eO1Q2mQ3eO1Q2nQ3eO1Q2oQ3eO1Q2RQ3eO1O7n0112600051012711127211271281112101pB0129Q3VQ1<fBO1f0O6Q11Q10Q3UfBO3Q11Q10Q1}Q3dQ2:O2fCO3Q1=Q10Q1}Q3]Q2:O2Q10Q11Q18Q2Rf0O1Q2RfFO1O3pB012:S3fQ2|Q18Q2RfEO1O2S3gfDf0O6pB0125f0O1pB2123pB0125Q11Q1;Q1<Q1\Q1GQ2;Q1]fBQ2<Q2=Q1@Q1_Q1AQ1`Q1aQ15fBO1O1O1Q1:O2Q1dQ15fBO1Q1xQ1zQ21Q3[O2Q1qO2S3hO2Q15fBO1n0100000020000Q1yQ1JQ1LO1Q3hO2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ3[O1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1tQ3[O1O2O1Q1<fAO1O3Q2cQ1;Q10Q1;Q1;Q10f0f0Q2dQ15Q1GQ2;Q1]fEQ2<Q2=Q1@Q1_Q1AQ1`Q1aQ15fEO1O1O1Q1:O2Q1dQ15fEO1Q1xQ1zQ21Q3\O2Q1qO2S3iO2Q15fEO1n0100000020000Q1yQ1JQ1LO1Q3iO2O2Q1:O2O2Q2?O2S3jQ1@Q12Q1AQ1UQ1XQ3\O1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2S3kO1Q2lQ3kO1Q1tQ3\O1S3lQ2mQ3kO1Q2nQ3kO1Q2oQ3kO1Q2RQ3kO1O7S3mQ2dQ15Q1GQ2;Q1]fFQ2<Q2=Q1@Q1_Q1AQ1`Q1aQ15fFO1O1O1Q1:O2Q1dQ15fFO1Q1xQ1zQ21Q3`O2Q1qO2S3nO2Q15fFO1n0100000020000Q1yQ1JQ1LO1Q3nO2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ3`O1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2S3oO1Q2lQ3oO1Q1tQ3`O1Q2mQ3oO1Q2nQ3oO1Q2oQ3oO1Q2RQ3oO1O7Q3mQ2dQ15Q1GQ2;Q1]fDQ2<Q2=Q1@Q1_Q1AQ1`Q1aQ15fDO1O1O1Q1:O2Q1dQ15fDO1Q1xQ1zQ21Q3cO2Q1qO2S3pO2Q15fDO1n0100000020000Q1yQ1JQ1LO1Q3pO2O2Q1:O2O2Q2?O2S3qQ1@Q12Q1AQ1UQ1XQ3cO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2S3rO1Q2lQ3rO1Q1tQ3cO1S3sQ2mQ3rO1Q2nQ3rO1Q2oQ3rO1Q2RQ3rO1O7n0112600051012711127211271281112101pB0129Q3ZQ1<fBO1f0O6Q11Q10Q1\Q1GQ3XQ1@Q12Q1AQ1UQ1pQ1Xf9O1Q21O2Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q3YO2fBO3Q11Q10Q1\Q1GQ3qQ1@Q12Q1AQ1UQ1pQ1Xf:O1Q21O2Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q3sO2fCO3Q1=Q10Q1\Q1GQ3jQ1@Q12Q1AQ1UQ1pQ1Xf;O1Q21O2Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q3lO2Q3fQ3gfDf0O6pB0125f0O1pB2123pB0125n0112401020101f1O1i2;2b0pB212;pB0125n0112401020101f1O1pB212;pB0125n0112401020101f1O1pB212;pB0125n0112401020101f1O1pB212;pB0125pB0124f0O1Q2SQ11Q1;Q2QQ1<f9O1O3Q1=Q1;Q2EQ1\f;f1O2O1Q1;Q1;p-0f0g02FMS3tg02FjQ3tQ3tQ3tn0112600051012710127201271281012100pB0129g02GFQ1<f:O1f0O6Q3tg02GbQ11Q18Q2Rf;O1Q2Rf<O1O3f0O2pB2123pB0125pB0124f0O1i2<1nn0112<01021112410124f1O1pB212<pB2125pB2123pB2125pB0125i2=2HwpB012=i2>2HmpB012>pB012:pB0127i2?1cpB012?o").
Qed.

Section ZlibAsm.

(** GAP 1 — the walk with the flags clause (marked) added to the
    agreement arm of [zr_body_exit], plus the #10 exit exports (marked)
    appended last; legs re-plumbed at discharge time exactly as
    ZrRawAsm's footer does. *)
Hypothesis zr_body_walk_flags : forall c q,
  zr_cflush_ok c ->
  zr_body_entry q ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  (exists k q' out,
     inf_iter14 k c q = Some q'
     /\ dec_stream_from (br_stream (q_br q))
          (ob_slice (q_ob q) 0 (o_put (q_ob q)))
        = Some (out, br_stream (q_br q'))
     /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = out
     /\ br_wf (q_br q')
     /\ 0 <= o_put (q_ob q')
     /\ 0 <= o_left (q_ob q')
     /\ o_put (q_ob q') + o_left (q_ob q')
        = o_put (q_ob q) + o_left (q_ob q)
     /\ h_mode (s_hdr (q_st q')) = M_TYPE
     /\ h_last (s_hdr (q_st q')) <> 0
     /\ q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))  (* THE GAP *)
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ W2Stream.br_haligned (q_br q')                        (* #10 *)
     /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290)  (* #10 *)
  \/ (exists k q', inf_iter14 k c q = Some q'
        /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists n s, inf_loop14 n c q = Some s
        /\ match s with
           | InfLeave q2 => q_ret q2 = q_ret q
           | InfCont _ => False
           | InfRet _ _ => False
           | InfDead _ => False
           | InfFuel => True
           end).

(** GAP 2 — [Q6ZlibTail.zr_zl_tail] v3 verbatim (discharged in the
    footer). *)
Hypothesis zr_zl_tail_len : forall c q,
  zr_cflush_ok c ->
  h_wrap (s_hdr (q_st q)) = 5 ->
  h_flags (s_hdr (q_st q)) = 0 ->
  br_wf (q_br q) ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) <> 0 ->
  (exists n q'', inf_loop14 n c q = Some (InfLeave q'')
     /\ q_ret q'' = q_ret q)
  \/ (exists n q'', inf_loop14 n c q = Some (InfLeave q'')
     /\ q_ret q'' = Z_DATA_ERROR)
  \/ (exists n q'', inf_loop14 n c q = Some (InfLeave q'')
     /\ q_ret q'' = Z_STREAM_END
     /\ ob_slice (q_ob q'') 0 (o_put (q_ob q''))
        = ob_slice (q_ob q) 0 (o_put (q_ob q))
     /\ h_mode (s_hdr (q_st q'')) = M_DONE
     /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q))
     /\ (32 <= length (br_stream (q_br q)))%nat).

(** GAP 3 — [Q6DecSplit.dec_stream_split] verbatim (the byte-alignment
    premise; the unrestricted form is FALSE — see
    [Q6DecSplit.dec_stream_split_unrestricted_false]).  Discharged in
    the footer. *)
Hypothesis zr_dec_split : forall b1 b2 out rem,
  dec_stream_from (b1 ++ b2) [] = Some (out, rem) ->
  (length b2 <= length rem)%nat ->
  (exists k, length b2 = (8 * k)%nat) ->
  dec_stream b1 = Some out.

Theorem zr_zlib_core_asm14 : forall cap b0 b1 body ad y,
  0 <= cap ->
  cap <= 4294967295 ->
  zlen ([b0; b1] ++ body ++ be32 ad) <= 4294967290 ->
  Forall (fun b => 0 <= b < 256) ([b0; b1] ++ body ++ be32 ad) ->
  zr_inflate14 Z_FINISH 15 cap ([b0; b1] ++ body ++ be32 ad) = Some y ->
  dec_stream (bytes_bits body) = Some y.
Proof.
  intros cap b0 b1 body ad y Hc0 Hcap Henc HBy.
  set (rest := body ++ be32 ad) in *.
  assert (HBy' := HBy). rewrite Forall_forall in HBy'.
  assert (Hb0 : 0 <= b0 < 256) by (apply HBy'; now left).
  assert (Hb1 : 0 <= b1 < 256) by (apply HBy'; right; now left).
  unfold zr_inflate14.
  rewrite zr_init_15'.
  unfold zr_inf_call14, inflate_model14.
  cbv beta iota zeta.
  cbn [g_state_null g_out_null g_in_null g_st g_z g_inbuf g_next_in
       g_avail_in g_outbuf g_next_out g_avail_out g_flush g_walloc
       g_wfresh orb andb negb].
  rewrite zr_zl_q0.
  match goal with |- context [inf_loop14 _ ?C _] => set (C0 := C) end.
  assert (HC0 : zr_cflush_ok C0).
  { unfold zr_cflush_ok, C0, inf_ctx. cbn [n_flush g_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  match goal with |- context [inf_loop14 ?F ?C ?Q] =>
    destruct (inf_loop14 F C Q) as [s|] eqn:ELOOP
  end;
  cbv beta iota;
  [ intro Hrun | discriminate ].
  (* the header step, three arms *)
  destruct (zr_zl_entry14 zr_zz0 b0 b1 rest zzero 0 cap Hb0 Hb1)
    as [ (q' & EN & HmB)
       | [ (q' & EN & HmD & HdD)
         | (z' & dm & EN) ] ];
  change zr_ic with C0 in EN;
  pose proof (inf_iter14_one _ _ _ EN) as HE1.
  - (* BAD: one more step to the DATA_ERROR leave *)
    pose proof (zr_bad_absorb14 C0 q' HmB) as HBA.
    pose proof (inf_loop14_after_iter 1 C0 _ q' 1 _ HE1 HBA) as HC.
    pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
    cbv beta iota in Hrun.
    destruct (inf_leave C0 (qset_ret q' Z_DATA_ERROR)) as [q3 r] eqn:ELV.
    try rewrite ELV in Hrun; cbv beta iota in Hrun.
    assert (Hne : r <> Z_STREAM_END).
    { pose proof (zr_leave_ret_ne C0 (qset_ret q' Z_DATA_ERROR)) as HNE.
      rewrite ELV in HNE. cbn [snd] in HNE.
      apply HNE.
      cbn [q_ret qset_ret].
      unfold Z_DATA_ERROR, Z_STREAM_END. lia. }
    cbn [r_ret r_q] in Hrun.
    rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
    discriminate Hrun.
  - (* DICTID: NEED_DICT ret or an out-of-input leave, both non-END *)
    assert (Hret' : q_ret q' = Z_OK).
    { rewrite (zl_head_ret14 C0
                 (zrq zr_zi0 zr_zz0 ([b0; b1] ++ rest) 0 zzero 0 cap) q'
                 ltac:(reflexivity)
                 ltac:(cbn [zrq q_st zr_zi0 s_hdr h_wrap]; lia) EN).
      reflexivity. }
    destruct (zr_dictid_absorb14 C0 q' HmD HdD)
      as [ (q2 & HL1 & Hq2) | (q2 & HL1) ].
    + (* out of input: leave with ret Z_OK *)
      pose proof (inf_loop14_after_iter 1 C0 _ q' 1 _ HE1 HL1) as HC.
      pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
      cbv beta iota in Hrun.
      destruct (inf_leave C0 q2) as [q3 r] eqn:ELV.
      try rewrite ELV in Hrun; cbv beta iota in Hrun.
      assert (Hne : r <> Z_STREAM_END).
      { pose proof (zr_leave_ret_ne C0 q2) as HNE.
        rewrite ELV in HNE. cbn [snd] in HNE.
        apply HNE. rewrite Hq2, Hret'.
        unfold Z_OK, Z_STREAM_END. lia. }
      cbn [r_ret r_q] in Hrun.
      rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
      discriminate Hrun.
    + (* InfRet Z_NEED_DICT: the model returns 2, not STREAM_END *)
      pose proof (inf_loop14_after_iter 1 C0 _ q' 1 _ HE1 HL1) as HC.
      pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
      cbv beta iota in Hrun.
      cbn [r_ret r_q] in Hrun.
      change (Z_NEED_DICT =? Z_STREAM_END) with false in Hrun.
      cbv beta iota in Hrun.
      discriminate Hrun.
  - (* PASS: M_TYPE at flags 0; the walk *)
    set (qe := zrq (zr_zist_t M_TYPE dm) z'
                   ([b0; b1] ++ rest) 2 zzero 0 cap) in EN, HE1.
    assert (HBW : br_wf (q_br qe)).
    { apply zr_zrq_brwf; [| exact HBy].
      rewrite zlen_app. change (zlen [b0; b1]) with 2.
      unfold zlen. lia. }
    assert (He : zr_body_entry qe).
    { unfold zr_body_entry.
      refine (conj HBW (conj _ (conj _ (conj _ (conj _ (conj _
                (conj _ (conj _ (conj _ (conj _ _)))))))))).
      - unfold qe, zrq. cbn [q_ob o_put]. lia.
      - unfold qe, zrq. cbn [q_ob o_left]. lia.
      - unfold qe, zrq. cbn [q_ob q_out o_put o_left]. lia.
      - unfold qe, zrq. cbn [q_out]. lia.
      - reflexivity.
      - unfold qe, zrq, zr_zist_t, zr_zi0. cbn [q_st s_tab t_sane]. lia.
      - reflexivity.
      - reflexivity.
      - apply zr_haligned_bits0. reflexivity.
      - unfold qe, zrq. cbn [q_br br_have br_bits].
        change (0 / 8) with 0. lia. }
    destruct (zr_body_walk_flags C0 qe HC0 He ltac:(reflexivity))
      as [ (k & q' & out & HI & HD & HS & Hwf' & Hop' & Hol' & Hsum & Hm'
            & Hl' & Hr' & Hin' & Hout' & Hwr' & Hfl' & Hck' & Hto' & Hws'
            & Hwh' & Hsn' & Hha' & Hbud')
         | [ (k & q' & HI & HB)
           | (n1 & s' & HL & HM) ] ].
    + (* AGREEMENT: the zlib tail at q' *)
      destruct (zr_zl_tail_len C0 q' HC0
                  ltac:(rewrite Hwr'; reflexivity)
                  ltac:(rewrite Hfl'; reflexivity)
                  Hwf' Hm' Hl')
        as [ (n2 & qx & HT & Hr2)
           | [ (n2 & qx & HT & Hr2)
             | (n2 & qx & HT & Hr2 & Hob2 & Hmd2 & Hwsz2 & Hslen) ] ].
      * (* ret preserved = Z_OK: not STREAM_END *)
        pose proof (zr_iterloop_compose14 k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop14_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
        cbv beta iota in Hrun.
        destruct (inf_leave C0 qx) as [q3 r] eqn:ELV.
        try rewrite ELV in Hrun; cbv beta iota in Hrun.
        assert (Hne : r <> Z_STREAM_END).
        { pose proof (zr_leave_ret_ne C0 qx) as HNE.
          rewrite ELV in HNE. cbn [snd] in HNE.
          apply HNE. rewrite Hr2, Hr'. vm_compute. lia. }
        cbn [r_ret r_q] in Hrun.
        rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
        discriminate Hrun.
      * (* DATA_ERROR: not STREAM_END *)
        pose proof (zr_iterloop_compose14 k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop14_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
        cbv beta iota in Hrun.
        destruct (inf_leave C0 qx) as [q3 r] eqn:ELV.
        try rewrite ELV in Hrun; cbv beta iota in Hrun.
        assert (Hne : r <> Z_STREAM_END).
        { pose proof (zr_leave_ret_ne C0 qx) as HNE.
          rewrite ELV in HNE. cbn [snd] in HNE.
          apply HNE. rewrite Hr2.
          unfold Z_DATA_ERROR, Z_STREAM_END. lia. }
        cbn [r_ret r_q] in Hrun.
        rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
        discriminate Hrun.
      * (* Z_STREAM_END: the success path *)
        pose proof (zr_iterloop_compose14 k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop14_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
        cbv beta iota in Hrun.
        destruct (inf_leave C0 qx) as [q3 r] eqn:ELV.
        try rewrite ELV in Hrun; cbv beta iota in Hrun.
        destruct (zr_leave_done_fin C0 qx ltac:(reflexivity) Hr2 Hmd2
                    ltac:(rewrite Hwsz2, Hws'; reflexivity))
          as (Hr3 & Hob3).
        rewrite ELV in Hr3, Hob3. cbn [fst snd] in Hr3, Hob3.
        rewrite Hr3 in Hrun.
        rewrite Z.eqb_refl in Hrun.
        cbn [r_ret r_q] in Hrun.
        injection Hrun as <-.
        rewrite Hob3, Hob2, HS.
        replace (ob_slice (q_ob qe) 0 (o_put (q_ob qe)))
          with (@nil Z) in HD by reflexivity.
        assert (HBS : br_stream (q_br qe) = bytes_bits rest).
        { unfold qe, zrq. cbn [q_br].
          replace (zlen ([b0; b1] ++ rest) - 2) with (zlen rest)
            by (rewrite zlen_app; change (zlen [b0; b1]) with 2; lia).
          replace 2 with (zlen [b0; b1]) by reflexivity.
          apply zr_br_stream_at. }
        rewrite HBS in HD.
        unfold rest in HD. rewrite bytes_bits_app in HD.
        apply (zr_dec_split _ _ _ _ HD).
        2:{ exists 4%nat. rewrite bytes_bits_length.
            unfold be32. cbn [length]. reflexivity. }
        rewrite bytes_bits_length.
        unfold be32. cbn [length].
        lia.
    + (* BAD out of the walk *)
      pose proof (zr_bad_absorb14 C0 q' HB) as HBA.
      pose proof (zr_iterloop_compose14 k C0 qe q' 1 _ HI HBA) as HC1.
      pose proof (inf_loop14_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
      pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
      cbv beta iota in Hrun.
      destruct (inf_leave C0 (qset_ret q' Z_DATA_ERROR)) as [q3 r] eqn:ELV.
      try rewrite ELV in Hrun; cbv beta iota in Hrun.
      assert (Hne : r <> Z_STREAM_END).
      { pose proof (zr_leave_ret_ne C0 (qset_ret q' Z_DATA_ERROR)) as HNE.
        rewrite ELV in HNE. cbn [snd] in HNE.
        apply HNE.
        cbn [q_ret qset_ret].
        unfold Z_DATA_ERROR, Z_STREAM_END. lia. }
      cbn [r_ret r_q] in Hrun.
      rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
      discriminate Hrun.
    + (* EXIT: leave with the entry ret, or fuel *)
      pose proof (inf_loop14_after_iter 1 C0 _ qe _ _ HE1 HL) as HC.
      pose proof (zr_loop_uniq14 _ _ _ _ _ _ ELOOP HC) as ->.
      destruct s' as [q2|q2|q2 r0|m0|].
      * contradiction HM.
      * cbv beta iota in Hrun.
        destruct (inf_leave C0 q2) as [q3 r] eqn:ELV.
        try rewrite ELV in Hrun; cbv beta iota in Hrun.
        assert (Hne : r <> Z_STREAM_END).
        { pose proof (zr_leave_ret_ne C0 q2) as HNE.
          rewrite ELV in HNE. cbn [snd] in HNE.
          apply HNE.
          rewrite HM.
          vm_compute. lia. }
        cbn [r_ret r_q] in Hrun.
        rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
        discriminate Hrun.
      * contradiction HM.
      * contradiction HM.
      * cbv beta iota in Hrun.
        discriminate Hrun.
Qed.

End ZlibAsm.

(** THE composition: the three Section hypotheses discharged by the
    walk (ZReproQ6W.zr_body_walk_fuel — [zr_body_exit]
    unfolds to exactly the inlined trichotomy), the tail
    (Q6ZlibTail.zr_zl_tail) and the split
    (Q6DecSplit.dec_stream_split).  The zlib face's remaining residue
    after this theorem = the two leg Props. *)
Theorem zr_zlib_core_final14 :
  ZrHuffFixedLeg14 -> ZrHuffDynLeg14 ->
  forall cap b0 b1 body ad y,
    0 <= cap ->
    cap <= 4294967295 ->
    zlen ([b0; b1] ++ body ++ be32 ad) <= 4294967290 ->
    Forall (fun b => 0 <= b < 256) ([b0; b1] ++ body ++ be32 ad) ->
    zr_inflate14 Z_FINISH 15 cap ([b0; b1] ++ body ++ be32 ad) = Some y ->
    dec_stream (bytes_bits body) = Some y.
Proof.
  intros HFix HDyn.
  apply zr_zlib_core_asm14.
  - intros c q Hc He Hm.
    exact (zr_body_walk_fuel14 (S (length (br_stream (q_br q)))) c q
             HFix HDyn Hc ltac:(lia) He Hm).
  - exact zr_zl_tail14.
  - exact dec_stream_split.
Qed.

