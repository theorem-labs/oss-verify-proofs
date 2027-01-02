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
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZrZlibAsm () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6InfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6h_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5s_hdrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_stK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode01C47Corelib4Init5Logic3notI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6h_wrapK47Corelib7Numbers7BinNums1Z01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_stepK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep01C47Corelib4Init5Logic6eq_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_HEADC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_FLAGSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_TIMEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6inf_OSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_EXLENC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_EXTRAC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_NAMEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate;inf_COMMENTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_HCRCC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_DICTIDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DICTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_TYPEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_TYPEDOC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_STOREDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_COPY_C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_COPYC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_TABLEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate;inf_LENLENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate<inf_CODELENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_LEN_C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_LENC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_LENEXTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DISTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate;inf_DISTEXTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_MATCHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_LITC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_CHECKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_LENGTHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DONEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_BADC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_MEMC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_SYNCC47Corelib4Init5Logic6eq_symI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5qmodeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0=I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate2NB00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6inf_nbK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_brC47Corelib4Init9Datatypes4andbC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z4landC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_holdK47Corelib7Numbers7BinNums8positive01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7qset_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7qset_stC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9set_checkI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6IState00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7w_wbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5s_winC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9set_wbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Checksum7crc32_zK47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4list01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7h_checkK47Corelib4Init9Datatypes4list02C56Stdlib6ZArith6BinInt1Z6shiftrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn;br_initbitsK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode02C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6shiftlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn:br_bits_ofC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4qbadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel;InflateFast@MSG_HEADER_CHECKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base:Z_DEFLATEDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel;InflateFastBMSG_UNKNOWN_METHODC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn;br_dropbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel;InflateFast?MSG_WINDOW_SIZEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6qcheckC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9set_flagsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8set_dmaxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Checksum9adler32_zK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0<K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0:K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5q_retI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7ZBitsIn2BR00C47Corelib4Init5Logic7f_equalK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8set_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate3q_zC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_obC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4q_inC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5q_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Checksum:crc32_z_atK47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6qset_zC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8zset_msgK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0NI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_ind".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Plumbing.
   ========================================================================== *)

Lemma zr_zl_q0 : forall enc cap,
  inf_st0 {| g_st := zr_zi0; g_state_null := false;
             g_z := zr_zz0; g_inbuf := zlist enc; g_next_in := 0;
             g_avail_in := zlen enc; g_in_null := false;
             g_outbuf := zzero; g_next_out := 0; g_avail_out := cap;
             g_out_null := false; g_flush := Z_FINISH; g_walloc := true;
             g_wfresh := zzero |}
  = zrq zr_zi0 zr_zz0 enc 0 zzero 0 cap.
Proof.
  intros enc cap.
  unfold inf_st0, zrq.
  cbn [g_st g_z g_inbuf g_next_in g_avail_in g_outbuf g_next_out
       g_avail_out zr_zi0 s_hdr h_mode s_hold s_bits].
  f_equal; f_equal; lia.
Qed.

(** [br_wf] of a zrq reader at any in-range position. *)
Lemma zr_zrq_brwf : forall st z stream nxt obuf put cap,
  0 <= nxt <= zlen stream ->
  Forall (fun b => 0 <= b < 256) stream ->
  br_wf (q_br (zrq st z stream nxt obuf put cap)).
Proof.
  intros st z stream nxt obuf put cap Hn HBy.
  unfold br_wf, zrq. cbn [q_br br_bits br_hold br_have br_in].
  refine (conj _ (conj _ (conj _ _))).
  - lia.
  - change (Z.shiftl 1 0) with 1. lia.
  - lia.
  - intros j. unfold zlist.
    destruct (Nat.lt_ge_cases (Z.to_nat j) (length stream)) as [Hlt|Hge].
    + rewrite Forall_forall in HBy. apply HBy, nth_In, Hlt.
    + rewrite nth_overflow by exact Hge. lia.
Qed.

(** A HEAD step of a wrapped (wrap <> 0) stream preserves [q_ret]: every
    [InfCont] arm of [inf_HEAD] is a setter tower over [q]. *)
Lemma zl_head_ret : forall c q q',
  h_mode (s_hdr (q_st q)) = M_HEAD ->
  h_wrap (s_hdr (q_st q)) <> 0 ->
  inf_step c q = InfCont q' ->
  q_ret q' = q_ret q.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZrZlibAsm ()) [] "p%1p%2p%3p'2g0000g001US10Q10g0039S11g003SS12g0056S13g006YS14g008;S15f1O1O1O1g009\S16O3g00;?S17Q11g00;XS18g00<6S19Q14Q15f2O1O1O1g00=YS1:O3O1Q11g00>7S1;g00?]f4f3O2g00ABS1<f2O1O3g00BhS1=Q12Q13Q14Q15f4O1O1O1Q12Q11Q1;Q12Q1;f0g00CDS1>f6f5O2g00Dif5O1g00FOf5O1g00H4f5O1g00IWf5O1g00K=f5O1g00Lcf5O1g00NHf5O1g00P0f5O1g00QUf6f5O2g00S<f6f5O2g00Taf6f5O2g00VFS1?f6f5O2g00Wmf6f5O2g00YTf5O1g00[:f5O1g00\_f6f5O2g00^Ef6f5O2g00_mf6f5O2g00aVf5O1g00c;f5O1g00d_f5O1g00fFf5O1g00gkf5O1g00iSf5O1g00k9f5O1g00l]f5O1g00nCf5O1g00ojf5O1g011Of5O1g0133f5O1g014Wf5O1i201xn01120000P0000000000000000000000000000000000000000000000000000000000000000Q1<f4O1O3i211mpB0121f0Q16f2O6Q11Q1;Q1>f5f4O2Q1<f3O1O3g016<g016XS1@g0178S1AQ19Q14Q15f5O1O1O1Q1:O2S1Bg017US1CQ18Q18g0185Q11Q1@Q1Af1f0O2Q1CO3Q17Q11Q18f2f1O3O1S1DpB1000Q17Q11Q18f1f0O3O1Q11Q1@Q1Af2f1O2Q1CO3pB1000S1EQ1DQ11Q1@Q1Af3f2O2Q1CO3pB1000g018Pf1f0O2f0n2001000000120000000i221ypB0122pB0120Q18Q18Q1EpB1122pB1120f0Q19Q14Q15f6O1O1O1S1FQ1:f3O3i232H0pB2123O4Q11Q1@Q1CQ1BO3g0191Q1@Q1AQ1FQ1:O2Q1@Q11Q1;Q1@Q1;f0Q1?f8g019OS1Gf7g01;1O2O2g01<TS1HQ1;g01>5S1Ig01?XS1Jg01@6S1KQ1KQ1KQ1Kg01@[S1LO1O1S1MO1S1NO1S1OO1S1Pg01A@S1Qf7O1O2S1RQ1@Q1;g01BaS1Sg01C?S1TQ1Ag01C]S1UQ19Q14Q15f8O1O1O1S1VQ1JQ1KQ1LO1O1S1WO2Q1:O2O1Q1Ag01D;S1Xf0O1Q1Jg01E_S1YQ1YQ1YQ1YQ1YQ1KQ1KQ1KQ1YQ1YQ1KQ1YQ1NO1O1O1O1O1O1O1O1O1O1O1O1O1S1ZO2S1[O2Q1<Q1Gg01FDS1\g01GhS1]f8g01ILS1^Q1^Q1@g01K2S1_Q1Ag01LWS1`g01N;S1aQ15f8O1O1O1Q1:O2S1bg01O]S1cQ15f8O1Q1JQ1YQ1YQ1YQ1LO1O1O1S1dO1S1eO2Q15f8O1n0100000020000g01QCS1fQ1:g01RhS1gQ1:g01SHS1hQ18O1O4S1iO2S1jQ1fg01ShS1kQ14Q1jO1O1Q1CQ1:g01ULS1lQ18Q1UQ1Xf0O1Q1JQ1YQ1YQ1YQ1YQ1dO1S1mO1O1O1O1S1nO2Q1lQ18Q1Ug01UlS1oQ1Xf0O1Q1JQ1NO1S1pO2S1qQ1nO2Q1hQ18O1O3O3S1rO4O2O2g01VLS1sf0O1O2g01X4S1tO2O1Q1@Q1;g01YWS1uQ1AQ1UQ1VQ1JQ1LO1O2Q1:O2Q1TQ1Ag01Z4S1vg01ZTS1wg01[1S1xg01[QS1yQ1pf0O2Q1pO2Q1qO2Q1JQ1mO1S1zO2Q1:O2O1S1{O2Q1<g01]8S1|Q1\f8f0O2S1}g01^YS1~O2O1Q1@Q1;Q1TQ1AQ1yQ1JQ1MO1S20f0O2g01`JS21O2O1S22Q1<Q1|Q1}g01anS23O2O1Q1@Q1;Q1ug01caS24Q1eQ1wQ1yQ20g01d>S25Q20f0O2S26O2Q1pO2S27O2S28Q24Q1`Q1aQ1@Q1_Q1bQ1cQ15f8O1Q27O2Q15f8O1n0100000020000S29O1O1Q27O2O2Q1<Q1|Q1\Q1]f8Q29O2Q26O2g01efS2:O2O1Q1<Q1\Q1Gg01gVS2;Q1]f8g01i9S2<g01j_S2=Q29Q1xQ1JQ1LO1Q27O2S2>O2Q1:O2O2g01lDQ1:Q1gQ1hQ18O1O3S2?O2Q1@Q12Q1AQ1UQ1XQ26O1Q1JQ1KQ1KQ1KQ1KQ1KQ1OO1O1O1O1O1O1S2@O2Q1:O2g01mkS2Ag01oNS2Bn0100000020000S2CO2Q1sQ26O1S2DO2O1n0100000020101n0100000020001n0100000020001n0100000020101g0211S2EQ1}O1i241bn0112000021112410124n0100000020001Q1<f6O1O3pB0124f1Q1Cf0O6Q11Q1;Q1HQ1;Q1IQ1PQ1Qf6O1O2Q1@Q1;Q1SQ1TQ1AQ1UQ19Q14Q15f7O1O1O1S2FQ1WO2Q1:O2O1Q1[O2Q1<Q1GQ1\Q1]f7Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f7O1O1O1Q1:O2S2GQ1cQ15f7O1Q1eO2Q15f7O1n0100000020000Q1iO2S2HQ1fQ1kQ14Q2HO1O1Q1CQ1:Q1rO4O2O2Q1sf0O1O2Q1tO2O1Q1@Q1;Q1uQ1AQ1UQ2FQ1JQ1LO1O2Q1:O2Q1{O2Q1<Q1|Q1\f7f0O2S2IQ1~O2O1Q1@Q1;Q22Q1<Q1|Q2IQ23O2O1Q1@Q1;Q1uQ28Q24Q1`Q1aQ1@Q1_Q2GQ1cQ15f7O1Q27O2Q15f7O1n0100000020000S2JO1O1Q27O2O2Q1<Q1|Q1\Q1]f7Q2JO2Q26O2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f7Q2<Q2=Q2JQ2>O2Q1:O2O2Q2?O2Q2CO2Q2DO2O1n0100000020101n0100000020001n0100000020001n0100000020101Q2EQ2IO1n0112000021112410124Q1<f5O1O3Q1RQ1HQ1HQ11Q1;Q1HQ1;f0Q1@Q1;Q1SQ1TQ1AQ1UQ19Q14Q15f:O1O1O1S2KQ1WO2Q1:O2O1Q1[O2Q1<Q1GQ1\Q1]f:Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f:O1O1O1Q1:O2S2LQ1cQ15f:O1Q1eO2Q15f:O1n0100000020000Q1iO2S2MQ1fQ1kQ14Q2MO1O1Q1CQ1:Q1rO4O2O2Q1sf0O1O2Q1tO2O1Q1@Q1;Q1uQ1AQ1UQ2KQ1JQ1LO1O2Q1:O2Q1{O2Q1<Q1|Q1\f:f0O2S2NQ1~O2O1Q1@Q1;Q22Q1<Q1|Q2NQ23O2O1Q1@Q1;Q1uQ28Q24Q1`Q1aQ1@Q1_Q2LQ1cQ15f:O1Q27O2Q15f:O1n0100000020000S2OO1O1Q27O2O2Q1<Q1|Q1\Q1]f:Q2OO2Q26O2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f:Q2<Q2=Q2OQ2>O2Q1:O2O2Q2?O2Q2CO2Q2DO2O1n0100000020101n0100000020001n0100000020001n0100000020101S2PQ2EQ2NO1S2Qn0112000021112410124Q1<f8O1O3Q11Q18g022WS2Rf9O1Q2Rf:O1O3i251HpB1125f0g0249S2SQ11Q1;Q2PQ1<f9O1O3Q1SQ1TQ1AQ1UQ19Q14Q15f;O1O1O1Q1WO2Q1:O2O1Q1AQ1Xf1O1Q1ZO2O2Q1@Q1@Q11Q1;Q1@Q1;f0Q1<Q1GQ1\Q1]f=Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f=O1O1O1Q1:O2S2TQ1cQ15f=O1Q1eO2Q15f=O1n0100000020000S2UQ1iO2S2VQ1fQ1kQ14Q2VO1O1Q1CQ1:Q1lQ18Q1UQ1Xf3O1Q1nO2Q1lQ18Q1UQ1oQ1Xf3O1Q1pO2S2WQ1nO2Q1hQ18O1O3O3S2XO4O2O2Q1sf3O1O2Q1tO2O1S2YQ1@Q1;Q1uQ1AQ1UQ19Q14Q15f=O1O1O1Q1JQ1LO1O2Q1:O2Q1TQ1AQ1vQ1wQ1xQ1yQ1pf3O2Q1pO2Q2WO2Q1zO2Q1:O2O1O2S2ZQ1<Q1|Q1\f=f3O2S2[Q1~O2O1Q1@Q1;Q1TQ1AQ1yQ20f3O2Q21O2O1Q1<Q1|Q2[Q23O2O1Q1@Q1;Q1uQ24Q1eQ1wQ1yQ20Q25Q20f3O2S2\O2Q1pO2S2]O2Q24Q1`Q1aQ1@Q1_Q2TQ1cQ15f=O1Q2]O2Q15f=O1n0100000020000S2^O1O1Q2]O2O2Q1<Q1|Q1\Q1]f=Q2^O2Q2\O2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f=Q2<Q2=Q2^Q1xQ1JQ1LO1Q2]O2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ2\O1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1sQ2\O1O2O1n0100000020101n0100000020001n0100000020001n0100000020101Q1<f<O1O3Q11Q18Q2Rf=O1Q2Rf>O1O3pB1125f0Q11Q1;Q1<Q1GQ1\Q1]f<Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f<O1O1O1Q1:O2S2_Q1cQ15f<O1Q1eO2Q15f<O1n0100000020000Q1iO2S2`Q1fQ1kQ14Q2`O1O1Q1CQ1:Q1lQ18Q1UQ1Xf2O1Q1nO2Q1lQ18Q1UQ1oQ1Xf2O1Q1pO2S2aQ1nO2Q1hQ18O1O3O3O4O2O2Q1sf2O1O2Q1tO2O1Q1<f;O1O3g025ZS2bQ1;Q10Q1;Q1;Q10f0f0g0267S2cg027[S2dQ15Q1\Q1]f?Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f?O1O1O1Q1:O2S2eQ1cQ15f?O1Q1eO2Q15f?O1n0100000020000S2fQ1iO2S2gQ1fQ1kQ14Q2gO1O1Q1CQ1:Q1lQ18Q1UQ1Xf5O1Q1nO2Q1lQ18Q1UQ1oQ1Xf5O1Q1pO2Q1nO2Q1hQ18O1O3O3S2hO4O2O2Q1sf5O1O2S2iO1Q1tO2g029@S2jQ2iO1Q1QQ2iO1g02:`S2kQ2iO1g02<AS2lQ2iO1g02=bS2mQ2iO1Q2RQ2iO1O7S2nQ2cQ2dQ15Q1\Q1]f@Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f@O1O1O1Q1:O2S2oQ1cQ15f@O1Q1eO2Q15f@O1n0100000020000Q1iO2S2pQ1fQ1kQ14Q2pO1O1Q1CQ1:Q1lQ18Q1UQ1Xf6O1Q1nO2Q1lQ18Q1UQ1oQ1Xf6O1Q1pO2Q1nO2Q1hQ18O1O3O3O4O2O2Q1sf6O1O2S2qO1Q1tO2Q2jQ2qO1Q1QQ2qO1Q2kQ2qO1Q2lQ2qO1Q2mQ2qO1Q2RQ2qO1O7Q2nQ2cQ2dQ15Q1\Q1]f>Q1^Q1^Q1@Q1_Q1AQ1`Q1aQ15f>O1O1O1Q1:O2S2rQ1cQ15f>O1Q1eO2Q15f>O1n0100000020000S2sQ1iO2S2tQ1fQ1kQ14Q2tO1O1Q1CQ1:Q1lQ18Q1UQ1Xf4O1Q1nO2Q1lQ18Q1UQ1oQ1Xf4O1Q1pO2Q1nO2Q1hQ18O1O3O3S2uO4O2O2Q1sf4O1O2S2vO1Q1tO2Q2jQ2vO1Q1QQ2vO1Q2kQ2vO1Q2lQ2vO1Q2mQ2vO1Q2RQ2vO1O7i261ii271qi281rn0112600051012711127211271281112101i291epB0129Q2YQ1<f<O1f0O6Q11Q10Q1GQ1\Q1]f=Q1^Q1^Q2UQ1:O2g02?DS2wQ1:Q1:Q2XO3O2O2Q1sf3O1O2Q1tO2f<O3Q11Q10Q1GQ1\Q1]f>Q1^Q1^Q2sQ1:O2Q2wQ1:Q1:Q2uO3O2O2Q1sf4O1O2Q1tO2f=O3Q1=Q10Q1GQ1\Q1]f?Q1^Q1^Q2fQ1:O2Q2wQ1:Q1:Q2hO3O2O2Q1sf5O1O2Q1tO2Q10Q11Q18Q2Rf0O1Q2Rf@O1O3i2:2q'pB012:g02@lS2xQ18Q2Rf?O1O2f>f0O6pB0125f0O1pB2123pB0125Q11Q1;Q1@Q1;Q1uQ1AQ1UQ19Q14Q15f<O1O1O1Q1JQ1LO1O2Q1:O2Q1TQ1AQ1vQ1wQ1xQ1yQ1pf2O2Q1pO2Q2aO2Q1zO2Q1:O2O1O2Q1<Q1|Q1\f<f2O2S2yQ1~O2O1Q1@Q1;Q1TQ1AQ1yQ20f2O2Q21O2O1Q1<Q1|Q2yQ23O2O1Q1@Q1;Q1uQ24Q1eQ1wQ1yQ20Q25Q20f2O2S2zO2Q1pO2S2{O2Q24Q1`Q1aQ1@Q1_Q2_Q1cQ15f<O1Q2{O2Q15f<O1n0100000020000S2|O1O1Q2{O2O2Q1<Q1|Q1\Q1]f<Q2|O2Q2zO2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f<Q2<Q2=Q2|Q1xQ1JQ1LO1Q2{O2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ2zO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1sQ2zO1O2O1n0100000020101n0100000020001n0100000020001Q1<f;O1O3Q2ZQ1@Q1@Q11Q1;Q1@Q1;f0Q1<Q1|Q1\f?f5O2S2}Q1~O2S2~O1S30Q1@Q1;Q1TQ1AQ1yQ20f5O2Q21O2O1S31Q1<Q1|Q2}Q23O2O1Q1@Q1;Q1uQ24Q1eQ1wQ1yQ20Q25Q20f5O2S32O2Q1pO2S33O2Q24Q1`Q1aQ1@Q1_Q2eQ1cQ15f?O1Q33O2Q15f?O1n0100000020000S34O1O1Q33O2O2Q1<Q1|Q1\Q1]f?Q34O2Q32O2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f?Q2<Q2=Q34Q1xQ1JQ1LO1Q33O2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ32O1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1sQ32O1O2O1n0100000020101n0100000020001n0100000020001Q1<f>O1O3Q11Q18Q2Rf?O1Q2Rf@O1O3pB1125f0Q11Q1;Q1<Q1|Q1\f>f4O2S35Q1~O2O1Q1<f=O1O3Q2bQ1;Q10Q1;Q1;Q10f0f0Q2cQ2dQ15g02AFS36Q1\fAf7O2S37g02BiS38Q2jQ37O1Q1~O2O2S39O1g02DNS3:O2Q2jQ39O1Q1QQ39O1Q2kQ39O1Q2lQ39O1Q2mQ39O1Q2RQ39O1O7S3;Q2cQ2dQ15Q36Q1\fBf8O2S3<Q38Q2jQ3<O1S3=Q1~O2O2S3>O1Q3:O2Q2jQ3>O1Q1QQ3>O1Q2kQ3>O1Q2lQ3>O1Q2mQ3>O1Q2RQ3>O1O7Q3;Q2cQ2dQ15Q36Q1\f@f6O2S3?Q38Q2jQ3?O1Q1~O2O2S3@O1Q3:O2Q2jQ3@O1Q1QQ3@O1Q2kQ3@O1Q2lQ3@O1Q2mQ3@O1Q2RQ3@O1O7n0112600051012711127211271281112101pB0129Q30Q1<f>O1f0O6Q11Q10Q2~f>O3Q11Q10Q1|Q3?Q1~O2f?O3Q1=Q10Q1|Q37Q1~O2Q10Q11Q18Q2Rf0O1Q2RfBO1O3pB012:Q2xQ18Q2RfAO1O2f@f0O6pB0125f0O1pB2123pB0125Q11Q1;Q1@Q1;Q1TQ1AQ1yQ20f4O2Q21O2O1Q1<Q1|Q35Q23O2O1Q1@Q1;Q1uQ24Q1eQ1wQ1yQ20Q25Q20f4O2S3AO2Q1pO2S3BO2Q24Q1`Q1aQ1@Q1_Q2rQ1cQ15f>O1Q3BO2Q15f>O1n0100000020000S3CO1O1Q3BO2O2Q1<Q1|Q1\Q1]f>Q3CO2Q3AO2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f>Q2<Q2=Q3CQ1xQ1JQ1LO1Q3BO2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ3AO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1sQ3AO1O2O1n0100000020101n0100000020001Q1<f=O1O3Q31Q1@Q1@Q11Q1;Q1@Q1;f0Q1<Q1|Q37Q23O2S3DO1S3EQ1@Q1;Q1uQ24Q1eQ1wQ1yQ20Q25Q20f7O2S3FO2Q1pO2S3GO2Q24Q1`Q1aQ1@Q1_Q1AQ1`Q1aQ15fAO1O1O1Q1:O2Q1cQ15fAO1Q3GO2Q15fAO1n0100000020000S3HO1O1Q3GO2O2S3IQ1<Q1|Q1\Q1]fAQ3HO2Q3FO2Q2:O2O1Q1<Q1\Q1GQ2;Q1]fAQ2<Q2=Q3HQ1xQ1JQ1LO1Q3GO2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ3FO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1sQ3FO1O2O1n0100000020101n0100000020001Q1<f@O1O3Q11Q18Q2RfAO1Q2RfBO1O3pB1125f0Q11Q1;Q1<Q1|Q3?Q23O2O1Q1<f?O1O3Q2bQ1;Q10Q1;Q1;Q10f0f0Q2cQ2dQ15Q36Q1\fCf9O2S3JQ38Q2jQ3JO1Q23O2O2S3KO1Q3:O2Q2jQ3KO1Q1QQ3KO1Q2kQ3KO1Q2lQ3KO1Q2mQ3KO1Q2RQ3KO1O7S3LQ2cQ2dQ15Q36Q1\fDf:O2S3MQ38Q2jQ3MO1Q23O2O2S3NO1Q3:O2Q2jQ3NO1Q1QQ3NO1Q2kQ3NO1Q2lQ3NO1Q2mQ3NO1Q2RQ3NO1O7Q3LQ2cQ2dQ15Q36Q3<Q38Q3=Q23O2O2S3OO1Q3:O2Q2jQ3OO1Q1QQ3OO1Q2kQ3OO1Q2lQ3OO1Q2mQ3OO1Q2RQ3OO1O7n0112600051012711127211271281112101pB0129Q3EQ1<f@O1f0O6Q11Q10Q3Df@O3Q11Q10Q1|Q3<Q23O2fAO3Q1=Q10Q1|Q3JQ23O2Q10Q11Q18Q2Rf0O1Q2RfDO1O3pB012:Q2xQ18Q2RfCO1O2fBf0O6pB0125f0O1pB2123pB0125Q11Q1;Q1@Q1;Q1uQ24Q1eQ1wQ1yQ20Q25Q20f6O2S3PO2Q1pO2S3QO2Q24Q1`Q1aQ1@Q1_Q2oQ1cQ15f@O1Q3QO2Q15f@O1n0100000020000S3RO1O1Q3QO2O2Q1<Q1|Q1\Q1]f@Q3RO2Q3PO2Q2:O2O1Q1<Q1\Q1GQ2;Q1]f@Q2<Q2=Q3RQ1xQ1JQ1LO1Q3QO2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ3PO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1sQ3PO1O2O1n0100000020101Q1<f?O1O3Q3IQ1@Q1@Q11Q1;Q1@Q1;f0Q1<Q1|Q1\Q1]fCQ1@Q1_Q1AQ1`Q1aQ15fCO1O1O1Q1:O2Q1cQ15fCO1Q1wQ1yQ20Q25Q20f9O2S3SO2Q1pO2S3TO2Q15fCO1n0100000020000S3UO2Q3SO2Q2:O2S3VO1S3WQ1<Q1\Q1GQ2;Q1]fCQ2<Q2=Q3UQ1xQ1JQ1LO1Q3TO2O2Q1:O2O2Q2?O2S3XQ1@Q12Q1AQ1UQ1XQ3SO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1sQ3SO1S3YO2O1S3Zn0100000020101Q1<fBO1O3Q11Q18Q2RfCO1Q2RfDO1O3pB1125f0Q11Q1;Q1<Q1|Q1\Q1]fBQ1@Q1_Q1AQ1`Q1aQ15fBO1O1O1Q1:O2Q1cQ15fBO1Q1wQ1yQ20Q25Q20f8O2S3[O2Q1pO2S3\O2Q15fBO1n0100000020000S3]O2Q3[O2Q2:O2O1Q1<fAO1O3Q2bQ1;Q10Q1;Q1;Q10f0f0Q2cQ2dQ15Q36Q1\Q1]fEQ1@Q1_Q1AQ1`Q1aQ15fEO1O1O1Q1:O2Q1cQ15fEO1Q1wQ1yQ20Q25Q20f;O2S3^O2Q1pO2S3_O2Q15fEO1n0100000020000S3`O2Q3^O2S3aQ38Q2jQ3aO1Q2:O2O2S3bO1Q3:O2Q2jQ3bO1Q1QQ3bO1Q2kQ3bO1Q2lQ3bO1Q2mQ3bO1Q2RQ3bO1O7S3cQ2cQ2dQ15Q36Q1\Q1]fFQ1@Q1_Q1AQ1`Q1aQ15fFO1O1O1Q1:O2Q1cQ15fFO1Q1wQ1yQ20Q25Q20f<O2S3dO2Q1pO2S3eO2Q15fFO1n0100000020000S3fO2Q3dO2S3gQ38Q2jQ3gO1Q2:O2O2S3hO1Q3:O2Q2jQ3hO1Q1QQ3hO1Q2kQ3hO1Q2lQ3hO1Q2mQ3hO1Q2RQ3hO1O7Q3cQ2cQ2dQ15Q36Q1\Q1]fDQ1@Q1_Q1AQ1`Q1aQ15fDO1O1O1Q1:O2Q1cQ15fDO1Q1wQ1yQ20Q25Q20f:O2S3iO2Q1pO2S3jO2Q15fDO1n0100000020000S3kO2Q3iO2S3lQ38Q2jQ3lO1Q2:O2O2S3mO1Q3:O2Q2jQ3mO1Q1QQ3mO1Q2kQ3mO1Q2lQ3mO1Q2mQ3mO1Q2RQ3mO1O7n0112600051012711127211271281112101pB0129Q3WQ1<fBO1f0O6Q11Q10Q3VfBO3Q11Q10Q1|Q3lQ2:O2fCO3Q1=Q10Q1|Q3aQ2:O2Q10Q11Q18Q2Rf0O1Q2RfFO1O3pB012:S3nQ2xQ18Q2RfEO1O2S3ofDf0O6pB0125f0O1pB2123pB0125Q11Q1;Q1<Q1\Q1GQ2;Q1]fBQ2<Q2=Q3]Q1xQ1JQ1LO1Q3\O2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ3[O1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q1sQ3[O1O2O1Q1<fAO1O3Q2bQ1;Q10Q1;Q1;Q10f0f0Q2cQ15Q1GQ2;Q1]fEQ2<Q2=Q3`Q1xQ1JQ1LO1Q3_O2O2Q1:O2O2Q2?O2S3pQ1@Q12Q1AQ1UQ1XQ3^O1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2S3qO1Q2jQ3qO1Q1sQ3^O1S3rQ2kQ3qO1Q2lQ3qO1Q2mQ3qO1Q2RQ3qO1O7S3sQ2cQ15Q1GQ2;Q1]fFQ2<Q2=Q3fQ1xQ1JQ1LO1Q3eO2O2Q1:O2O2Q2?O2Q1@Q12Q1AQ1UQ1XQ3dO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2S3tO1Q2jQ3tO1Q1sQ3dO1Q2kQ3tO1Q2lQ3tO1Q2mQ3tO1Q2RQ3tO1O7Q3sQ2cQ15Q1GQ2;Q1]fDQ2<Q2=Q3kQ1xQ1JQ1LO1Q3jO2O2Q1:O2O2Q2?O2S3uQ1@Q12Q1AQ1UQ1XQ3iO1Q2@O2Q1:O2Q2AQ2Bn0100000020000O2S3vO1Q2jQ3vO1Q1sQ3iO1S3wQ2kQ3vO1Q2lQ3vO1Q2mQ3vO1Q2RQ3vO1O7n0112600051012711127211271281112101pB0129Q3ZQ1<fBO1f0O6Q11Q10Q1\Q1GQ3XQ1@Q12Q1AQ1UQ1oQ1Xf9O1Q20O2Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q3YO2fBO3Q11Q10Q1\Q1GQ3uQ1@Q12Q1AQ1UQ1oQ1Xf:O1Q20O2Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q3wO2fCO3Q1=Q10Q1\Q1GQ3pQ1@Q12Q1AQ1UQ1oQ1Xf;O1Q20O2Q2@O2Q1:O2Q2AQ2Bn0100000020000O2Q3rO2Q3nQ3ofDf0O6pB0125f0O1pB2123pB0125n0112401020101f1O1i2;2b0pB212;pB0125n0112401020101f1O1pB212;pB0125n0112401020101f1O1pB212;pB0125n0112401020101f1O1pB212;pB0125pB0124f0O1Q2SQ11Q1;Q2QQ1<f9O1O3Q1=Q1;Q2EQ1\f;f1O2O1Q1;Q1;p-0f0g02F1S3xg02FNQ3xQ3xQ3xn0112600051012710127201271281012100pB0129g02FjQ1<f:O1f0O6Q3xg02GFQ11Q18Q2Rf;O1Q2Rf<O1O3f0O2pB2123pB0125pB0124f0O1i2<1nn0112<01021112410124f1O1pB212<pB2125pB2123pB2125pB0125i2=2HwpB012=i2>2HmpB012>pB012:pB0127i2?1cpB012?o").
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
     inf_iter k c q = Some q'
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
  \/ (exists k q', inf_iter k c q = Some q'
        /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists n s, inf_loop n c q = Some s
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
  (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = q_ret q)
  \/ (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = Z_DATA_ERROR)
  \/ (exists n q'', inf_loop n c q = Some (InfLeave q'')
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

Theorem zr_zlib_core_asm : forall cap b0 b1 body ad y,
  0 <= cap ->
  cap <= 4294967295 ->
  zlen ([b0; b1] ++ body ++ be32 ad) <= 4294967290 ->
  Forall (fun b => 0 <= b < 256) ([b0; b1] ++ body ++ be32 ad) ->
  zr_inflate Z_FINISH 15 cap ([b0; b1] ++ body ++ be32 ad) = Some y ->
  dec_stream (bytes_bits body) = Some y.
Proof.
  intros cap b0 b1 body ad y Hc0 Hcap Henc HBy.
  set (rest := body ++ be32 ad) in *.
  assert (HBy' := HBy). rewrite Forall_forall in HBy'.
  assert (Hb0 : 0 <= b0 < 256) by (apply HBy'; now left).
  assert (Hb1 : 0 <= b1 < 256) by (apply HBy'; right; now left).
  unfold zr_inflate.
  rewrite zr_init_15'.
  unfold zr_inf_call, inflate_model.
  cbv beta iota zeta.
  cbn [g_state_null g_out_null g_in_null g_st g_z g_inbuf g_next_in
       g_avail_in g_outbuf g_next_out g_avail_out g_flush g_walloc
       g_wfresh orb andb negb].
  rewrite zr_zl_q0.
  match goal with |- context [inf_loop _ ?C _] => set (C0 := C) end.
  assert (HC0 : zr_cflush_ok C0).
  { unfold zr_cflush_ok, C0, inf_ctx. cbn [n_flush g_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  match goal with |- context [inf_loop ?F ?C ?Q] =>
    destruct (inf_loop F C Q) as [s|] eqn:ELOOP
  end;
  cbv beta iota;
  [ intro Hrun | discriminate ].
  (* the header step, three arms *)
  destruct (zr_zl_entry zr_zz0 b0 b1 rest zzero 0 cap Hb0 Hb1)
    as [ (q' & EN & HmB)
       | [ (q' & EN & HmD & HdD)
         | (z' & dm & EN) ] ];
  change zr_ic with C0 in EN;
  pose proof (inf_iter_one _ _ _ EN) as HE1.
  - (* BAD: one more step to the DATA_ERROR leave *)
    pose proof (zr_bad_absorb C0 q' HmB) as HBA.
    pose proof (inf_loop_after_iter 1 C0 _ q' 1 _ HE1 HBA) as HC.
    pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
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
    { rewrite (zl_head_ret C0
                 (zrq zr_zi0 zr_zz0 ([b0; b1] ++ rest) 0 zzero 0 cap) q'
                 ltac:(reflexivity)
                 ltac:(cbn [zrq q_st zr_zi0 s_hdr h_wrap]; lia) EN).
      reflexivity. }
    destruct (zr_dictid_absorb C0 q' HmD HdD)
      as [ (q2 & HL1 & Hq2) | (q2 & HL1) ].
    + (* out of input: leave with ret Z_OK *)
      pose proof (inf_loop_after_iter 1 C0 _ q' 1 _ HE1 HL1) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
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
      pose proof (inf_loop_after_iter 1 C0 _ q' 1 _ HE1 HL1) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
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
        pose proof (zr_iterloop_compose k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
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
        pose proof (zr_iterloop_compose k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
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
        pose proof (zr_iterloop_compose k C0 qe q' n2 _ HI HT) as HC1.
        pose proof (inf_loop_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
        pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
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
      pose proof (zr_bad_absorb C0 q' HB) as HBA.
      pose proof (zr_iterloop_compose k C0 qe q' 1 _ HI HBA) as HC1.
      pose proof (inf_loop_after_iter 1 C0 _ qe _ _ HE1 HC1) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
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
      pose proof (inf_loop_after_iter 1 C0 _ qe _ _ HE1 HL) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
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
Theorem zr_zlib_core_final :
  ZrHuffFixedLeg -> ZrHuffDynLeg ->
  forall cap b0 b1 body ad y,
    0 <= cap ->
    cap <= 4294967295 ->
    zlen ([b0; b1] ++ body ++ be32 ad) <= 4294967290 ->
    Forall (fun b => 0 <= b < 256) ([b0; b1] ++ body ++ be32 ad) ->
    zr_inflate Z_FINISH 15 cap ([b0; b1] ++ body ++ be32 ad) = Some y ->
    dec_stream (bytes_bits body) = Some y.
Proof.
  intros HFix HDyn.
  apply zr_zlib_core_asm.
  - intros c q Hc He Hm.
    exact (zr_body_walk_fuel (S (length (br_stream (q_br q)))) c q
             HFix HDyn Hc ltac:(lia) He Hm).
  - exact zr_zl_tail.
  - exact dec_stream_split.
Qed.

Print Assumptions zr_zlib_core_final.
