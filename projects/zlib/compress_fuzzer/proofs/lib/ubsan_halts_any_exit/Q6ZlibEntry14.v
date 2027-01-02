(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits BwStream ZBitsIn Inflate Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import ZRepro ZReproL0C.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import Q6ZlibEntry.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import Spec.PngModel.Inflate14.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Q6ZlibEntry14 () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6InfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6h_modeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5s_hdrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4q_stK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0:I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:h_havedictK47Corelib7Numbers7BinNums1Z01C47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic2or00I47Corelib4Init5Logic2ex00I47Corelib4Init5Logic3and00I47Corelib4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate14:inf_HEAD14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9inf_FLAGSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8inf_TIMEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6inf_OSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9inf_EXLENC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9inf_EXTRAC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8inf_NAMEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate;inf_COMMENTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8inf_HCRCC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:inf_DICTIDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DICTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8inf_TYPEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:inf_TYPEDOC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:inf_STOREDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9inf_COPY_C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8inf_COPYC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate14;inf_TABLE14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate14=inf_LENLENS14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate14>inf_CODELENS14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate14:inf_LEN_14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate149inf_LEN14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:inf_LENEXTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DISTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate;inf_DISTEXTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9inf_MATCHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7inf_LITC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9inf_CHECKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate:inf_LENGTHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DONEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7inf_BADC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7inf_MEMC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate8inf_SYNCK47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes6option01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep02K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep04K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep05C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5q_retC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate;Z_NEED_DICTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6inf_nbK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4q_brI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate2NB00K47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate5qmodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7qset_brC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate6qcheckC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate7zswap32C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn7br_holdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn;br_initbitsK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0;I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7ZBitsIn2BR00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate2NB01K47Corelib4Init5Logic2or02C47Corelib4Init5Logic6eq_indI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate9q_restoreC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Checksum9adler32_zK47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4list01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0<K47Corelib4Init5Logic2ex01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7Inflate2NB02K47Corelib4Init5Logic2or01K47Corelib4Init5Logic3and01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate14:inf_step14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel9Inflate14:inf_loop14K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01".

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** The wb-15 init state, explicit (= [ZReproL0C.zr_ist0], pinned by vm). *)



(** The post-HEAD zlib template: flags 0, adler-init check, dmax varies. *)

(* ==========================================================================
   1.  The two absorbers the non-pass arms hand to the assemblies.
   ========================================================================== *)

Lemma zr_bad_absorb14 : forall c q,
  h_mode (s_hdr (q_st q)) = M_BAD ->
  inf_loop14 1 c q = Some (InfLeave (qset_ret q Z_DATA_ERROR)).
Proof.
  intros c q Hm. cbn [inf_loop14].
  unfold inf_step14, q_mode. rewrite Hm.
  unfold inf_BAD. reflexivity.
Qed.

Lemma zr_dictid_absorb14 : forall c q,
  h_mode (s_hdr (q_st q)) = M_DICTID ->
  h_havedict (s_hdr (q_st q)) = 0 ->
  (exists q2, inf_loop14 1 c q = Some (InfLeave q2) /\ q_ret q2 = q_ret q)
  \/ (exists q2, inf_loop14 1 c q = Some (InfRet q2 Z_NEED_DICT)).
Proof.
  ltac2:(KReplay.run1 (kr_t_Q6ZlibEntry14 ()) [] "p%1p'2g0000g001PS10g002oS11g003IS12g004gS13g006ES14g007bS15f0O1O1O1g009>S16O3Q11g00:\S17g00;:S18Q14Q15f1O1O1O1g00<\S19O3g00=:S1:Q12Q16Q12g00=XS1;g00>2S1<Q10Q10g00>LS1=Q11g00>gS1>g00?IS1?O1Q1?Q1>Q1?O1Q12Q1?f1g00@jf5f4O2g00BNf4O1g00Cof4O1g00EOf4O1g00Fmf4O1g00HNf4O1g00Iof4O1g00KOf4O1g00M2f4O1g00NRS1@f5f4O2g00P4S1Af5f4O2g00QTS1Bf5f4O2g00S4f5f4O2g00TVf5f4O2g00V8f4O1g00WYf4O1g00Y9f5f4O2g00Z^f5f4O2g00\Ef5f4O2g00]mf4O1g00_Qf4O1g00a4f4O1g00bVf4O1g00d6f4O1g00eYf4O1g00g:f4O1g00hYf4O1g00j:f4O1g00k\f4O1g00m<f4O1g00n[f4O1g010:f4O1i201xn01120000P0000000000000000000000000000000000000000000000000000000000000000g011ZS1CQ1?O1g012<S1DQ1?g012^S1Ef0O1O2S1FQ1DQ1?g014?S1Gf1f0O2O2S1HQ1DQ1?g015`f0O1O2S1IQ1DQ1?g017AO2S1Ji212q'i222q0i232r0i241mn0112000051012110122201221231012400S1KQ1FO3Q11Q17g018bS1Lf0O1Q1Lf4O1O3O2i252q2pB0125O2Q1<Q10Q10Q11Q1>Q1?O1Q1KQ1DQ1?Q1Gf0g01:?S1MO2O2S1NO3pB0125O2O2pB0124g01;bS1Og01=@g01=^S1PQ1PQ1PQ1PQ1Pg01>CO1O1O1O1O1O1S1Qg01>hS1Rf2O1O2g01@DS1Sg01A`S1TQ1Sf0O2Q11Q1SQ1OQ1QQ1Rf3O1O2f0O3Q1SQ11Q1SQ1OQ1QQ1Rf5O1O2f0O3Q1;Q1<Q10Q10Q1=Q11Q1>Q1?O1Q1?Q1>Q1?O1Q1SQ1?f2Q1Af9g01B:S1Ug01CWS1Vg01E6S1Wf8g01FTS1Xg01H3S1Yf0O1O1O2g01IRS1Zf0O1O2g01K5S1[O2O2Q1EQ1Vf8f0O2O1i261bn0112000021012610126Q1CQ1?O1Q1FQ1HQ1IQ1Jn0112000051012110122201221231012400S1\Q1FO3Q11Q17Q1Lf0O1Q1Lf7O1O3O2pB0125O2Q1<Q10Q10Q11Q1>Q1?O1Q1\Q1NO3pB0125O2O2i272ENpB1127f1g01LSS1]Q11Q1SQ1OQ1QQ1Rf6O1O2S1^g01Mof0O1O3g01OKQ1<Q10Q10Q1=Q11Q1>Q1?O1Q1?Q1>Q1?O1Q1Af9Q1UQ1VQ1Wf8Q1XQ1Yf2O1O1O2Q1Zf2O1O2Q1[O2S1_O2Q1CQ1?O1Q1FQ1HQ1IQ1Jn0112000051012110122201221231012400S1`Q1FO3Q11Q17Q1Lf0O1Q1Lf8O1O3S1aO2pB0125O2Q1<Q10Q10Q11Q1>Q1?O1Q1`Q1NO3pB0125O2S1bQ1TQ17Q18Q14Q15Q1UQ1VQ1Wf7Q1XQ1Yf1O1O1O2Q1Zf1O1O2Q1[O2O1O1O1S1cO2Q11Q17Q18Q14Q15f7O1O1O1Q1cO3g01OeQ17Q18Q14Q15f8O1O1O1S1dQ17Q1<Q10Q10Q11Q1>Q1?O1Q1?Q1>Q1?O1g01PAS1eQ1?g01Paf1Q19O2Q1Gg01Q>S1fQ1UQ1VQ1Wf:Q1XQ1Yf4O1O1O2Q1Zf4O1O2Q1[O2S1gO1Q1MO2Q1Bf;Q1UQ1WQ1gg01R_Q19g01TAS1hg01TaQ17O1O3S1iO2g01UAS1jO2O2n0100000020000Q1CQ1?O1Q1FQ1HQ1IQ1Jn0112000051012110122201221231012400Q1NO3pB0125O2i281zpB0128S1kQ1:Q17Q19Q1kg01V_S1lQ10Q10Q11Q1>Q1?O1Q1DQ1?Q1GQ1fQ1UQ1VQ1Wf9Q1XQ1Yf3O1O1O2Q1Zf3O1O2Q1[O2S1mO1Q1MO2S1nO2Q1NO3pB0125Q1fQ1_O1S1oQ1TQ1>Q1?O1Q1DQ1?Q1GQ1oQ1MO2O2O2O4Q1<Q10Q10Q11Q1>Q1?O1Q1?Q1>Q1?O1Q1eQ1?Q1hQ1nQ1Bf:Q1UQ1WQ1mQ1iO2Q1jO2O2n0100000020000Q1CQ1?O1Q1FQ1HQ1IQ1Jn0112000051012110122201221231012400Q1NO3pB0125O2eQ1df6O6Q18Q14Q15Q1_O1O1O1f0O6i291HpB2129Q1beO3pB0127pB0126f0O1Q1]Q11Q1SQ1^g01W9f0O1O3g01XUQ1<Q10Q10Q1=Q11Q1>Q1?O1Q1DQ1?Q1EQ1Vf8f2O2O1O2S1pQ1FO3Q1aO2pB0125S1qO2Q1<Q10Q10Q11Q1>Q1?O1Q1pQ1NO3pB0125O2Q1lQ10Q1qQ1Vf7f1O2S1rg01XoQ11Q1>Q1?O1Q1DQ1?Q1EQ1rO1O2S1sQ1sO3Q11Q17Q1LQ1rO1Q1Lf7O1O3Q1TQ1>Q1?O1Q1sO2Q1TQ17Q1Lf7O1O2O4O4O3pB0127pB0126f0O1i2:1nn0112:01021112611126f0O1pB2127pB212:Q1;Q1<Q10Q10Q1=Q11Q1>Q1?O1Q1?Q1>Q1?O1Q1@f4f3O2Q1CQ1?O1Q1FQ1HQ1IQ1Jn0112000051012110122201221231012400S1tQ1FO3Q11Q17Q1Lf0O1Q1Lf3O1O3S1uO2pB0125O2Q1<Q10Q10Q11Q1>Q1?O1Q1tQ1NO3pB0125O2O2eQ13Q14Q15f2O1O1O1f1O6Q1;Q1<Q10Q10Q1=Q11Q1>Q1?O1Q1?Q1>Q1?O1g01YJf4f3O2Q1CQ1?O1Q1FQ1HQ1IQ1Jn0112000051012110122201221231012400S1vQ1FO3Q1uO2pB0125O2Q1<Q10Q10Q11Q1>Q1?O1Q1vQ1NO3pB0125O2O2eQ1;Q1<Q10Q10Q1=Q11Q1>Q1?O1g01Zng01\Rg01]1O1f4f3O3S1wQ1FO3Q1uO2pB0125O2Q1<Q10Q10Q11Q1>Q1?O1Q1wQ1NO3pB0125O2O2ei2;2HdpB012;i2<2HmpB012<i2=1qpB012=i2>1cpB012>o").
Qed.

(* ==========================================================================
   2.  THE entry step.
   ========================================================================== *)

Lemma zr_zl_entry14 : forall z b0 b1 rest obuf put cap,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  (exists q', inf_step14 zr_ic (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap)
              = InfCont q'
      /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists q', inf_step14 zr_ic (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap)
              = InfCont q'
      /\ h_mode (s_hdr (q_st q')) = M_DICTID
      /\ h_havedict (s_hdr (q_st q')) = 0)
  \/ (exists z' dm,
        inf_step14 zr_ic (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap)
        = InfCont (zrq (zr_zist_t M_TYPE dm) z'
                       ([b0; b1] ++ rest) 2 obuf put cap)).
Proof.
  intros z b0 b1 rest obuf put cap Hb0 Hb1.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  assert (Hlen : zlen ([b0; b1] ++ rest) = 2 + zlen rest).
  { rewrite zlen_app. unfold zlen. cbn [length]. lia. }
  unfold inf_step14.
  replace (q_mode (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap))
    with M_HEAD by reflexivity.
  cbv iota.
  unfold inf_HEAD14. cbv zeta.
  replace (h_wrap (s_hdr (q_st (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap))))
    with 5 by reflexivity.
  change (5 =? 0) with false. cbv beta iota.
  match goal with |- context [inf_nb 16 ?br] =>
    replace br with {| br_in := zlist ([b0; b1] ++ rest);
                       br_have := zlen ([b0; b1] ++ rest) - 0;
                       br_next := 0; br_hold := 0; br_bits := 0 |}
      by reflexivity end.
  rewrite inf_nb_pull2 by lia.
  replace (zlist ([b0; b1] ++ rest) 0) with b0 by reflexivity.
  replace (zlist ([b0; b1] ++ rest) (0 + 1)) with b1 by reflexivity.
  cbn [br_hold br_bits br_in br_next br_have].
  replace (Z.land 5 2) with 0 by reflexivity.
  change (0 =? 0) with true. cbn [negb andb].
  replace (Z.land 5 1) with 1 by reflexivity.
  change (1 =? 0) with false. cbn [orb].
  match goal with |- context [if negb (?T =? 0) then _ else _] =>
    destruct (Z.eqb_spec T 0) as [EF|EF] end.
  2:{ cbn [negb]. left. eexists. split; [reflexivity | reflexivity]. }
  cbn [negb].
  match goal with |- context [if negb (?C =? Z_DEFLATED) then _ else _] =>
    destruct (Z.eqb_spec C Z_DEFLATED) as [EC|EC] end.
  2:{ cbn [negb]. left. eexists. split; [reflexivity | reflexivity]. }
  cbn [negb]. cbv zeta.
  replace (w_wbits (s_win (q_st (zrq zr_zi0 z ([b0; b1] ++ rest) 0 obuf put cap))))
    with 15 by reflexivity.
  change (15 =? 0) with false. cbv beta iota.
  match goal with |- context [if ?T1 || ?T2 then _ else _] =>
    destruct (T1 || T2) eqn:EW end.
  { left. eexists. split; [reflexivity | reflexivity]. }
  match goal with |- context [if Z.land ?H 512 =? 0 then M_TYPE else M_DICTID] =>
    destruct (Z.eqb_spec (Z.land H 512) 0) as [ED|ED] end.
  - (* M_TYPE: the pass arm *)
    right; right. do 2 eexists.
    f_equal.
    lazy [qmode qcheck qset_br qset_st qset_z set_mode set_flags
          set_dmax set_wbits br_initbits zrq zr_zist_t zr_zi0
          q_st q_z q_br q_ob q_in q_out q_ret
          br_in br_have br_next br_hold br_bits
          s_hdr s_win s_cur s_tab s_bld s_hold s_bits
          h_mode h_last h_wrap h_havedict h_flags h_dmax h_check h_total
          h_head].
    f_equal; first [reflexivity | lia | f_equal; first [reflexivity | lia]].
  - (* M_DICTID: FDICT set *)
    right; left. eexists. split; [reflexivity|].
    split; reflexivity.
Qed.

