(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Chunk ZBitsOut BwStream Trees CbFold Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZReproL0 SwTally
  SwWin SwEv SwStep G3Event ZRepro ZReproG6A ZReproG6H ZReproG6I ZReproG6J
  ZReproG6K.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproG6L () := "I47Corelib4Init9Datatypes4list00I89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv7FlushEv00C47Corelib4Init9Datatypes8list_indI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00I47Corelib7Numbers7BinNums1Z00C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6SwStep7EvChainI47Corelib5Lists7ListDef6Forall00C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6L<EvStepBudgetI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk4zlenC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01I47Corelib4Init9Datatypes4prod00I46Stdlib;setoid_ring<Ring_polynom5PExpr00K47Corelib4Init9Datatypes4list02C46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK46Stdlib;setoid_ring<Ring_polynom5PExpr04K47Corelib7Numbers7BinNums8positive03K46Stdlib;setoid_ring<Ring_polynom5PExpr06K47Corelib7Numbers7BinNums8positive02K47Corelib4Init5Logic4True01K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listK47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremI46Stdlib;setoid_ring<Ring_polynom3Mon00I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring<Ring_polynom:norm_substI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees5ts_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate4d_tsC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv4fe_sC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate6zs_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate6d_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate;zs_availoutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate@flush_block_onlyC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv7fe_lastC47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7f_equalC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6K6cb_totC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6A5ceil8C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv6fe_endC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv8fe_startK47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes6option02".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  The per-event step (= flush_block_only_acct's conclusion), and the
       availout-drain fold.
   ========================================================================== *)

Definition EvStepBudget (ev : FlushEv) : Prop :=
  let s := fe_s ev in
  let s' := flush_block_only (fe_last ev) s in
  cb_tot (ts_bw (d_ts s)) (zs_out (d_strm s))
    <= cb_tot (ts_bw (d_ts s')) (zs_out (d_strm s'))
  /\ ceil8 (cb_tot (ts_bw (d_ts s')) (zs_out (d_strm s')))
     <= ceil8 (cb_tot (ts_bw (d_ts s)) (zs_out (d_strm s)))
        + 8 * (fe_end ev - fe_start ev) + 40
  /\ fe_start ev <= fe_end ev
  /\ zs_availout (d_strm s')
     = zs_availout (d_strm s)
       - (zlen (zs_out (d_strm s')) - zlen (zs_out (d_strm s)))
  /\ zlen (zs_out (d_strm s)) <= zlen (zs_out (d_strm s')).

(** [EvStepBudget] is stronger than part K's [EvBudget]. *)
Lemma evstep_to_evbudget : forall ev, EvStepBudget ev -> EvBudget ev.
Proof.
  intros ev (H1 & H2 & H3 & _ & _). unfold EvBudget. tauto.
Qed.

(** The availout-drain fold: [avail_out] falls by exactly the emitted
    bytes, and output only grows. *)
Lemma evchain_avo : forall evs bw out avo bw' out' avo',
  EvChain evs bw out avo bw' out' avo' ->
  Forall EvStepBudget evs ->
  avo' = avo - (zlen out' - zlen out) /\ zlen out <= zlen out'.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZReproG6L ()) [] "p%1p%2p%3p'2g0000S10g000PS11O1g001eQ11Q10Q11O1g002GS12Q10g003iS13O1Q13Q12Q10Q13O1Q13g004GS14f6f5f4f3f2f1f0O7g005\S15Q11g006=S16f7O3g007ZS17g0085S18Q13f2g008OS19f5Q19g008lS1:f3O1Q1:f6O1O2O2O3g00:KS1;Q1:f6O1Q1:f3O1O2O2pB1000pB1000i204avo'pB1120i214out'pB1121i223bw'pB1122i233avopB1123i243outpB1124i252bwpB1125S1<i263evspB0126Q12Q10Q13O1Q13Q12Q10Q13O1Q13Q14g00:gS1=Q11O1f5f4f3f2f1f0O7Q15Q11Q16Q1=Q11O1O3Q17Q18Q12f4f7O3Q17Q18Q10Q13O1f3f6O3Q18Q13f2f5O3O2Q17Q18Q13f3Q19f6Q19Q1:f4O1Q1:f7O1O2O2O3Q1;Q1:f7O1Q1:f4O1O2O2S1>f1Q18Q12f6f9O3Q17Q18Q10Q13O1f6f9O3Q18Q13f5f8O3O2Q17Q18Q10Q13O1f7f:O3Q18Q13f6f9O3Q17Q18Q13f7Q19f:Q19Q1:f8O1Q1:f;O1O2O2O3Q1;Q1:f;O1Q1:f8O1O2O2S1?f0Q18Q10Q13O1f9f<O3g00;GS1@Q10Q13O1f=Q10Q13O1Q18Q13f:f=O3Q17Q18Q13f;Q19f>Q19Q1:f1O1Q1:f?O1O2O2O3Q1;Q1:f?O1Q1:f1O1O2O2pB1000pB0121Q18Q13f9f<O3Q1@Q13f=Q13Q17Q18Q13f0Q19f>Q19Q1:f?O1Q1:f?O1O2O2O3Q1;Q1:f?O1Q1:f?O1O2O2pB0120g00;eS1AQ18Q13f=Q19f=Q19Q1:f>O1Q1:f>O1O2O2O3S1BQ1;Q1:f>O1Q1:f>O1O2Q1=g00<@S1Cg00<`S1DQ13O1Q1DQ13O1O2S1EO1S1FQ10Q1EO1S1Gg00=JS1HQ13f>Q1HQ13Q1:f?O1Q1=Q13O1O3O3Q10Q13O1g00=jS1Ig00>YS1Jf0f1g00?HS1KQ13g00@2S1LO2S1Mg00@WS1NQ13Q1MQ1NQ13Q1KQ13g00AAS1OQ1LO1O2S1PQ1PO3O3S1Qg00AfS1Rg00BBS1Sg00B\S1Tg00C<S1UO2S1VQ18Q1Tg00C\Q13g00DMS1Wg00DkS1XQ1LO1g00EIS1Yg00EfS1ZQ19g00FCS1[g00F`S1\g00G=S1]f1O:S1^Q10Q1CQ1CQ13g00G^O2g00HFQ13O1O2O1S1_g00HnS1`Q13Q1\g00ITS1aQ13Q1WQ1XQ1LO1Q1YQ1ZQ19Q1[Q1\Q1]Q1Jf0Q1MO<Q1aQ13Q1WQ1XQ1LO1Q1YQ1ZQ19Q1[Q1\Q1]Q1Jf0Q1QO<O4i273lmppB2127Q1UO3dO7i287fv_listpB2128i298hyp_listpB2129Q1BeQ13Q1=g00JAS1bO1Q10Q1bO1g00JmS1cQ13f1O2g00KKS1dQ13O1g00KiS1eg00LMS1fQ13O1g00M8S1gg00MWS1hQ1hg00N7S1ig00NWS1jQ13g00OBS1kQ13Q1LO2S1lg00OeS1mQ1lO4g00PLS1nO7g00PlQ1fQ13O1Q1iO2S1og00QNf0f2Q1VQ18Q1Tg00R@f0f2O2Q1UO3dg00RlQ13Q1Wf1O3O4S1pi2:4__ffpB212:i2;8__varmappB212;i2<5__witpB212<i2=4__x1pB012=Q13Q1;f0f0O2pB112=f0Q1:f?O1O1i2>7__arithpB212>O4f:f0O6i2?1HpB012?f:f0O6pB012?f1f0O2n2001000000121000000pB012?pB012?f1f0O2n2001000000121000000i2@3HFapB012@i2A3HChpB012ApB0120pB0121pB0122pB0123pB0124pB0125Q11Q10Q11O1Q1<Q12Q10Q13O1Q13Q12Q10Q13O1Q13Q14Q1HQ11f8f7O3f5f4f3f2f1f0O7Q15Q11Q16Q1HQ11f9f8O3O3Q17Q18Q12g00SKS1qg00TkS1rg00VLS1sf:O1O1O1f7O3Q17Q18Q10Q13O1g00W\S1tg00Y?S1uQ1sf:O1O1S1vO1f6O3Q17Q18Q13g00ZbS1wQ1vO1f5O3Q14f9Q1qQ1rg00\JS1xg00^7S1yf:O1Q1sf:O1O2S1zO1O1Q1tQ1uQ1zO1S1{O1Q1wQ1{O1f4f3f2O7O2O2Q1>f1Q18Q12Q1qQ1rQ1sf<O1O1O1f9O3Q17Q18Q10Q13O1Q1tQ1uQ1sf=O1O1S1|O1f9O3Q17Q18Q13Q1wQ1|O1f8O3Q14f<Q1qQ1rQ1xQ1yf=O1Q1sf=O1O2S1}O1O1Q1tQ1uQ1}O1S1~O1Q1wQ1~O1f7f6f5O7O2O2Q17Q18Q10Q13O1Q1tQ1uQ1sf>O1O1S20O1f:O3Q17Q18Q13Q1wQ20O1f9O3Q14f=Q1qQ1rQ1xQ1yf>O1Q1sf>O1O2S21O1O1Q1tQ1uQ21O1S22O1Q1wQ22O1f8f7f6O7O2Q1?f0Q18Q10Q13O1Q1tQ1uQ1sf@O1O1O1f<O3Q17Q18Q13Q1wQ1uQ1sfAO1O1O1f<O3Q14f@Q1qQ1rQ1xQ1yfAO1Q1sfAO1O2S23O1O1Q1tQ1uQ23O1S24O1Q1wQ24O1f;f:f9O7O2Q17Q18Q13Q1wQ1uQ1sfBO1O1O1f=O3Q14fAQ1qQ1rQ1xQ1yfBO1Q1sfBO1O2S25O1O1Q1tQ1uQ25O1S26O1Q1wQ26O1f<f;f:O7Q17Q18Q13f;Q19f>Q19Q1:f<O1Q1:f?O1O2O2O3Q1;Q1:f?O1Q1:f<O1O2O2f0Q18Q13Q1wQ1uQ1sfDO1O1O1f?O3Q14fDQ1qQ1rQ1xQ1yfEO1Q1sfEO1O2S27O1O1Q1tQ1uQ27O1S28O1Q1wQ28O1f?f>f=O7Q15Q11Q16Q18Q10Q11O1f1Q1HQ11fHfGO3S29O3Q17Q18Q13fAQ19fDQ19Q1:fBO1Q1:fEO1O2O2O3Q1;Q1:fEO1Q1:fBO1O2O2S2:pB1000f<Q18Q10Q11O1Q1=Q11O1Q1HQ11fFfEO3S2;O3Q18Q10Q11O1Q1=Q11O1Q1HQ11fGfFO3S2<O3g00_JS2=Q10Q11O1Q1=Q11O1Q10Q11O1Q10Q11p-0f0g00_fg00`BS2>i2B1ln10112B00020020000000i2C1epB012CQ1RQ29f0O6Q2>g00`_Q2:f0O2i2D2H0pB212DpB012?f0O1pB012?Q11Q10Q11O1Q16f1O1Q15Q11Q16f1O3S2?Q18Q10Q11O1Q1HQ11f3f2O3Q1HQ11fNfMO3O3Q18Q10Q11O1Q1HQ11f4f3O3Q1HQ11fOfNO3O3g00a>S2@Q10Q11O1Q10Q11O1Q10Q11O1Q10Q11Q10Q11O1f0f5f0i2E1fn10112B0002002012E12BpB012CQ1HQ11f5f4O3Q1HQ11fPfOO3f0O6Q18Q10Q11O1f4fOO3Q2@Q10Q11O1Q11Q10Q11O1Q10Q11Q11f0f7f1n10112B0002002012E12BpB012CQ1HQ11f6f5O3Q1HQ11fQfPO3f1O6Q18Q11f6fQO3Q18Q11f7fRO3f0Q18Q11f8fSO3Q1@Q11fTQ11Q18Q10Q11O1f9fTO3S2AQ16f1O1Q15Q11Q16f;O3Q17Q18Q13fPQ19fSQ19Q1:fQO1Q1:fTO1O2O2O3Q1;Q1:fTO1Q1:fQO1O2O2i2F4HFa'pB112Fi2G2HBpB112GpB1000pB012EQ18Q10Q11O1f8fSO3f0Q2AQ1@Q10Q11O1fUQ10Q11O1Q16fWO1Q2?Q17Q18Q13fQQ19fTQ19Q1:fRO1Q1:fUO1O2O2O3Q1;Q1:fUO1Q1:fRO1O2O2S2BpB112FpB112GpB012BQ16fVO1Q15Q11Q16fVO3Q17Q1;g00a[S2CQ1qQ1rQ1sfXO1O1O1Q1tQ1uQ1sfXO1O1S2DO1S2EO2S2FQ2CQ1qQ1rQ1xQ1yfXO1Q1sfXO1O2S2GO1O1Q1tQ1uQ2GO1S2HO1S2IO2S2JO2Q17Q1;g00c2S2KQ2JO1Q1YQ1YQ2KQ2FO1Q1ZQ1XQ1OQ1OQ1OQ1LO1O1S2LO1O1S2MQ19g00dHS2NfXO1g00eZS2OfXO1O2O2O2Q1XQ1OQ1OQ1Og00fnS2PQ1OQ1LO1O1O1O1O1O1S2QO2O2Q17Q1;Q2OfXO1Q2NfXO1O2Q17Q18Q13Q1wQ2HO1Q19Q1wQ2DO1Q19Q1:Q2IO1S2RQ1:Q2EO1S2SO2O2O3Q1;Q2SQ2RO2O2O2O2Q2Bf1Q1;Q2CQ1qQ1rQ1sfZO1O1O1Q1tQ1uQ1sfZO1O1O1O2Q2CQ1qQ1rQ1xQ1yfZO1Q1sfZO1O2S2TO1O1Q1tQ1uQ2TO1O1O2O2Q17Q1;Q2KQ2CQ1qQ1rQ1xQ1yf[O1Q1sf[O1O2S2UO1O1Q1tQ1uQ2UO1S2VO1S2WO2O1Q1YQ1YQ2KQ2CQ1qQ1rQ1sf[O1O1O1Q1tQ1uQ1sf[O1O1S2XO1S2YO2O1Q1ZQ2MQ19Q2Nf[O1Q2Of[O1O2O2O2Q2QO2O2Q17Q1;Q2Of[O1Q2Nf[O1O2Q17Q18Q13Q1wQ2VO1Q19Q1wQ2XO1Q19Q1:Q2WO1S2ZQ1:Q2YO1S2[O2O2O3Q1;Q2[Q2ZO2O2O2O2Q17Q1;Q2KQ2CQ1qQ1rQ1xQ1yf\O1Q1sf\O1O2S2\O1O1Q1tQ1uQ2\O1S2]O1S2^O2O1Q1YQ1YQ2KQ2CQ1qQ1rQ1sf\O1O1O1Q1tQ1uQ1sf\O1O1S2_O1S2`O2O1Q1ZQ2MQ19Q2Nf\O1Q2Of\O1O2O2O2Q2QO2O2Q17Q1;Q2Of\O1Q2Nf\O1O2Q17Q18Q13Q1wQ2]O1Q19Q1wQ2_O1Q19Q1:Q2^O1S2aQ1:Q2`O1S2bO2O2O3Q1;Q2bQ2aO2O2O2Q17Q18Q13fUQ19fXQ19Q1:fVO1Q1:fYO1O2O2O3Q1;Q1:fYO1Q1:fVO1O2O2f0Q1;Q2KQ2CQ1qQ1rQ1xQ1yf^O1Q1sf^O1O2S2cO1O1Q1tQ1uQ2cO1O1O2O1Q1YQ1YQ2KQ2CQ1qQ1rQ1sf^O1O1O1Q1tQ1uQ1sf^O1O1O1O2O1Q1ZQ2MQ19Q2Nf^O1Q2Of^O1O2O2O2Q2QO2O2Q17Q1;Q2Of_O1Q2Nf_O1O2Q17Q18Q13Q1wQ1uQ1xQ1yf_O1Q1sf_O1O2O1S2dO1Q19Q1wQ1uQ1sf_O1O1S2eO1Q19Q1:Q1tQ2dO1O1S2fQ1:Q1tQ2eO1O1S2gO2O2O3Q1;Q2gQ2fO2O2O2Q17Q1;Q2Of`O1Q2Nf`O1O2Q17Q18Q13Q1wQ1uQ1xQ1yf`O1Q1sf`O1O2O1S2hO1Q19Q1wQ1uQ1sf`O1O1S2iO1Q19Q1:Q1tQ2hO1O1S2jQ1:Q1tQ2iO1O1S2kO2O2O3Q1;Q2kQ2jO2O2Q17Q18Q13fYQ19f\Q19Q1:fZO1Q1:f]O1O2O2O3Q1;Q1:f]O1Q1:fZO1O2O2f0Q1;Q2OfbO1Q2NfbO1O2Q17Q18Q13Q1wQ1uQ1xQ1yfcO1Q1sfcO1O2O1S2lO1Q19Q1wQ1uQ1sfcO1O1S2mO1Q19Q1:Q1tQ2lO1O1S2nQ1:Q1tQ2mO1O1S2oO2O2O3Q1;Q2oQ2nO2O2Q17Q18Q13Q1wQ1uQ1xQ1yfdO1Q1sfdO1O2O1S2pO1Q19Q1wQ1uQ1sfdO1O1S2qO1Q19Q1:Q1tQ2pO1O1S2rQ1:Q1tQ2qO1O1S2sO2O2O3Q1;Q2sQ2rO2Q17Q18Q13f]Q19f`Q19Q1:f^O1Q1:faO1O2O2O3Q1;Q1:faO1Q1:f^O1O2O2f0Q18Q13Q1wQ1uQ1xQ1yffO1Q1sffO1O2O1S2tO1Q19Q1wQ1uQ1sffO1O1S2uO1Q19Q1:Q1tQ2tO1O1Q1:Q1tQ2uO1O1O2O2O3Q1;Q1:Q1tQ1uQ1sfgO1O1O1O1Q1:Q1tQ1uQ1xQ1yfgO1Q1sfgO1O2O1O1O1O2ffQ1qQ1rQ1xQ1yfhO1Q1sfhO1O2S2vO1O1Q1tQ1uQ2vO1S2wO1S2xQ1wQ2wO1S2yfbfaf`fRf@O8Q17Q18Q13f`Q19Q2yQ19Q1:faO1Q1:Q2xO1S2zO2O2O3Q1;Q2zQ1:faO1O2O2Q17Q18Q13faQ19Q1wQ1uQ1xQ1yfiO1Q1sfiO1O2O1S2{O1Q19Q1:fbO1Q1:Q1tQ2{O1O1S2|O2O2O3Q1;Q2|Q1:fbO1O2Q17Q18Q13fbQ19feQ19Q1:fcO1Q1:ffO1O2O2O3Q1;Q1:ffO1Q1:fcO1O2O2f0Q18Q13fcQ19Q1wQ1uQ1xQ1yfkO1Q1sfkO1O2O1S2}O1Q19Q1:fdO1Q1:Q1tQ2}O1O1O2O2O3Q1;Q1:Q1tQ1uQ1xQ1yflO1Q1sflO1O2O1O1O1Q1:feO1O2Q2=Q10Q13O1Q1tQ1uQ1sfmO1O1S2~O1S30Q10Q13O1Q17Q18Q13ffQ19fiQ19Q1:fgO1Q1:f0O1O2O2O3Q1;Q1:f0O1Q1:fgO1O2O2pB0124Q2=Q13Q1wQ2~O1S31Q13Q17Q18Q13ffQ19f0Q19Q1:fgO1Q1:Q1tQ1uQ1sfnO1O1S32O1O1S33O2S34O2O3Q1;Q33Q1:fgO1O2O2pB0123Q1AQ18Q13feQ19Q31Q19Q1:ffO1Q1:Q30O1S35O2O2S36O3Q1;Q35Q1:ffO1O2Q1@Q13Q19Q1wQ1uQ1xQ1yfmO1Q1sfmO1O2O1S37O1S38Q19Q1:ffO1Q1:Q1tQ37O1O1S39O2S3:O2Q13Q18Q13f0Q19Q1wQ32O1S3;Q34O2S3<O3pB0120Q1@Q13Q19Q31Q19Q39Q35O2O2S3=Q13Q18Q13Q19f0Q19Q1:fgO1Q1:Q1tQ1uQ1xQ1yfnO1Q1sfnO1O2O1O1O1S3>O2O2Q3<O3i2H1zpB012HQ1FQ1GQ1HQ13Q3;Q1HQ13Q3>Q1HQ13Q33Q1HQ13Q1:fgO1Q1=Q13O1O3O3O3O3Q10Q13O1Q1IQ1Jf0f1Q1NQ13Q1NQ13Q1MQ1NQ13Q1PQ1KQ13Q2PQ1LO1O2S3?O3O3Q1NQ13Q1KQ13Q2LO2S3@Q1PO3O3S3AQ1NQ13Q1MQ1NQ13Q3@Q3?O3O3S3BQ1RQ1VQ18Q1TQ1^Q1_Q1`Q13Q1\Q1aQ13Q1WQ1XQ1LO1Q1YQ1ZQ19Q1[Q1\Q1]Q1Jf0Q3AO<Q1aQ13Q1WQ1XQ1LO1Q1YQ1ZQ19Q1[Q1\Q1]Q1Jf0Q3BO<O4pB2127Q1UO3dO7pB2128pB2129Q18Q13Q19Q3=Q3:O2Q36O3eQ38f6O6fef1O6Q13Q13Q13Q1HQ1bg00gSg00h?S3CQ13g00hhS3DQ13g00iQS3EQ3Eg00j0S3FO1O1O2Q3CQ13Q3DQ13Q3EQ3FO1O2Q3DQ13Q3FO2O3O3g00jOO2Q1=Q1bO1O3Q10Q1bO1g00k;S3GQ13Q3GQ13g00kYS3HQ13O1f2Q1cQ13f3O2O4f1Q3HQ13O1O4Q1dQ13O1g00l7S3IQ1fQ13O1Q1gQ1hQ1hQ1iQ1eQ1fQ13O1Q1gQ1hQ1hQ1iQ1jQ13Q1kQ13Q1OQ2PQ1LO1O1O2S3JQ1mQ1kQ13Q1OQ1LO1O2S3KO4Q1nO7g00l[S3LQ1hO1Q3IQ1fQ13O1Q1gQ1hQ1hQ1iQ1eQ1fQ13O1Q1gQ1hQ1hQ1iQ1jQ13Q1lQ1mQ3JO4Q1nO7Q3LQ1hO1Q1eQ1fQ13O1Q1gQ1hQ1hQ1iQ1jQ13Q1lQ1mQ3KO4Q1nO7O8O8Q1oQ1ppB212:pB212;pB212<pB012=i2I4__x2pB012Ii2J4__x3pB012JQ13Q13Q13Q1;f2f1O2Q1;f1f3O2Q1;f2f3O2pB1000pB1000pB112=pB112IpB112Jf0Q3>Q1:fgO1Q33f1f6O5pB212>O4fhfXO6fif\O6i2K5IHoutpB012Ki2L5IHavopB012Lf1f0O2n2001000000121000000i2M1apB212Mi2N5HBoutpB012Ni2O5HBavopB012Of1f0O2n2001000000121000000pB012?i2P3_H1pB012Pf1f0O2n2011000000121000000pB012?i2Q3_H0pB012Qf1f0O2n2111000000121000000pB012?i2R2_HpB012Rf1f0O2n2011000000121000000pB012FpB012Gf:f0O6pB212?i2S5Eevs0pB012Sf9f0O6pB212?i2T4Eev0pB012Tf0O1pB212?f0O1pB212?pB012Tf0f2f1O3pB012?pB012FpB012Gi2U4evs0pB012Ui2V3ev0pB012Vf3f2f1f0O4i2W1xn200212B0000002014112W12B000000Q10Q11O1Q18Q10Q11O1f0Q2<O3Q17Q18Q13f@Q19fCQ19Q1:fAO1Q1:fDO1O2O2O3Q1;Q1:fDO1Q1:fAO1O2O2pB1000pB012BQ2;O1f0Q1SQ10Q11O1Q2<O2O1pB212?i2X4HCh'pB012Xi2Y4HavopB012Yf1f0O2n2001000000121000000pB012?i2Z4HoutpB012Zf1f0O2n2001000000121000000pB012?i2[3HbwpB012[f1f0O2n2011000000121000000pB012@pB012ApB0120pB0121pB0122pB0123pB0124pB0125i2\2IHpB012\pB0126i2]2evpB012]f0O5pB0126o").
Qed.

(* ==========================================================================
   2.  The bridge: part J discharges EvStepBudget from the walk facts.
   ========================================================================== *)

Lemma flush_from_acct : forall g wrap done ev,
  EvOk g wrap done ev ->
  0 < dg_level g -> dg_strategy g = 0 -> dg_sym_end g <= 49149 ->
  bwv (ts_bw (d_ts (fe_s ev))) ->
  0 <= zs_availout (d_strm (fe_s ev)) ->
  0 <= ls_blockstart (d_ls (fe_s ev)) ->
  ts_optlen (d_ts (fe_s ev)) = 0 ->
  ts_statlen (d_ts (fe_s ev)) = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount (d_ts (fe_s ev)) b = 0) ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees (d_ts (fe_s ev)) TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees (d_ts (fe_s ev)) TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees (d_ts (fe_s ev)) TK_D) i) ->
  EvStepBudget ev.
Proof.
  intros g wrap done ev HE Hlev Hstrat Hsend Hbwv Havo Hbs Hol Hsl Hbl
         HblZ HnnL HnnD.
  destruct (flush_block_only_acct g wrap done ev HE Hlev Hstrat Hsend Hbwv
              Havo Hbs Hol Hsl Hbl HblZ HnnL HnnD)
    as (Hm & Hc & Hbwv' & Havorel & Hgrow & _).
  (* EvOk gives the span equation [fe_start <= fe_end] *)
  destruct HE as (_ & _ & _ & _ & _ & _ & Hspan & _).
  unfold EvStepBudget, cb_tot.
  unfold tot_bits, zbw in Hm, Hc.
  repeat split.
  - exact Hm.
  - exact Hc.
  - lia.
  - exact Havorel.
  - exact Hgrow.
Qed.

(* ==========================================================================
   3.  The bound-fit capstone (NeedMore refutation), conditional.
   ========================================================================== *)

Section BoundFit.

  Variable x : list Z.
  Variable evs : list FlushEv.
  Variable bw0 bwf : BW.
  Variable out0 outf : list Z.
  Variable avo0 avof : Z.

  (** input under the driver cap ([ZR_Input]'s size clause) *)
  Hypothesis Hx : 0 <= zlen x < ZR_MAX_INPUT.

  (** the walk's output ledger, from the body start to the last block *)
  Hypothesis Hchain : EvChain evs bw0 out0 avo0 bwf outf avof.
  (** the input position the last block reached (= |zs_done| there); in the
      final-block arm it equals [zlen x], in the NeedMore arm a prefix *)
  Variable T : Z.
  Hypothesis HT : 0 <= T <= zlen x.
  (** the walk's input ledger: blocks tile the consumed prefix *)
  Hypothesis Htile  : EvTile evs 0 T.
  (** the per-event budget (part J discharges each) *)
  Hypothesis Hbudget : Forall EvStepBudget evs.
  (** block count: full blocks cover >= 16383 input bytes (walk fact) *)
  Hypothesis Hblocks : Z.of_nat (length evs) <= zr_hnblocks (zlen x).

  (** the body starts on a drained writer at the two zlib-header bytes,
      with [avail_out] the bound minus those two bytes *)
  Hypothesis Hout0 : zlen out0 = 2.
  Hypothesis Hbw0  : zbits bw0 = 0.
  Hypothesis Havo0 : avo0 = zr_deflate_bound 15 (zlen x) - 2.

  (** THE BOUND FITS: the last block leaves >= 4 output bytes — exactly the
      zlib trailer's room — so the walk never exits [NeedMore]. *)
  Theorem zr_bound_fits : 4 <= avof.
  Proof.
    set (B := zr_deflate_bound 15 (zlen x)) in *.
    pose proof (zlen_nonneg x) as Hxn.
    (* the whole-run ceil8 bound (part K) *)
    destruct (evchain_ceil8 evs bw0 out0 avo0 bwf outf avof 0 T
                Hchain Htile
                (Forall_impl _ evstep_to_evbudget Hbudget))
      as [_ Hceil].
    (* the availout drain (this file) *)
    destruct (evchain_avo evs bw0 out0 avo0 bwf outf avof Hchain Hbudget)
      as [Havof Hgrow].
    (* start potential is exactly 16 *)
    assert (Hstart : cb_tot bw0 out0 = 16)
      by (unfold cb_tot; rewrite Hout0, Hbw0; reflexivity).
    rewrite Hstart in Hceil.
    replace (ceil8 16) with 16 in Hceil by reflexivity.
    (* the room lemma (part I), scaled by 8 *)
    pose proof (zr_room_bound (zlen x) Hx) as Hroom.
    unfold zr_hnblocks in Hblocks, Hroom.
    fold B in Hroom.
    (* 8 * |outf| <= cb_tot bwf outf <= ceil8(cb_tot bwf outf) *)
    pose proof (ceil8_ge (cb_tot bwf outf)) as Hcg.
    pose proof (zbits_nonneg bwf) as Hbf.
    assert (Hcb : 8 * zlen outf <= cb_tot bwf outf)
      by (unfold cb_tot; lia).
    (* chain the inequalities: |outf| <= B - 4 *)
    assert (Houtf : zlen outf <= B - 4).
    { assert (Hbnd : 8 * zlen outf
                     <= 16 + 8 * (zlen x - 0) + 40 * Z.of_nat (length evs))
        by lia.
      assert (Hblk8 : 40 * Z.of_nat (length evs)
                      <= 40 * (zlen x / 16383 + 1)) by lia.
      lia. }
    (* avof = B - |outf| >= 4 *)
    rewrite Havof, Hout0, Havo0. fold B. lia.
  Qed.

  (** ...hence the [NeedMore] arm (exported with [avail_out = 0]) is
      contradictory: the harness's bound-violation path is dead. *)
  Corollary zr_needmore_refuted : avof = 0 -> False.
  Proof. intro H0. pose proof zr_bound_fits. lia. Qed.

End BoundFit.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Print Assumptions zr_bound_fits.
Print Assumptions zr_needmore_refuted.
Print Assumptions flush_from_acct.
Print Assumptions evchain_avo.
Unset Printing All.
