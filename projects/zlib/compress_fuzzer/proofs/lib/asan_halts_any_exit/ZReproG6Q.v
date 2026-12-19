(* SPDX-License-Identifier: MIT *)
(** * ZReproG6Q — the seams, CLOSED: ZR_BoundSeam + ZR_SpanSeam, zlib and gzip.


    The emitter's snapshot packs carry everything the discharges need
    (hoisted tile, ZRTreeInv at every snapshot, Forall EvSnapOk,
    dg_max_dist = 32506).  This file assembles the proved pieces into the
    four seam propositions themselves:

      zr_boundseam_holds   : ZR_BoundSeam      (zlib,  4 <= availout)
      zr_gzboundseam_holds : ZR_GzBoundSeam    (gzip,  8 <= availout)
      zr_spanseam_holds    : ZR_SpanSeam       (zlib)
      zr_gzspanseam_holds  : ZR_GzSpanSeam     (gzip)

    With emitter_face_modulo3 / emitter_face_gz_modulo3, the emitter
    faces are conditional on ZR_StaleSeam ONLY (see ZReproScanR).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Chunk ZBitsOut BwStream Trees CbFold Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import ZReproL0 SwTally
  SwWin SwEv SwStep G3Event ZRepro ZReproG6A ZReproG6I ZReproG6J ZReproG6K
  ZReproG6L ZReproG6N ZReproG6O ZReproG6P ZREmitBody ZREmitFace ZRGzFace ZREvSnap
  ZRSnapGlue ZRTreeState.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproG6Q () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4list00I89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4SwEv7FlushEv00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4SwEv4EvOkC56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk8dg_levelI47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk;dg_strategyC56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk:dg_sym_endK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A3bwvC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5ts_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate4d_tsC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4SwEv4fe_sC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate;zs_availoutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6d_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9ts_optlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_statlenI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees:ts_blcountI47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6t_freqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8ts_treesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5TK_BLC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5t_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4TK_LC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4TK_DI47Corelib5Lists7ListDef6Forall00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees3Tok00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6N:tok_far_okC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4SwEv7fe_toksC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate=ls_blockstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate4d_lsC56Stdlib6ZArith6BinInt1Z3subC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4SwEv6fe_endC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4SwEv8fe_startC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6NDflush_from_acct_fullC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6L<EvStepBudgetC56Stdlib6ZArith6BinInt1Z;le_gt_casesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate@flush_block_onlyC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4SwEv7fe_lastC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6JEflush_block_only_acctC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A8tot_bitsC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A5ceil8C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6A3zbwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk4zlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Deflate6zs_outK47Corelib4Init5Logic3and01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ZReproG6NJflush_block_only_acct_none".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Small folds: extent >= token count; tile splitting and counting.
   ========================================================================== *)

Lemma toks_ext_ge_len : forall toks,
  cEnc toks -> Z.of_nat (length toks) <= toks_ext toks.
Proof.
  induction toks as [|t r IH]; intro He; cbn [toks_ext length].
  - lia.
  - inversion He as [|? ? Ht Hr]; subst.
    pose proof (tok_ext_pos t Ht). pose proof (IH Hr).
    rewrite Nat2Z.inj_succ. lia.
Qed.

(** A full (non-last) block spans at least 16383 bytes: the tally is at
    its memLevel-8 cap and every token covers at least one byte. *)
Lemma evsnap_min_span : forall g wrap done ev,
  EvOk g wrap done ev ->
  dg_sym_end g = 49149 ->
  (fe_last ev = 0 -> ts_symnext (d_ts (fe_s ev)) = dg_sym_end g) ->
  fe_last ev = 0 ->
  16383 <= fe_end ev - fe_start ev.
Proof.
  intros g wrap done ev HE Esym Hsn Hl0.
  destruct HE as (_ & _ & Hbuf & _ & Henc & _ & Hspan & Hend
                  & Hres & _ & _ & _).
  pose proof (buftoks_extent _ _ _ _ Hbuf) as Hext.
  rewrite (Hsn Hl0), Esym in Hext.
  pose proof (resolve_length (fe_toks ev)
                (firstn (Z.to_nat (fe_start ev)) done)
                (firstn (Z.to_nat (fe_end ev)) done) Henc Hres) as RL.
  rewrite !g6_zlen_firstn in RL by lia.
  pose proof (toks_ext_ge_len (fe_toks ev) Henc).
  lia.
Qed.

Lemma evtile_split : forall l1 l2 a c,
  EvTile (l1 ++ l2) a c -> exists b, EvTile l1 a b /\ EvTile l2 b c.
Proof.
  induction l1 as [|ev r IH]; intros l2 a c HT.
  - exists a. split; [reflexivity | exact HT].
  - cbn [app EvTile] in HT. destruct HT as [Ha HT'].
    destruct (IH l2 (fe_end ev) c HT') as (b & H1 & H2).
    exists b. split; [split; [exact Ha | exact H1] | exact H2].
Qed.

Lemma evtile_full_count : forall evs a b,
  EvTile evs a b ->
  Forall (fun ev => 16383 <= fe_end ev - fe_start ev) evs ->
  a + 16383 * Z.of_nat (length evs) <= b.
Proof.
  induction evs as [|ev r IH]; intros a b HT HF; cbn [EvTile length] in *.
  - lia.
  - destruct HT as [Ha HT'].
    inversion HF as [|? ? Hh Hr]; subst.
    pose proof (IH (fe_end ev) b HT' Hr).
    rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma evtile_nonneg : forall evs a b,
  EvTile evs a b ->
  Forall (fun ev => 0 <= fe_end ev - fe_start ev) evs ->
  a <= b.
Proof.
  induction evs as [|ev r IH]; intros a b HT HF; cbn [EvTile] in *.
  - lia.
  - destruct HT as [Ha HT'].
    inversion HF as [|? ? Hh Hr]; subst.
    pose proof (IH (fe_end ev) b HT' Hr). lia.
Qed.

(* ==========================================================================
   2.  The chain induction: per-event budgets with bwv/avail threading.
   ========================================================================== *)

(** [flush_from_acct_full] plus the two clauses the CHAIN threads. *)
Lemma flush_from_acct_thread : forall g wrap done ev,
  EvOk g wrap done ev ->
  0 < dg_level g -> dg_strategy g = 0 -> dg_sym_end g <= 49149 ->
  bwv (ts_bw (d_ts (fe_s ev))) ->
  0 <= zs_availout (d_strm (fe_s ev)) ->
  ts_optlen (d_ts (fe_s ev)) = 0 ->
  ts_statlen (d_ts (fe_s ev)) = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount (d_ts (fe_s ev)) b = 0) ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees (d_ts (fe_s ev)) TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees (d_ts (fe_s ev)) TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees (d_ts (fe_s ev)) TK_D) i) ->
  Forall tok_far_ok (fe_toks ev) ->
  (ls_blockstart (d_ls (fe_s ev)) < 0 -> 32506 < fe_end ev - fe_start ev) ->
  EvStepBudget ev
  /\ bwv (ts_bw (d_ts (flush_block_only (fe_last ev) (fe_s ev))))
  /\ 0 <= zs_availout (d_strm (flush_block_only (fe_last ev) (fe_s ev))).
Proof.
  ltac2:(KReplay.run1 (kr_t_ZReproG6Q ()) [] "p%1p%2p'2g0000g001OS10g001mQ10O1g002Mg003\f3f2f1f0O4g004fS11g005BS12g005`f4O1O2g007=S13Q10g007Wf5O1Q12O3g0097S14g009Sf6O1g00;2S15g00;PS16g00<5S17Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q17g00<ZS18O1O1S19O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2g00=?S1:g00>MS1;g00?gS1<g00ABS1=f4O1O1O1O1Q14Q12g00BLS1>g00CnS1?Q1=f5O1O1O1O2Q13Q10g00EKQ1<Q1=f6O1O1O1Q12O3Q13Q10g00FiQ1<Q1=f7O1O1O1Q12O3Q10g00HHS1@Q11f0Q12O2Q11Q15Q16Q16Q16Q18O1O1O1S1AO1f0O2O2Q13Q10g00HbQ1<Q1=f:O1O1f1O2Q12O3pB1000i201bpB1120Q10g00JAS1BQ14Q12f0O2Q11f0Q15Q16Q16Q17Q17Q18O1O1S1CO1O1O1O2O2Q13Q10g00J\g00L7S1DQ1<Q1=f;O1O1S1Eg00MTO2f1O2Q12O3pB1000i211vpB1121Q10Q14Q12g00NnS1FQ1DQ1Eg00PHO2f0O2O2i221ipB1122Q10Q14Q12Q1FQ1DQ1<Q1=f<O1O1g00QaO2f0O2O2pB1122g00S:g00S[g00U5g00VJf<O1O3Q11g00WWS1Gg00Y;S1HQ1=f=O1O1O1Q12O2Q11Q15Q17Q16Q17Q16Q16Q16Q16Q16Q17Q16Q16Q1AO1O1O1O1O1O1O1O1O1O1O1O1g00ZVS1Ig00[3S1Jf>O1g00\?S1Kf>O1O2O2pB1000g00]MfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OBg00^lS1Lf>O1g00`CQ12Q1GQ1HQ1=f?O1O1O1S1MO2Q1@Q14Q12Q1MO2Q11Q1MQ12O2O2Q1@Q14Q12Q1GQ1HQ1=f@O1O1O1S1NO2Q11Q1NQ12O2Q1BQ1LfAO1Q1BQ1:Q1;Q1<g00`hS1Og00bOS1PfAO1Q1=fAO1O2S1QO1O1O1Q14Q12Q1>Q1?Q1QO1O1O2O2O2f0Q14Q12Q1GQ1HQ1=fAO1O1O1S1RO2g00c\fEfDfCfBfAf@f?f>f=f<f0f;f:f9f8f7f6OAQ1BQ14g00e<S1SQ1=fBO1O1S1TQ1SQ1OQ1PfBO1Q1=fBO1O2S1UO1S1VO2Q1BQ14g00fOS1WQ1VO1g00g_S1XQ1XQ1WQ1TO1g00h<S1YQ15Q17Q1CO1O1S1ZQ1IQ1JfBO1Q1KfBO1O2O2O2Q15Q17Q17Q17Q19O1O1O1O1S1[O2O2Q1BQ1:g00hYS1\Q1UO1O1Q1BQ13Q10Q1>Q1?Q1UO1S1]O1S1^Q1IQ1>Q1?Q1=fBO1O1S1_O1Q1Ig00igS1`g00k@S1aQ1]O1O1S1bQ1`Q1aQ1_O1O1S1cO2O2O3Q1BQ14Q1cQ1bO2Q14Q12Q1^O2O2O2O2O2O2S1dQ1BQ14Q1SQ1=fCO1O1S1eQ1SQ1OQ1PfCO1Q1=fCO1O2S1fO1S1gO2Q1BQ14Q1WQ1gO1Q1XQ1XQ1WQ1eO1Q1YQ1ZQ1IQ1JfCO1Q1KfCO1O2O2O2Q1[O2O2Q1BQ1:Q1\Q1fO1O1Q1BQ13Q10Q1>Q1?Q1fO1S1hO1S1iQ1IQ1>Q1?Q1=fCO1O1S1jO1Q1IQ1`Q1aQ1hO1O1S1kQ1`Q1aQ1jO1O1S1lO2O2O3Q1BQ14Q1lQ1kO2Q14Q12Q1iO2O2O2O2O2Q1BQ1LfDO1Q1BQ1:Q1;Q1<Q1OQ1PfDO1Q1=fDO1O2S1mO1O1O1Q14Q12Q1>Q1?Q1mO1O1O2O2O2f0Q14Q1SQ1=fEO1O1Q1SQ1OQ1PfEO1Q1=fEO1O2O1O2Q1BQ14Q1WQ1SQ1OQ1PfFO1Q1=fFO1O2S1nO1O1Q1XQ1XQ1WQ1SQ1=fFO1O1O1Q1YQ1ZQ1IQ1JfFO1Q1KfFO1O2O2O2Q1[O2O2Q1BQ1:Q1\Q1nO1O1Q1BQ13Q10Q1>Q1?Q1nO1S1oO1S1pQ1IQ1>Q1?Q1=fFO1O1S1qO1Q1IQ1`Q1aQ1oO1O1S1rQ1`Q1aQ1qO1O1S1sO2O2O3Q1BQ14Q1sQ1rO2Q14Q12Q1pO2O2O2O2O2Q1BQ14Q1WQ1SQ1OQ1PfGO1Q1=fGO1O2S1tO1O1Q1XQ1XQ1WQ1SQ1=fGO1O1O1Q1YQ1ZQ1IQ1JfGO1Q1KfGO1O2O2O2Q1[O2O2Q1BQ1:Q1\Q1tO1O1Q1BQ13Q10Q1>Q1?Q1tO1S1uO1S1vQ1IQ1>Q1?Q1=fGO1O1S1wO1Q1IQ1`Q1aQ1uO1O1S1xQ1`Q1aQ1wO1O1S1yO2O2O3Q1BQ14Q1yQ1xO2Q14Q12Q1vO2O2O2O2Q1BQ1LfHO1Q1BQ1:Q1;Q1<Q1OQ1PfHO1Q1=fHO1O2S1zO1O1O1Q14Q12Q1>Q1?Q1zO1O1O2O2O2f0Q14Q1WQ1SQ1OQ1PfIO1Q1=fIO1O2O1O1Q1XQ1XQ1WQ1SQ1=fIO1O1O1Q1YQ1ZQ1IQ1JfIO1Q1KfIO1O2O2O2Q1[O2O2Q1BQ1:Q1\Q1OQ1PfJO1Q1=fJO1O2S1{O1O1Q1BQ13Q10Q1>Q1?Q1{O1S1|O1S1}Q1IQ1>Q1?Q1=fJO1O1S1~O1Q1IQ1`Q1aQ1|O1O1S20Q1`Q1aQ1~O1O1S21O2O2O3Q1BQ14Q21Q20O2Q14Q12Q1}O2O2O2O2Q1BQ1:Q1\Q1OQ1PfKO1Q1=fKO1O2S22O1O1Q1BQ13Q10Q1>Q1?Q22O1S23O1S24Q1IQ1>Q1?Q1=fKO1O1S25O1Q1IQ1`Q1aQ23O1O1S26Q1`Q1aQ25O1O1S27O2O2O3Q1BQ14Q27Q26O2Q14Q12Q24O2O2O2Q1BQ1LfLO1Q1BQ1:Q1;Q1<Q1OQ1PfLO1Q1=fLO1O2S28O1O1O1Q14Q12Q1>Q1?Q28O1O1O2O2O2f0Q1:Q1\Q1OQ1PfMO1Q1=fMO1O2O1O1Q1BQ13Q10Q1>Q1?Q1OQ1PfNO1Q1=fNO1O2O1S29O1S2:Q1IQ1>Q1?Q1=fNO1O1S2;O1Q1IQ1`Q1aQ29O1O1S2<Q1`Q1aQ2;O1O1S2=O2O2O3Q1BQ14Q2=Q2<O2Q14Q12Q2:O2O2O2Q1BQ13Q10Q1>Q1?Q1OQ1PfOO1Q1=fOO1O2O1S2>O1S2?Q1IQ1>Q1?Q1=fOO1O1S2@O1Q1IQ1`Q1aQ2>O1O1S2AQ1`Q1aQ2@O1O1S2BO2O2O3Q1BQ14Q2BQ2AO2Q14Q12Q2?O2O2Q1BQ1LfPO1Q1BQ1:Q1;Q1<Q1OQ1PfPO1Q1=fPO1O2S2CO1O1O1Q14Q12Q1>Q1?Q2CO1O1O2O2O2f0Q13Q10Q1>Q1?Q1OQ1PfQO1Q1=fQO1O2O1S2DO1Q1IQ1>Q1?Q1=fQO1O1S2EO1Q1IQ1`Q1aQ2DO1O1Q1`Q1aQ2EO1O1O2O2O3Q1BQ14Q1`Q1aQ1?Q1=fRO1O1O1O1Q1`Q1aQ1?Q1OQ1PfRO1Q1=fRO1O2O1S2FO1O1O2Q14Q12Q1>Q2FO1O2O2Q1BQ14Q1`Q1aQ1?Q1=fSO1O1O1O1Q1`Q1aQ1?Q1OQ1PfSO1Q1=fSO1O2O1S2GO1O1O2Q14Q12Q1>Q2GO1O2Q1BQ1LfTO1Q1BQ1:Q1;Q1<Q1OQ1PfTO1Q1=fTO1O2S2HO1O1O1Q14Q12Q1>Q1?Q2HO1O1O2O2O2f0Q14Q1`Q1aQ1?Q1=fUO1O1O1O1Q1`Q1aQ1?Q1OQ1PfUO1Q1=fUO1O2O1O1O1O2Q14Q12Q1>Q1?Q1OQ1PfVO1Q1=fVO1O2O1O1O2g00l]S2IQ1LfWO1Q1BQ1:Q1\Q1OQ1PfWO1Q1=fWO1O2S2JO1O1S2KQ14Q12Q1>Q1?Q2JO1O1O2S2LO2fHQ2IQ2KQ2Lf9f0O4O4i235Havo'pB0123i243_H2pB0124f1f0O2n2001000000121000000i251HpB0125i263_H1pB0126f1f0O2n2001000000121000000pB0125i275Hbwv'pB0127f1f0O2n2011000000121000000pB0125i283_H0pB0128f1f0O2n2011000000121000000pB0125i292_HpB0129f1f0O2n2011000000121000000S2Mi2:1apB212:i2;3HgepB012;f0O1Q11Q1RQ12O2g00m8fEfDfCfBfAf@f?f>f=f<f0f5f4f0O1f;f:f9f8f7f6OCQ1dQ2MpB212:i2<3HltpB012<f0O1n200100000021100011000i2=1opB212=i2>2HBpB212>i2?4HsldpB012?i2@4HfarpB012@i2A4HnnDpB012Ai2B4HnnLpB012Bi2C4HblZpB012Ci2D3HblpB012Di2E3HslpB012Ei2F3HolpB012Fi2G4HavopB012Gi2H4HbwvpB012Hi2I5HsendpB012Ii2J6HstratpB012Ji2K4HlevpB012Ki2L2HEpB012Li2M2evpB012Mi2N4donepB012Ni2O4wrappB012Oi2P1gpB012Po").
Qed.

(** The whole chain's budgets, from the start-state writer facts. *)
Lemma evchain_budget : forall g wrap done evs bw out avo bw' out' avo',
  EvChain evs bw out avo bw' out' avo' ->
  Forall (EvOk g wrap done) evs ->
  Forall (EvSnapOk g) evs ->
  0 < dg_level g -> dg_strategy g = 0 -> dg_sym_end g <= 49149 ->
  dg_max_dist g = 32506 ->
  bwv bw -> 0 <= avo ->
  Forall EvStepBudget evs.
Proof.
  intros g wrap done evs.
  induction evs as [|ev r IH];
    intros bw out avo bw' out' avo' HCh HOk HSn Hlev Hstrat Hsend Hmaxd
           Hbwv Havo.
  - constructor.
  - cbn [EvChain] in HCh.
    destruct HCh as (Hbw & Hout & Havoe & HCh').
    pose proof (Forall_inv HOk) as HOk1.
    pose proof (Forall_inv_tail HOk) as HOkr.
    pose proof (Forall_inv HSn) as HSn1.
    pose proof (Forall_inv_tail HSn) as HSnr.
    destruct HSn1 as (HTI & Hol & Hsl & _ & Hfar & Hsld).
    destruct HTI as (Hbl & HblZ & HnnL & HnnD & _).
    assert (HblZ' : forall v, 0 <= v < 19 ->
              t_freq (ts_trees (d_ts (fe_s ev)) TK_BL) v = 0)
      by (intros v Hv; apply HblZ;
          change BL_CODES with 19; lia).
    destruct (flush_from_acct_thread g wrap done ev HOk1 Hlev Hstrat Hsend
                ltac:(rewrite Hbw; exact Hbwv)
                ltac:(rewrite Havoe; exact Havo)
                Hol Hsl Hbl HblZ' HnnL HnnD
                (farok_forall_to _ Hfar)
                ltac:(intro Hb; rewrite <- Hmaxd; exact (Hsld Hb)))
      as (HB & Hbwv' & Havo').
    constructor; [exact HB|].
    exact (IH _ _ _ bw' out' avo' HCh' HOkr HSnr Hlev Hstrat Hsend Hmaxd
             Hbwv' Havo').
Qed.

(* ==========================================================================
   3.  The seam theorems, zlib.
   ========================================================================== *)

Theorem zr_boundseam_holds : ZR_BoundSeam.
Proof.
  intros x g sd bs s' evs Hx Hcap P.
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HFOk & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile' & HTIsd & HTIs' & HFSn & Hmaxd).
  assert (Elev : 0 < dg_level g) by (rewrite Hlvl; lia).
  assert (Esym : dg_sym_end g = 49149).
  { vm_compute in Eg. injection Eg as Eg. rewrite <- Eg. reflexivity. }
  assert (Hbwv0 : bwv (ts_bw (d_ts sd)))
    by (unfold bwv; rewrite Hbvsd; unfold Buf_size; lia).
  assert (Havo0 : 0 <= zs_availout (d_strm sd)).
  { rewrite Havosd.
    pose proof (zr_bound_lo (zlen x) (zlen_nonneg x)). lia. }
  pose proof (evchain_budget g 1 (zs_done (d_strm s')) evs _ _ _ _ _ _
                HC HFOk HFSn Elev Hstrat ltac:(lia) Hmaxd Hbwv0 Havo0)
    as HBud.
  destruct Htile' as (te & Htile & Hte).
  assert (Hsp0 : Forall (fun ev => 0 <= fe_end ev - fe_start ev) evs).
  { eapply Forall_impl; [|exact HFOk].
    intros ev HE.
    destruct HE as (_ & _ & _ & _ & _ & _ & Hspan & _). lia. }
  assert (Hte0 : 0 <= te)
    by (pose proof (evtile_nonneg evs 0 te Htile Hsp0); lia).
  assert (Hdone_le : zlen (zs_done (d_strm s')) <= zlen x).
  { rewrite <- Hcons, g6_zlen_app.
    pose proof (zlen_nonneg (zs_in (d_strm s'))). lia. }
  assert (HT : 0 <= te <= zlen x) by lia.
  assert (Hblocks : Z.of_nat (length evs) <= zr_hnblocks (zlen x)).
  { unfold zr_hnblocks.
    destruct Hout as [HL | HR].
    - destruct HL as (evs0 & evf & Ee & H0s & Hl1 & _ & _ & _ & _ & _ & _).
      subst evs.
      destruct (evtile_split evs0 [evf] 0 te Htile) as (m & Ht0 & Ht1).
      assert (HFull : Forall (fun ev => 16383 <= fe_end ev - fe_start ev)
                        evs0).
      { rewrite Forall_forall. intros ev Hin.
        rewrite Forall_forall in HFOk, HFSn, H0s.
        assert (Hin' : In ev (evs0 ++ [evf]))
          by (apply in_or_app; left; exact Hin).
        destruct (HFSn ev Hin') as (_ & _ & _ & Hsn & _ & _).
        exact (evsnap_min_span g 1 (zs_done (d_strm s')) ev (HFOk ev Hin')
                 Esym Hsn (H0s ev Hin)). }
      pose proof (evtile_full_count evs0 0 m Ht0 HFull) as Hcnt.
      cbn [EvTile] in Ht1. destruct Ht1 as [Hm Hte'].
      assert (Hmf : 0 <= fe_end evf - fe_start evf).
      { rewrite Forall_forall in Hsp0.
        apply Hsp0. apply in_or_app. right. left. reflexivity. }
      rewrite length_app. cbn [length].
      rewrite Nat2Z.inj_add.
      assert (Hq : Z.of_nat (length evs0) <= zlen x / 16383).
      { apply Z.div_le_lower_bound; lia. }
      cbn [Z.of_nat]. lia.
    - destruct HR as (_ & _ & H0all).
      assert (HFull : Forall (fun ev => 16383 <= fe_end ev - fe_start ev)
                        evs).
      { rewrite Forall_forall. intros ev Hin.
        rewrite Forall_forall in HFOk, HFSn, H0all.
        destruct (HFSn ev Hin) as (_ & _ & _ & Hsn & _ & _).
        exact (evsnap_min_span g 1 (zs_done (d_strm s')) ev (HFOk ev Hin)
                 Esym Hsn (H0all ev Hin)). }
      pose proof (evtile_full_count evs 0 te Htile HFull) as Hcnt.
      assert (Hq : Z.of_nat (length evs) <= zlen x / 16383).
      { apply Z.div_le_lower_bound; lia. }
      lia. }
  assert (H4 : 4 <= zs_availout (d_strm s')).
  { refine (zr_bound_fits_p x evs (ts_bw (d_ts sd)) (ts_bw (d_ts s'))
             (zs_out (d_strm sd)) (zs_out (d_strm s'))
             (zs_availout (d_strm sd)) (zs_availout (d_strm s'))
             (zr_deflate_bound 15 (zlen x)) 2 4
             (conj (zlen_nonneg x) Hcap) HC te HT Htile HBud Hblocks
             _ _ _ _).
    - rewrite Houtsd. reflexivity.
    - rewrite (zbits_eqn _ ltac:(rewrite Hbvsd; lia)).
      rewrite Hbwsd, Hbvsd. reflexivity.
    - exact Havosd.
    - pose proof (zr_room_bound (zlen x) (conj (zlen_nonneg x) Hcap)).
      lia. }
  destruct Hout as [HL | HR].
  - destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfin).
    destruct Hfin as [(E1 & E2) | (E1 & _)].
    + exfalso. lia.
    + exact (conj E1 H4).
  - destruct HR as (_ & E2 & _). exfalso. lia.
Qed.

Theorem zr_spanseam_holds : ZR_SpanSeam.
Proof.
  intros x g sd bs s' evs Hx P.
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HFOk & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile' & HTIsd & HTIs' & HFSn & Hmaxd).
  assert (Elev : 0 < dg_level g) by (rewrite Hlvl; lia).
  assert (Esym : dg_sym_end g = 49149).
  { vm_compute in Eg. injection Eg as Eg. rewrite <- Eg. reflexivity. }
  rewrite Forall_forall. intros ev Hin.
  rewrite Forall_forall in HFOk, HFSn.
  destruct (HFSn ev Hin) as (HTI & Hol & Hsl & _ & _ & _).
  destruct HTI as (Hbl & HblZ & HnnL & HnnD & _).
  apply (span_guard_holds g 1 (zs_done (d_strm s')) ev (HFOk ev Hin) Elev
           ltac:(lia) Hol Hsl Hbl).
  - intros v Hv. apply HblZ. change BL_CODES with 19. lia.
  - exact HnnL.
  - exact HnnD.
Qed.

(* ==========================================================================
   4.  The seam theorems, gzip.
   ========================================================================== *)

Theorem zr_gzboundseam_holds : ZR_GzBoundSeam.
Proof.
  intros x g sd bs s' evs Hx Hcap P.
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HFOk & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile' & HTIsd & HTIs' & HFSn & Hmaxd).
  assert (Elev : 0 < dg_level g) by (rewrite Hlvl; lia).
  assert (Esym : dg_sym_end g = 49149).
  { vm_compute in Eg. injection Eg as Eg. rewrite <- Eg. reflexivity. }
  assert (Hbwv0 : bwv (ts_bw (d_ts sd)))
    by (unfold bwv; rewrite Hbvsd; unfold Buf_size; lia).
  assert (Hblo : 25 <= zr_deflate_bound 31 (zlen x)).
  { pose proof (zlen_nonneg x) as Hn.
    unfold zr_deflate_bound, zr_wraplen.
    replace (31 <? 0) with false by reflexivity.
    replace (15 <? 31) with true by reflexivity.
    pose proof (proj2 (Z.shiftr_nonneg (zlen x) 12) Hn).
    pose proof (proj2 (Z.shiftr_nonneg (zlen x) 14) Hn).
    pose proof (proj2 (Z.shiftr_nonneg (zlen x) 25) Hn).
    lia. }
  assert (Havo0 : 0 <= zs_availout (d_strm sd)) by (rewrite Havosd; lia).
  pose proof (evchain_budget g 2 (zs_done (d_strm s')) evs _ _ _ _ _ _
                HC HFOk HFSn Elev Hstrat ltac:(lia) Hmaxd Hbwv0 Havo0)
    as HBud.
  destruct Htile' as (te & Htile & Hte).
  assert (Hsp0 : Forall (fun ev => 0 <= fe_end ev - fe_start ev) evs).
  { eapply Forall_impl; [|exact HFOk].
    intros ev HE.
    destruct HE as (_ & _ & _ & _ & _ & _ & Hspan & _). lia. }
  assert (Hte0 : 0 <= te)
    by (pose proof (evtile_nonneg evs 0 te Htile Hsp0); lia).
  assert (Hdone_le : zlen (zs_done (d_strm s')) <= zlen x).
  { rewrite <- Hcons, g6_zlen_app.
    pose proof (zlen_nonneg (zs_in (d_strm s'))). lia. }
  assert (HT : 0 <= te <= zlen x) by lia.
  assert (Hblocks : Z.of_nat (length evs) <= zr_hnblocks (zlen x)).
  { unfold zr_hnblocks.
    destruct Hout as [HL | HR].
    - destruct HL as (evs0 & evf & Ee & H0s & Hl1 & _ & _ & _ & _ & _ & _).
      subst evs.
      destruct (evtile_split evs0 [evf] 0 te Htile) as (m & Ht0 & Ht1).
      assert (HFull : Forall (fun ev => 16383 <= fe_end ev - fe_start ev)
                        evs0).
      { rewrite Forall_forall. intros ev Hin.
        rewrite Forall_forall in HFOk, HFSn, H0s.
        assert (Hin' : In ev (evs0 ++ [evf]))
          by (apply in_or_app; left; exact Hin).
        destruct (HFSn ev Hin') as (_ & _ & _ & Hsn & _ & _).
        exact (evsnap_min_span g 2 (zs_done (d_strm s')) ev (HFOk ev Hin')
                 Esym Hsn (H0s ev Hin)). }
      pose proof (evtile_full_count evs0 0 m Ht0 HFull) as Hcnt.
      cbn [EvTile] in Ht1. destruct Ht1 as [Hm Hte'].
      assert (Hmf : 0 <= fe_end evf - fe_start evf).
      { rewrite Forall_forall in Hsp0.
        apply Hsp0. apply in_or_app. right. left. reflexivity. }
      rewrite length_app. cbn [length].
      rewrite Nat2Z.inj_add.
      assert (Hq : Z.of_nat (length evs0) <= zlen x / 16383).
      { apply Z.div_le_lower_bound; lia. }
      cbn [Z.of_nat]. lia.
    - destruct HR as (_ & _ & H0all).
      assert (HFull : Forall (fun ev => 16383 <= fe_end ev - fe_start ev)
                        evs).
      { rewrite Forall_forall. intros ev Hin.
        rewrite Forall_forall in HFOk, HFSn, H0all.
        destruct (HFSn ev Hin) as (_ & _ & _ & Hsn & _ & _).
        exact (evsnap_min_span g 2 (zs_done (d_strm s')) ev (HFOk ev Hin)
                 Esym Hsn (H0all ev Hin)). }
      pose proof (evtile_full_count evs 0 te Htile HFull) as Hcnt.
      assert (Hq : Z.of_nat (length evs) <= zlen x / 16383).
      { apply Z.div_le_lower_bound; lia. }
      lia. }
  assert (H8 : 8 <= zs_availout (d_strm s')).
  { refine (zr_bound_fits_p x evs (ts_bw (d_ts sd)) (ts_bw (d_ts s'))
             (zs_out (d_strm sd)) (zs_out (d_strm s'))
             (zs_availout (d_strm sd)) (zs_availout (d_strm s'))
             (zr_deflate_bound 31 (zlen x)) 10 8
             (conj (zlen_nonneg x) Hcap) HC te HT Htile HBud Hblocks
             _ _ _ _).
    - rewrite Houtsd. reflexivity.
    - rewrite (zbits_eqn _ ltac:(rewrite Hbvsd; lia)).
      rewrite Hbwsd, Hbvsd. reflexivity.
    - exact Havosd.
    - pose proof (zr_room_bound31 (zlen x) (conj (zlen_nonneg x) Hcap)).
      lia. }
  destruct Hout as [HL | HR].
  - destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfin).
    destruct Hfin as [(E1 & E2) | (E1 & _)].
    + exfalso. lia.
    + exact (conj E1 H8).
  - destruct HR as (_ & E2 & _). exfalso. lia.
Qed.

Theorem zr_gzspanseam_holds : ZR_GzSpanSeam.
Proof.
  intros x g sd bs s' evs Hx P.
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HFOk & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile' & HTIsd & HTIs' & HFSn & Hmaxd).
  assert (Elev : 0 < dg_level g) by (rewrite Hlvl; lia).
  assert (Esym : dg_sym_end g = 49149).
  { vm_compute in Eg. injection Eg as Eg. rewrite <- Eg. reflexivity. }
  rewrite Forall_forall. intros ev Hin.
  rewrite Forall_forall in HFOk, HFSn.
  destruct (HFSn ev Hin) as (HTI & Hol & Hsl & _ & _ & _).
  destruct HTI as (Hbl & HblZ & HnnL & HnnD & _).
  apply (span_guard_holds g 2 (zs_done (d_strm s')) ev (HFOk ev Hin) Elev
           ltac:(lia) Hol Hsl Hbl).
  - intros v Hv. apply HblZ. change BL_CODES with 19. lia.
  - exact HnnL.
  - exact HnnD.
Qed.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Print Assumptions zr_boundseam_holds.
Print Assumptions zr_spanseam_holds.
Print Assumptions zr_gzboundseam_holds.
Print Assumptions zr_gzspanseam_holds.
Unset Printing All.
