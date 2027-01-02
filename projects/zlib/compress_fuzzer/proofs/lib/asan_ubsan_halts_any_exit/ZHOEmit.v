(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  DeclIface ZRepro SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwArmPre
  SwDrain SwInit SwStep SwLoop SwTail SwSlow G5Chain ZRTreeState ZREvSnap
  ZRThread ZREmitBody ZREmitBytes ZReproG6O ZReproG6A ZReproG6I ZReproG6J
  ZReproG6K ZReproG6L ZReproG6N ZReproG6P ZReproG6Q ZReproG6RawLen
  ZRRawShell DfArm DfIns DfArm1 DfArm2 DfStep DfLoop DfFast Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZRL1FastNone
  ZRL1Close.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZHOEmit () := "I47Corelib4Init9Datatypes4list00I89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv7FlushEv00C47Corelib4Init9Datatypes8list_indI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00I47Corelib7Numbers7BinNums1Z00C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6SwStep7EvChainC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk4zlenK47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees5ts_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate4d_tsC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv4fe_sC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate6zs_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate6d_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate;zs_availoutC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate@flush_block_onlyC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv7fe_lastC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit>ZReproG6RawLen9fbo_availC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic6eq_indI47Corelib4Init9Datatypes4prod00I46Stdlib;setoid_ring<Ring_polynom5PExpr00C46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK46Stdlib;setoid_ring<Ring_polynom5PExpr05K46Stdlib;setoid_ring<Ring_polynom5PExpr04K47Corelib7Numbers7BinNums8positive03K46Stdlib;setoid_ring<Ring_polynom5PExpr06K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib4Init5Logic4True01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremI46Stdlib;setoid_ring<Ring_polynom3Mon00I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring<Ring_polynom:norm_substI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv4EvOkC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk8dg_levelC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk;dg_strategyC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk:dg_sym_endC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6A3bwvC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees9ts_optlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees:ts_statlenI47Corelib4Init5Logic2or00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees:ts_blcountC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees6t_freqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees8ts_treesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees5TK_BLC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees5t_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees4TK_LC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees4TK_DC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate=ls_blockstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate4d_lsC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv6fe_endC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4SwEv8fe_startC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit<ZRL1FastNoneIflush_from_acct_full_fastC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit<ZRL1FastNone>zr_l1_min_fitsC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7ZHOEmit?zho_min_fits_evC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6L<EvStepBudgetC56Stdlib6ZArith6BinInt1Z;le_gt_casesC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6JEflush_block_only_acctC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6A8tot_bitsC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6A5ceil8C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6A3zbwC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit<ZRL1FastNoneOflush_block_only_acct_none_fast".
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

(* ==========================================================================
   1.  The additive runners.
   ========================================================================== *)

(** [zr_deflate]'s call shape with [extra] more bytes of room. *)
Definition zr_deflate_room (extra level windowBits : Z) (x : list Z)
  : option (list Z) :=
  match defl_new level 8 windowBits 8 ZR_STRATEGY with
  | None => None
  | Some s0 =>
      let s1 := setD_strm
                  (setZ_availout
                     (zr_deflate_bound windowBits (zlen x) + extra)
                     (setZ_in x (d_strm s0))) s0 in
      match deflate Z_FINISH s1 with
      | DfUnmodelled => None
      | DfRet code s2 =>
          if Z.eqb code Z_STREAM_END then Some (zs_out (d_strm s2))
          else None
      end
  end.

(** The bytes [zr_deflate]'s call writes, regardless of the return code. *)
Definition zr_deflate_out (level windowBits : Z) (x : list Z) : list Z :=
  match defl_new level 8 windowBits 8 ZR_STRATEGY with
  | None => []
  | Some s0 =>
      let s1 := setD_strm
                  (setZ_availout (zr_deflate_bound windowBits (zlen x))
                     (setZ_in x (d_strm s0))) s0 in
      match deflate Z_FINISH s1 with
      | DfUnmodelled => []
      | DfRet code s2 => zs_out (d_strm s2)
      end
  end.

(* ==========================================================================
   2.  availout conservation along a chain, as an EQUALITY ([evchain_avail]
       states the <= half; the per-event fact is already
       an equality via [fbo_avail]).
   ========================================================================== *)

Lemma zho_evchain_avail_eq : forall evs bw out avo bw' out' avo',
  EvChain evs bw out avo bw' out' avo' ->
  0 <= avo ->
  0 <= avo' /\ zlen out' + avo' = zlen out + avo.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZHOEmit ()) [] "p%1p%2p'2g0000S10g000PS11O1g001eQ11Q10Q11O1g002GS12Q10g003iS13O1Q13Q12Q10Q13O1Q13g004GS14f6f5f4f3f2f1f0O7g005\S15g0068S16f4O2S17g006VS18Q15Q16f2O2g0071S19Q13g007KS1:g007hS1;f3O1f2O2Q1:Q1;f6O1f5O2O3O2pB1000pB1000i204avo'pB1120i214out'pB1121i223bw'pB1122i233avopB1123i243outpB1124i252bwpB1125S1<i263evspB0126Q12Q10Q13O1Q13Q12Q10Q13O1Q13Q14g009GS1=Q11O1f5f4f3f2f1f0O7Q17Q18Q19Q12f4f7O3Q18Q19Q10Q13O1f3f6O3Q19Q13f2f5O3O2Q18Q15Q16f3O2Q19Q13Q1:Q1;f4O1f3O2Q1:Q1;f7O1f6O2O3O2S1>f1Q19Q12f6f9O3Q18Q19Q10Q13O1f6f9O3Q19Q13f5f8O3O2Q18Q19Q10Q13O1f7f:O3Q19Q13f6f9O3Q18Q15Q16f7O2Q19Q13Q1:Q1;f8O1f7O2Q1:Q1;f;O1f:O2O3O2S1?f0Q19Q10Q13O1f9f<O3Q19Q13f9f<O3g009gS1@Q10Q13O1f>Q10Q13O1Q18Q15Q16f;O2S1AQ19Q13Q1:Q1;f0O1f;O2Q1:Q1;f?O1f>O2S1BO3O2pB0121Q1@Q13f=Q13Q18Q15Q16f0O2S1CQ19Q13Q1:Q1;f?O1f0O2Q1BO3O2pB0120g00:ES1DQ15Q16f=O2Q19Q13Q1:Q1;f>O1f=O2S1EQ1EO3f8g00:`S1FQ13Q1EO2O4f:f0O6f;f1O6i272EapB0127i282EopB0128f1f0O2n2001000000121000000i291HpB0129i2:2EbpB012:f1f0O2n2001000000121000000i2;2HapB012;i2<3HChpB012<pB0120pB0121pB0122pB0123pB0124pB0125Q11Q10Q11O1Q1<Q12Q10Q13O1Q13Q12Q10Q13O1Q13Q14g00;:S1GQ11f8f7O3f5f4f3f2f1f0O7Q17Q18Q19Q12g00;ZS1Hg00=:S1Ig00>[S1Jf:O1O1O1f7O3Q18Q19Q10Q13O1g00?kS1Kg00ANS1LQ1Jf:O1O1S1MO1f6O3Q18Q19Q13g00C1S1NQ1MO1f5O3Q14f9Q1HQ1Ig00DYS1Og00FFS1Pf:O1Q1Jf:O1O2S1QO1O1Q1KQ1LQ1QO1S1RO1Q1NQ1RO1f4f3f2O7O2O2Q1>f1Q19Q12Q1HQ1IQ1Jf<O1O1O1f9O3Q18Q19Q10Q13O1Q1KQ1LQ1Jf=O1O1S1SO1f9O3Q18Q19Q13Q1NQ1SO1f8O3Q14f<Q1HQ1IQ1OQ1Pf=O1Q1Jf=O1O2S1TO1O1Q1KQ1LQ1TO1S1UO1Q1NQ1UO1f7f6f5O7O2O2Q18Q19Q10Q13O1Q1KQ1LQ1Jf>O1O1S1VO1f:O3Q18Q19Q13Q1NQ1VO1f9O3Q14f=Q1HQ1IQ1OQ1Pf>O1Q1Jf>O1O2S1WO1O1Q1KQ1LQ1WO1S1XO1Q1NQ1XO1f8f7f6O7O2Q1?f0Q19Q10Q13O1Q1KQ1LQ1Jf@O1O1O1f<O3Q18Q19Q13Q1NQ1LQ1JfAO1O1O1f<O3Q14f@Q1HQ1IQ1OQ1PfAO1Q1JfAO1O2S1YO1O1Q1KQ1LQ1YO1S1ZO1Q1NQ1ZO1f;f:f9O7O2Q18Q19Q13Q1NQ1LQ1JfBO1O1O1f=O3Q14fAQ1HQ1IQ1OQ1PfBO1Q1JfBO1O2S1[O1O1Q1KQ1LQ1[O1S1\O1Q1NQ1\O1f<f;f:O7Q18Q1AQ19Q13Q1:Q1;f<O1f;O2Q1BO3O2f0Q19Q13Q1NQ1LQ1JfDO1O1O1f?O3Q14fDQ1HQ1IQ1OQ1PfEO1Q1JfEO1O2S1]O1O1Q1KQ1LQ1]O1S1^O1Q1NQ1^O1f?f>f=O7g00GYQ1PfFO1Q1JfFO1Q1@Q13fAQ13Q1Ci2=1zpB012=f<Q1NQ1LQ1JfFO1O1S1_O1S1`f1O6O3Q18Q19Q13Q1NQ1LQ1OQ1PfFO1Q1JfFO1O2O1S1aO1S1bg00I8S1cQ1`Q1cQ1;Q1KQ1aO1O1S1dQ1;Q1KQ1_O1O1S1eO2O2O3Q18Q15Q16Q1bO2Q15Q1eQ1dO2O2O2Q18Q19Q13Q1NQ1LQ1OQ1PfGO1Q1JfGO1O2O1S1fO1S1gQ1cQ1NQ1LQ1JfGO1O1S1hO1Q1cQ1;Q1KQ1fO1O1S1iQ1;Q1KQ1hO1O1S1jO2O2O3Q18Q15Q16Q1gO2Q15Q1jQ1iO2O2Q18Q15Q16f@O2Q19Q13Q1:Q1;fAO1f@O2Q1:Q1;fDO1fCO2O3O2f0Q19Q13Q1NQ1LQ1OQ1PfIO1Q1JfIO1O2O1S1kO1Q1cQ1NQ1LQ1JfIO1O1S1lO1Q1cQ1;Q1KQ1kO1O1Q1;Q1KQ1lO1O1O2O2O3Q18Q15Q16Q1NQ1LQ1OQ1PfJO1Q1JfJO1O2O1S1mO1O2Q15Q1;Q1KQ1LQ1JfJO1O1O1O1Q1;Q1KQ1mO1O1O2O2Q18Q15Q16Q1NQ1LQ1OQ1PfKO1Q1JfKO1O2O1S1nO1O2Q15Q1;Q1KQ1LQ1JfKO1O1O1O1Q1;Q1KQ1nO1O1O2Q18Q15Q16fDO2Q19Q13Q1:Q1;fEO1fDO2Q1:Q1;fHO1fGO2S1oO3O2f0Q15Q16Q1NQ1LQ1OQ1PfMO1Q1JfMO1O2O1O1O2Q15Q1;Q1KQ1LQ1JfNO1O1O1O1Q1;Q1KQ1LQ1OQ1PfNO1Q1JfNO1O2O1O1O1O2fMQ1HQ1IQ1OQ1PfOO1Q1JfOO1O2S1pO1O1Q1KQ1LQ1pO1S1qO1S1rQ1NQ1qO1S1sfIfHfGf9f1O8Q18Q15Q16fGO2Q19Q13Q1oQ1:Q1;Q1rO1Q1sO2O3O2Q18Q15Q16fHO2Q19Q13Q1:Q1;fIO1fHO2Q1:Q1;Q1KQ1LQ1OQ1PfPO1Q1JfPO1O2O1S1tO1O1Q1NQ1tO1O2O3Q18Q15Q16fIO2Q19Q13Q1:Q1;fJO1fIO2Q1:Q1;fMO1fLO2O3O2f0Q15Q16fJO2Q19Q13Q1:Q1;fLO1fKO2Q1:Q1;Q1KQ1LQ1OQ1PfSO1Q1JfSO1O2O1S1uO1O1Q1NQ1uO1O2O3g00IUS1vQ10Q13O1Q1KQ1LQ1JfTO1O1S1wO1Q10Q13O1Q19Q13Q1NQ1LQ1OQ1PfUO1Q1JfUO1O2O1S1xO1S1yQ1cQ1NQ1LQ1JfUO1O1O1S1zQ1cQ1;Q1KQ1xO1O1S1{Q1;f0O1O2O2O3i2>1lpB012>f:fPfCO6Q19Q13Q1NQ1LQ1OQ1PfTO1Q1JfTO1O2O1S1|O1Q1cQ1NQ1wO1Q1cQ1;Q1KQ1|O1O1Q1;fPO1O2O2O3Q1vQ13Q1zQ13Q19Q13Q1NQ1LQ1OQ1PfVO1Q1JfVO1O2O1S1}O1S1~Q1cf0Q1cQ1;Q1KQ1}O1O1S20Q1;fRO1O2S21O2O3pB012=f0fPf@O6Q19Q13Q1yQ1cfPQ1cQ1{Q1;fQO1O2O2O3Q1DQ15Q16fNO2Q19Q13Q1:Q1;fOO1fNO2S22Q1:Q1;fRO1fQO2S23O3f3Q1@Q13Q1:Q20Q1~O2Q13Q19Q13f0Q1:Q1;fSO1fRO2S24O3pB012=Q1@Q13Q1cfQQ21O2S25Q13Q19Q13Q1:Q1;Q1KQ1LQ1OQ1PfWO1Q1JfWO1O2O1O1O1S26f0O2Q24O3pB012=Q1=g00J1S27g00JQS28Q13O1Q28Q13O1O2S29O1Q10Q29O1Q1GQ13Q26Q1GQ13fRQ1GQ13Q1;fSO1Q1=Q13O1O3O3O3Q10Q13O1g00K;g00KjS2:f0f1g00LYS2;Q13g00MCS2<Q13g00MmS2=O2S2>g00NRS2?Q13Q2<Q13g00O<Q2=O1O2S2@Q2?Q13Q2>Q2<Q13g00OaQ2=O1O2S2AO3O3O3S2BQ2;Q13Q2AQ2@O3S2Cg00PFQ1Fg00PbS2Dg00QBS2EO2Q19Q2Dg00QbQ13Q16g00RSS2FQ2=O1Q1:g00S1S2GQ1cg00SNS2Hg00SkS2Ig00THS2Jf1O:Q10Q27Q27Q13g00TiO2g00UQQ13O1O2O1g00V9Q13Q2Ig00V_S2KQ13Q16Q2FQ2=O1Q1:Q2GQ1cQ2HQ2IQ2JQ2:f0Q2BO<Q2KQ13Q16Q2FQ2=O1Q1:Q2GQ1cQ2HQ2IQ2JQ2:f0Q2CO<O4i2?3lmppB212?Q2EO3dO7i2@7fv_listpB212@i2A8hyp_listpB212AQ19Q13Q1:Q20Q25O2Q23O3eQ1~f0O6Q22f2O6O4i2B2E1pB212BpB212Bi2C2I2pB012Ci2D2I1pB012Df1f0O2n2001000000121000000i2E1apB212Ei2F2E3pB012Fi2G2E2pB012Gf1f0O2n2001000000121000000pB0129pB012Bf1f0O2n2001000000121000000pB212Ei2H4HCh'pB012Hi2I4HavopB012If1f0O2n2001000000121000000pB0129i2J4HoutpB012Jf1f0O2n2001000000121000000pB0129i2K3HbwpB012Kf1f0O2n2011000000121000000pB012;pB012<pB0120pB0121pB0122pB0123pB0124pB0125i2L2IHpB012Li2M1rpB012Mi2N2evpB012Nf0O5pB0126o").
Qed.

(* ==========================================================================
   3.  LEMMA 2: [None] occurs ONLY at exact fit.
   ========================================================================== *)

Theorem zr_l1_raw_none_exact : forall x,
  ZR_Input x ->
  zr_deflate 1 (-15) x = None ->
  zlen (zr_deflate_out 1 (-15) x) = zr_deflate_bound (-15) (zlen x).
Proof.
  intros x HIn Hnone.
  destruct HIn as (Hx & Hcap).
  destruct zr_g1m15_facts
    as (g & Eg & Hlvl & Hstrat & Hwrapg & Hse & _ & _ & _ & _ & Hgeom).
  unfold zr_deflate, ZR_STRATEGY, defl_new in Hnone.
  unfold zr_deflate_out, ZR_STRATEGY, defl_new.
  rewrite Eg in Hnone |- *.
  cbv iota in Hnone |- *.
  rewrite Hwrapg in Hnone |- *.
  cbv zeta in Hnone |- *.
  set (s1 := setD_strm
               (setZ_availout (zr_deflate_bound (-15) (zlen x))
                  (setZ_in x (d_strm (deflate_reset g 0))))
               (deflate_reset g 0)) in *.
  pose proof (SwDrain.zlen_nonneg x) as Hxn.
  pose proof (zr_bound_lo_raw (zlen x) Hxn) as HB.
  (* the entry *)
  assert (Hst1 : d_status s1 = INIT_STATE) by (vm_compute; reflexivity).
  assert (Havo1 : zs_availout (d_strm s1)
                  = zr_deflate_bound (-15) (zlen x))
    by (unfold s1; dsimp; reflexivity).
  assert (Hbw1 : bw_out (ts_bw (d_ts s1)) = [])
    by (vm_compute; reflexivity).
  rewrite (deflate_entry s1
             ltac:(rewrite Hst1; intro K; discriminate K)
             ltac:(rewrite Havo1; lia)
             Hbw1) in Hnone |- *.
  (* the raw header phase: nothing, straight to BUSY *)
  rewrite (deflate_body_raw (setD_lastflush Z_FINISH s1)
             ltac:(dsimp; exact Hst1)
             ltac:(dsimp; unfold s1; dsimp; vm_compute; reflexivity))
    in Hnone |- *.
  set (sd := setD_status BUSY_STATE (setD_lastflush Z_FINISH s1)) in *.
  (* facts at the dispatch state *)
  assert (Hcfgsd : d_cfg sd = g) by (vm_compute; reflexivity).
  assert (Hwrapsd : d_wrap sd = 0) by (vm_compute; reflexivity).
  assert (Hstatsd : d_status sd = BUSY_STATE) by (vm_compute; reflexivity).
  assert (Hlssd : d_ls sd = d_ls (deflate_reset g 0))
    by (vm_compute; reflexivity).
  assert (Houtsd : zs_out (d_strm sd) = [])
    by (unfold sd, s1; dsimp; reflexivity).
  assert (Havosd : zs_availout (d_strm sd)
                   = zr_deflate_bound (-15) (zlen x))
    by (unfold sd, s1; dsimp; reflexivity).
  assert (Hinsd : zs_in (d_strm sd) = x)
    by (unfold sd, s1; dsimp; reflexivity).
  assert (Hdnsd : zs_done (d_strm sd) = [])
    by (unfold sd, s1; dsimp; reflexivity).
  (* DsInv + DfSide at the dispatch state *)
  assert (HI : DsInv g 0 0 (fun _ => False) [] sd).
  { apply (dsinv_init g 15 15 0 x sd Hgeom).
    - exact Hcfgsd.
    - exact Hwrapsd.
    - exact Hlssd.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact Hinsd.
    - exact Hdnsd.
    - unfold sd, s1; dsimp; reflexivity.
    - split; intros K; discriminate K.
    - exact Hx. }
  assert (HSide : DfSide (d_ls sd)).
  { refine (conj _ (conj _ _)).
    - rewrite Hlssd. vm_compute. reflexivity.
    - rewrite Hlssd. vm_compute. reflexivity.
    - right. rewrite Hlssd. vm_compute. reflexivity. }
  (* the walk *)
  assert (Havosd0 : 0 <= zs_availout (d_strm sd)) by (rewrite Havosd; lia).
  assert (Hbs0sd : ls_blockstart (d_ls sd) = 0)
    by (rewrite Hlssd; vm_compute; reflexivity).
  assert (HBsFsd : BsFloor g sd).
  { unfold BsFloor. rewrite Hbs0sd. intro K. lia. }
  destruct (deflate_fast_finish g 15 15 0 0 (fun _ => False) [] sd
              Hgeom HI HBsFsd HSide Havosd0)
    as (bs & s' & evs & Efast & HFor & HCh & Hcons & Hdnx & Hout & FwS
        & FcS & Htile2 & HSnapw & _ & _).
  assert (Edisp : dispatch Z_FINISH sd = (bs, s')).
  { rewrite (dispatch_fast sd).
    - exact Efast.
    - rewrite Hcfgsd, Hlvl. lia.
    - rewrite Hcfgsd. exact Hstrat. }
  rewrite (deflate_run_arm sd bs s' Hstatsd Edisp) in Hnone |- *.
  (* conservation: written bytes + leftover room = the bound *)
  destruct (zho_evchain_avail_eq evs _ _ _ _ _ _ HCh Havosd0)
    as (Hav0' & Hsum).
  rewrite Houtsd, Havosd in Hsum.
  change (zlen []) with 0 in Hsum.
  (* the outcome arms *)
  destruct Hout as [HL | HR].
  2:{ (* NeedMore: avail_out exhausted mid-stream *)
      destruct HR as (Ebs & Eav0 & _).
      rewrite Ebs in Hnone |- *.
      cbv iota in Hnone |- *.
      rewrite Eav0 in Hnone |- *.
      change (Z.eqb 0 0) with true in Hnone |- *.
      cbv iota in Hnone |- *.
      dsimp.
      lia. }
  destruct HL as (evs0 & evf & Ee & H0s & Hl1 & Htile & Ein' & Edone'
                  & HK & Hti' & Hbs2).
  destruct Hbs2 as [(Ebs & Eav0)|(Ebs & Hav1)].
  - (* FinishStarted: exhausted at the final flush *)
    rewrite Ebs in Hnone |- *.
    cbv iota in Hnone |- *.
    change (zs_availout (d_strm (setD_status FINISH_STATE s')))
      with (zs_availout (d_strm s')) in Hnone |- *.
    rewrite Eav0 in Hnone |- *.
    change (Z.eqb 0 0) with true in Hnone |- *.
    cbv iota in Hnone |- *.
    dsimp.
    lia.
  - (* FinishDone: the call returns Some — contradicts None *)
    exfalso.
    rewrite Ebs in Hnone.
    cbv iota in Hnone.
    assert (Ewleb : Z.leb (d_wrap (setD_status FINISH_STATE s')) 0 = true).
    { change (d_wrap (setD_status FINISH_STATE s')) with (d_wrap s').
      rewrite FwS, Hwrapsd. reflexivity. }
    rewrite Ewleb in Hnone. cbv iota in Hnone.
    change (Z.eqb Z_STREAM_END Z_STREAM_END) with true in Hnone.
    cbv iota in Hnone.
    discriminate Hnone.
Qed.

(** Statement-honesty note: [zr_deflate_out] returns
    [[]] on the [defl_new]/[DfUnmodelled] arms.  Those arms CANNOT satisfy
    lemma 2's conclusion — the raw bound is at least 7 ([zr_bound_lo_raw])
    while [zlen [] = 0] — so the theorem is provable only because the
    proof walks the live [DfRet] path: the arms' deadness under this call
    shape is CONTAINED in the Qed above, and the corollary below pins the
    non-vacuity explicitly. *)
Corollary zr_l1_raw_none_exact_nonvacuous : forall x,
  ZR_Input x ->
  zr_deflate 1 (-15) x = None ->
  zr_deflate_out 1 (-15) x <> [].
Proof.
  intros x HIn Hnone Hnil.
  pose proof (zr_l1_raw_none_exact x HIn Hnone) as E.
  rewrite Hnil in E.
  change (zlen []) with 0 in E.
  pose proof (zr_bound_lo_raw (zlen x) (SwDrain.zlen_nonneg x)).
  lia.
Qed.



Definition DfFastEvX_STMT : Prop :=
  forall g wbits hbits wrap slid Ins toks s,
  GeomOk2 g wbits hbits ->
  DsInv g wrap slid Ins toks s ->
  BsFloor g s ->
  DfSide (d_ls s) ->
  0 <= zs_availout (d_strm s) ->
  exists bs s' evs,
    deflate_fast Z_FINISH s = (bs, s')
    /\ Forall (EvOk g wrap (zs_done (d_strm s'))) evs
    /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s))
                   (zs_availout (d_strm s))
                   (ts_bw (d_ts s')) (zs_out (d_strm s'))
                   (zs_availout (d_strm s'))
    /\ zs_done (d_strm s') ++ zs_in (d_strm s')
       = zs_done (d_strm s) ++ zs_in (d_strm s)
    /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
    /\ ( (exists evs0 evf,
            evs = evs0 ++ [evf]
            /\ Forall (fun e => fe_last e = 0) evs0
            /\ fe_last evf = 1
            /\ EvTile evs (slid + ls_blockstart (d_ls s))
                          (zlen (zs_done (d_strm s')))
            /\ zs_in (d_strm s') = []
            /\ zs_done (d_strm s')
               = zs_done (d_strm s) ++ zs_in (d_strm s)
            /\ CkInv wrap (d_strm s')
            /\ zs_totalin (d_strm s') = zlen (zs_done (d_strm s'))
            /\ ( (bs = FinishStarted /\ zs_availout (d_strm s') = 0)
               \/ (bs = FinishDone /\ 1 <= zs_availout (d_strm s')) ))
       \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0
           /\ Forall (fun e => fe_last e = 0) evs) )
    /\ d_wrap s' = d_wrap s
    /\ d_cfg s' = d_cfg s
    /\ (exists te, EvTile evs (slid + ls_blockstart (d_ls s)) te
                   /\ te <= zlen (zs_done (d_strm s')))
    /\ (0 < dg_level g -> DfSnap (d_ts s) ->
        DfSnap (d_ts s')
        /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
    /\ (0 < dg_level g -> Forall (fun ev =>
         (fe_last ev = 0 -> ts_symnext (d_ts (fe_s ev)) = dg_sym_end g)
         /\ (ls_blockstart (d_ls (fe_s ev)) < 0 ->
             dg_max_dist g < fe_end ev - fe_start ev)) evs)
    /\ BsFloor g s'.

(* ==========================================================================
   5.  The level-1 per-event budget thread: min-fits glue, budget +
       bwv/availout threading, chain induction.  Consumes
       ZRL1FastNone/ZRL1Close.
   ========================================================================== *)

Lemma zho_min_fits_ev : forall g wrap done ev,
  EvOk g wrap done ev ->
  dg_sym_end g <= 49149 ->
  ts_optlen (d_ts (fe_s ev)) = 0 ->
  ts_statlen (d_ts (fe_s ev)) = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount (d_ts (fe_s ev)) b = 0) ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees (d_ts (fe_s ev)) TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees (d_ts (fe_s ev)) TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees (d_ts (fe_s ev)) TK_D) i) ->
  32506 < fe_end ev - fe_start ev ->
  zr_l1_min_fits (d_ts (fe_s ev)) (fe_end ev - fe_start ev).
Proof.
  intros g wrap done ev HE Hsend Hol Hsl Hbl HblZ HnnL HnnD Hsld.
  destruct HE as (Ecfg & Ewrap & Hbuf & Hfreq & Henc & Hsn & Hspan & Hend
                  & Hres & Hspan_eq & Hwin & Hlast01).
  assert (Hlen : Z.of_nat (length (fe_toks ev)) <= 16383).
  { pose proof (buftoks_extent _ _ _ _ Hbuf) as Hext. lia. }
  assert (Hext0 : toks_ext (fe_toks ev) = fe_end ev - fe_start ev).
  { pose proof (resolve_length (fe_toks ev)
                  (firstn (Z.to_nat (fe_start ev)) done)
                  (firstn (Z.to_nat (fe_end ev)) done) Henc Hres) as RL.
    rewrite !g6_zlen_firstn in RL by lia.
    lia. }
  exact (zr_l1_min_fits_holds (d_ts (fe_s ev)) (fe_toks ev)
           (fe_end ev - fe_start ev) Henc Hlen Hext0 Hsld
           Hol Hsl Hbl Hfreq HblZ HnnL HnnD).
Qed.

Lemma zho_acct_thread_fast : forall g wrap done ev,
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
  (ls_blockstart (d_ls (fe_s ev)) < 0 -> 32506 < fe_end ev - fe_start ev) ->
  EvStepBudget ev
  /\ bwv (ts_bw (d_ts (flush_block_only (fe_last ev) (fe_s ev))))
  /\ 0 <= zs_availout (d_strm (flush_block_only (fe_last ev) (fe_s ev))).
Proof.
  ltac2:(KReplay.run1 (kr_t_ZHOEmit ()) [] "p%1p%2p'2g00WLg003iS10g0000Q10O1g000Pg00Y1f3f2f1f0O4g00ZAS11g0068S12g00Z]f4O1O2g0071S13Q10g00\@f5O1Q12O3g005\S14g00]ff6O1g00RSS15g00OaS16g00O<S17Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q17g00MmS18O1O1S19O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2g00_KS1:g00;ZS1;g00=:S1<g00>[S1=f4O1O1O1O1Q14Q12g00C1S1>g00ANS1?Q1=f5O1O1O1O2Q13Q10g00`_Q1<Q1=f6O1O1O1Q12O3Q13Q10g00bCQ1<Q1=f7O1O1O1Q12O3Q10g00chS1@Q11f0Q12O2Q11Q15Q16Q16Q16Q18O1O1O1S1AO1f0O2O2Q13Q10g00dBQ1<Q1=f:O1O1f1O2Q12O3pB1000i201bpB1120Q10g006VS1BQ14Q12f0O2Q11f0Q15Q16Q16Q17Q17Q18O1O1S1CO1O1O1O2O2Q13Q10g00egg00gHS1DQ1<Q1=f;O1O1S1Eg00hkO2f1O2Q12O3pB1000i211vpB1121Q10Q14Q12g00jKS1FQ1DQ1Eg00kkO2f0O2O2i221ipB1122Q10Q14Q12Q1FQ1DQ1<Q1=f<O1O1g00mJO2f0O2O2pB1122Q11g00niS1Gg010SS1HQ1=f<O1O1O1Q12O2Q11Q15Q17Q16Q17Q16Q16Q16Q16Q16Q17Q16Q16Q1AO1O1O1O1O1O1O1O1O1O1O1O1S1Ig00I8S1Jg0124S1Kf=O1g013FS1Lf=O1O2O2pB1000g014Zf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1Q11Q1GQ1HQ1=f=O1O1O1Q12O2g00:ES1MQ11Q1IQ1JQ1Kf>O1Q1Lf>O1O2S1NO2g016GQ1<Q1=f>O1O1Q1NO2f1f0O1g017iS1OfAf@f?f>f=f:f7f6f5f4f3f2f1f0O1O=O4i233HltpB0123OAg019GS1Pf=O1g01:dQ12Q1GQ1HQ1=f>O1O1O1S1QO2Q1@Q14Q12Q1QO2Q11Q1QQ12O2O2Q1@Q14Q12Q1GQ1HQ1=f?O1O1O1S1RO2Q11Q1RQ12O2Q1BQ1Pf@O1Q1BQ1:Q1;Q1<g00DYS1Sg00FFS1Tf@O1Q1=f@O1O2S1UO1O1O1Q14Q12Q1>Q1?Q1UO1O1O2O2O2f0Q14Q12Q1GQ1HQ1=f@O1O1O1S1VO2g01;IfDfCfBfAf@f?f>f=f<f;f0f:f9f8f7f6f5OAQ1BQ14g01<oS1WQ1=fAO1O1S1XQ1WQ1SQ1TfAO1Q1=fAO1O2S1YO1S1ZO2Q1BQ14g01>HS1[Q1ZO1g007KS1\Q1\Q1[Q1XO1g00S1S1]Q15Q17Q1CO1O1S1^Q1JQ1KfAO1Q1LfAO1O2O2O2Q15Q17Q17Q17Q19O1O1O1O1S1_O2O2Q1BQ1:g01?^S1`Q1YO1O1Q1BQ13Q10Q1>Q1?Q1YO1S1aO1S1bQ1JQ1>Q1?Q1=fAO1O1S1cO1Q1Jg007hS1dg00?kS1eQ1aO1O1S1fQ1dQ1eQ1cO1O1S1gO2O2O3Q1BQ14Q1gQ1fO2Q14Q12Q1bO2O2O2O2O2O2S1hQ1BQ14Q1WQ1=fBO1O1S1iQ1WQ1SQ1TfBO1Q1=fBO1O2S1jO1S1kO2Q1BQ14Q1[Q1kO1Q1\Q1\Q1[Q1iO1Q1]Q1^Q1JQ1KfBO1Q1LfBO1O2O2O2Q1_O2O2Q1BQ1:Q1`Q1jO1O1Q1BQ13Q10Q1>Q1?Q1jO1S1lO1S1mQ1JQ1>Q1?Q1=fBO1O1S1nO1Q1JQ1dQ1eQ1lO1O1S1oQ1dQ1eQ1nO1O1S1pO2O2O3Q1BQ14Q1pQ1oO2Q14Q12Q1mO2O2O2O2O2Q1BQ1PfCO1Q1BQ1:Q1;Q1<Q1SQ1TfCO1Q1=fCO1O2S1qO1O1O1Q14Q12Q1>Q1?Q1qO1O1O2O2O2f0Q14Q1WQ1=fDO1O1Q1WQ1SQ1TfDO1Q1=fDO1O2O1O2Q1BQ14Q1[Q1WQ1SQ1TfEO1Q1=fEO1O2S1rO1O1Q1\Q1\Q1[Q1WQ1=fEO1O1O1Q1]Q1^Q1JQ1KfEO1Q1LfEO1O2O2O2Q1_O2O2Q1BQ1:Q1`Q1rO1O1Q1BQ13Q10Q1>Q1?Q1rO1S1sO1S1tQ1JQ1>Q1?Q1=fEO1O1S1uO1Q1JQ1dQ1eQ1sO1O1S1vQ1dQ1eQ1uO1O1S1wO2O2O3Q1BQ14Q1wQ1vO2Q14Q12Q1tO2O2O2O2O2Q1BQ14Q1[Q1WQ1SQ1TfFO1Q1=fFO1O2S1xO1O1Q1\Q1\Q1[Q1WQ1=fFO1O1O1Q1]Q1^Q1JQ1KfFO1Q1LfFO1O2O2O2Q1_O2O2Q1BQ1:Q1`Q1xO1O1Q1BQ13Q10Q1>Q1?Q1xO1S1yO1S1zQ1JQ1>Q1?Q1=fFO1O1S1{O1Q1JQ1dQ1eQ1yO1O1S1|Q1dQ1eQ1{O1O1S1}O2O2O3Q1BQ14Q1}Q1|O2Q14Q12Q1zO2O2O2O2Q1BQ1PfGO1Q1BQ1:Q1;Q1<Q1SQ1TfGO1Q1=fGO1O2S1~O1O1O1Q14Q12Q1>Q1?Q1~O1O1O2O2O2f0Q14Q1[Q1WQ1SQ1TfHO1Q1=fHO1O2O1O1Q1\Q1\Q1[Q1WQ1=fHO1O1O1Q1]Q1^Q1JQ1KfHO1Q1LfHO1O2O2O2Q1_O2O2Q1BQ1:Q1`Q1SQ1TfIO1Q1=fIO1O2S20O1O1Q1BQ13Q10Q1>Q1?Q20O1S21O1S22Q1JQ1>Q1?Q1=fIO1O1S23O1Q1JQ1dQ1eQ21O1O1S24Q1dQ1eQ23O1O1S25O2O2O3Q1BQ14Q25Q24O2Q14Q12Q22O2O2O2O2Q1BQ1:Q1`Q1SQ1TfJO1Q1=fJO1O2S26O1O1Q1BQ13Q10Q1>Q1?Q26O1S27O1S28Q1JQ1>Q1?Q1=fJO1O1S29O1Q1JQ1dQ1eQ27O1O1S2:Q1dQ1eQ29O1O1S2;O2O2O3Q1BQ14Q2;Q2:O2Q14Q12Q28O2O2O2Q1BQ1PfKO1Q1BQ1:Q1;Q1<Q1SQ1TfKO1Q1=fKO1O2S2<O1O1O1Q14Q12Q1>Q1?Q2<O1O1O2O2O2f0Q1:Q1`Q1SQ1TfLO1Q1=fLO1O2O1O1Q1BQ13Q10Q1>Q1?Q1SQ1TfMO1Q1=fMO1O2O1S2=O1S2>Q1JQ1>Q1?Q1=fMO1O1S2?O1Q1JQ1dQ1eQ2=O1O1S2@Q1dQ1eQ2?O1O1S2AO2O2O3Q1BQ14Q2AQ2@O2Q14Q12Q2>O2O2O2Q1BQ13Q10Q1>Q1?Q1SQ1TfNO1Q1=fNO1O2O1S2BO1S2CQ1JQ1>Q1?Q1=fNO1O1S2DO1Q1JQ1dQ1eQ2BO1O1S2EQ1dQ1eQ2DO1O1S2FO2O2O3Q1BQ14Q2FQ2EO2Q14Q12Q2CO2O2Q1BQ1PfOO1Q1BQ1:Q1;Q1<Q1SQ1TfOO1Q1=fOO1O2S2GO1O1O1Q14Q12Q1>Q1?Q2GO1O1O2O2O2f0Q13Q10Q1>Q1?Q1SQ1TfPO1Q1=fPO1O2O1S2HO1Q1JQ1>Q1?Q1=fPO1O1S2IO1Q1JQ1dQ1eQ2HO1O1Q1dQ1eQ2IO1O1O2O2O3Q1BQ14Q1dQ1eQ1?Q1=fQO1O1O1O1Q1dQ1eQ1?Q1SQ1TfQO1Q1=fQO1O2O1S2JO1O1O2Q14Q12Q1>Q2JO1O2O2Q1BQ14Q1dQ1eQ1?Q1=fRO1O1O1O1Q1dQ1eQ1?Q1SQ1TfRO1Q1=fRO1O2O1S2KO1O1O2Q14Q12Q1>Q2KO1O2Q1BQ1PfSO1Q1BQ1:Q1;Q1<Q1SQ1TfSO1Q1=fSO1O2S2LO1O1O1Q14Q12Q1>Q1?Q2LO1O1O2O2O2f0Q14Q1dQ1eQ1?Q1=fTO1O1O1O1Q1dQ1eQ1?Q1SQ1TfTO1Q1=fTO1O2O1O1O1O2Q14Q12Q1>Q1?Q1SQ1TfUO1Q1=fUO1O2O1O1O2Q1MQ1PfVO1Q1BQ1:Q1`Q1SQ1TfVO1Q1=fVO1O2S2MO1O1S2NQ14Q12Q1>Q1?Q2MO1O1O2S2OO2fHQ1MQ2NQ2Of9f0O4O4i245Havo'pB0124i253_H2pB0125f1f0O2n2001000000121000000i261HpB0126i273_H1pB0127f1f0O2n2001000000121000000pB0126i285Hbwv'pB0128f1f0O2n2011000000121000000pB0126i293_H0pB0129f1f0O2n2011000000121000000pB0126i2:2_HpB012:f1f0O2n2011000000121000000S2Pi2;1apB212;i2<3HgepB012<f0O1Q11Q1VQ12O2g01A2fDfCfBfAf@f?f>f=f<f;f0f4f0O1f:f9f8f7f6f5Q1OfDfCfBfAf@f=f:f9f8f7f6f5f4f0O1O=OCQ1hQ2PpB212;pB0123f0O1n200100000021100011000i2=1opB212=i2>2HBpB212>i2?4HsldpB012?i2@4HnnDpB012@i2A4HnnLpB012Ai2B4HblZpB012Bi2C3HblpB012Ci2D3HslpB012Di2E3HolpB012Ei2F4HavopB012Fi2G4HbwvpB012Gi2H5HsendpB012Hi2I6HstratpB012Ii2J4HlevpB012Ji2K2HEpB012Ki2L2evpB012Li2M4donepB012Mi2N4wrappB012Ni2O1gpB012Oo").
Qed.

Lemma zho_evchain_budget_fast :
  forall g wrap done evs bw out avo bw' out' avo',
  EvChain evs bw out avo bw' out' avo' ->
  Forall (EvOk g wrap done) evs ->
  Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs ->
  Forall (fun ev => ls_blockstart (d_ls (fe_s ev)) < 0 ->
                    dg_max_dist g < fe_end ev - fe_start ev) evs ->
  0 < dg_level g -> dg_strategy g = 0 -> dg_sym_end g <= 49149 ->
  dg_max_dist g = 32506 ->
  bwv bw -> 0 <= avo ->
  Forall EvStepBudget evs.
Proof.
  intros g wrap done evs.
  induction evs as [|ev r IH];
    intros bw out avo bw' out' avo' HCh HOk HSn HSld Hlev Hstrat Hsend
           Hmaxd Hbwv Havo.
  - constructor.
  - cbn [EvChain] in HCh.
    destruct HCh as (Hbw & Hout & Havoe & HCh').
    pose proof (Forall_inv HOk) as HOk1.
    pose proof (Forall_inv_tail HOk) as HOkr.
    pose proof (Forall_inv HSn) as HSn1.
    pose proof (Forall_inv_tail HSn) as HSnr.
    pose proof (Forall_inv HSld) as HSld1.
    pose proof (Forall_inv_tail HSld) as HSldr.
    destruct HSn1 as (HTI & Hol & Hsl).
    destruct HTI as (Hbl & HblZ & HnnL & HnnD & _).
    assert (HblZ' : forall v, 0 <= v < 19 ->
              t_freq (ts_trees (d_ts (fe_s ev)) TK_BL) v = 0)
      by (intros v Hv; apply HblZ; change BL_CODES with 19; lia).
    destruct (zho_acct_thread_fast g wrap done ev HOk1 Hlev Hstrat Hsend
                ltac:(rewrite Hbw; exact Hbwv)
                ltac:(rewrite Havoe; exact Havo)
                Hol Hsl Hbl HblZ' HnnL HnnD
                ltac:(intro Hb; rewrite <- Hmaxd; exact (HSld1 Hb)))
      as (HB & Hbwv' & Havo').
    constructor; [exact HB|].
    exact (IH _ _ _ bw' out' avo' HCh' HOkr HSnr HSldr Hlev Hstrat Hsend
             Hmaxd Hbwv' Havo').
Qed.

(* ==========================================================================
   6.  LEMMA 1 (modulo the walk seam): one call at avail_out = bound + 1
       always succeeds within the bound, with bytes and the raw frame.
   ========================================================================== *)

Theorem zr_l1_raw_room1_of :
  DfFastEvX_STMT ->
  forall x, ZR_Input x ->
    exists enc, zr_deflate_room 1 1 (-15) x = Some enc
             /\ zlen enc <= zr_deflate_bound (-15) (zlen x)
             /\ Forall (fun b => 0 <= b < 256) enc
             /\ ZR_FramedRaw enc x.
Proof.
  intros HX x HIn.
  destruct HIn as (Hx & Hcap).
  destruct zr_g1m15_facts
    as (g & Eg & Hlvl & Hstrat & Hwrapg & Hse & _ & _ & _ & _ & Hgeom).
  (* dg_max_dist = 32506 at this config: the vm_compute
     step below computes it from the configuration
     table. *)
  assert (Hmaxd : dg_max_dist g = 32506).
  { assert (Eg' := Eg). vm_compute in Eg'. injection Eg' as Eg'.
    rewrite <- Eg'. reflexivity. }
  unfold zr_deflate_room, ZR_STRATEGY, defl_new.
  rewrite Eg. cbv iota.
  rewrite Hwrapg. cbv zeta.
  set (s1 := setD_strm
               (setZ_availout (zr_deflate_bound (-15) (zlen x) + 1)
                  (setZ_in x (d_strm (deflate_reset g 0))))
               (deflate_reset g 0)) in *.
  pose proof (SwDrain.zlen_nonneg x) as Hxn.
  pose proof (zr_bound_lo_raw (zlen x) Hxn) as HB.
  (* the entry *)
  assert (Hst1 : d_status s1 = INIT_STATE) by (vm_compute; reflexivity).
  assert (Havo1 : zs_availout (d_strm s1)
                  = zr_deflate_bound (-15) (zlen x) + 1)
    by (unfold s1; dsimp; reflexivity).
  assert (Hbw1 : bw_out (ts_bw (d_ts s1)) = [])
    by (vm_compute; reflexivity).
  rewrite (deflate_entry s1
             ltac:(rewrite Hst1; intro K; discriminate K)
             ltac:(rewrite Havo1; lia)
             Hbw1).
  rewrite (deflate_body_raw (setD_lastflush Z_FINISH s1)
             ltac:(dsimp; exact Hst1)
             ltac:(dsimp; unfold s1; dsimp; vm_compute; reflexivity)).
  set (sd := setD_status BUSY_STATE (setD_lastflush Z_FINISH s1)) in *.
  (* facts at the dispatch state *)
  assert (Hcfgsd : d_cfg sd = g) by (vm_compute; reflexivity).
  assert (Hwrapsd : d_wrap sd = 0) by (vm_compute; reflexivity).
  assert (Hstatsd : d_status sd = BUSY_STATE) by (vm_compute; reflexivity).
  assert (Hlssd : d_ls sd = d_ls (deflate_reset g 0))
    by (vm_compute; reflexivity).
  assert (Hbs0 : ls_blockstart (d_ls sd) = 0)
    by (rewrite Hlssd; vm_compute; reflexivity).
  assert (Houtsd : zs_out (d_strm sd) = [])
    by (unfold sd, s1; dsimp; reflexivity).
  assert (Havosd : zs_availout (d_strm sd)
                   = zr_deflate_bound (-15) (zlen x) + 1)
    by (unfold sd, s1; dsimp; reflexivity).
  assert (Hinsd : zs_in (d_strm sd) = x)
    by (unfold sd, s1; dsimp; reflexivity).
  assert (Hdnsd : zs_done (d_strm sd) = [])
    by (unfold sd, s1; dsimp; reflexivity).
  assert (Fbw : bw_out (ts_bw (d_ts sd)) = [])
    by (vm_compute; reflexivity).
  assert (Fbv : bw_valid (ts_bw (d_ts sd)) = 0)
    by (vm_compute; reflexivity).
  assert (Hbufsd : bw_buf (ts_bw (d_ts sd)) = 0)
    by (vm_compute; reflexivity).
  (* DsInv + DfSide + DfSnap at the dispatch state *)
  assert (HI : DsInv g 0 0 (fun _ => False) [] sd).
  { apply (dsinv_init g 15 15 0 x sd Hgeom).
    - exact Hcfgsd.
    - exact Hwrapsd.
    - exact Hlssd.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact Hinsd.
    - exact Hdnsd.
    - unfold sd, s1; dsimp; reflexivity.
    - split; intros K; discriminate K.
    - exact Hx. }
  assert (HSide : DfSide (d_ls sd)).
  { refine (conj _ (conj _ _)).
    - rewrite Hlssd. vm_compute. reflexivity.
    - rewrite Hlssd. vm_compute. reflexivity.
    - right. rewrite Hlssd. vm_compute. reflexivity. }
  assert (HSnapsd : DfSnap (d_ts sd)).
  { refine (conj _ (conj _ _)).
    - assert (E : d_ts sd = tr_init ts_new) by (vm_compute; reflexivity).
      rewrite E. exact treeinv_init.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity. }
  (* the extended walk (the frozen seam) *)
  assert (Havosd0 : 0 <= zs_availout (d_strm sd)) by (rewrite Havosd; lia).
  assert (HBsF : BsFloor g sd).
  { unfold BsFloor. rewrite Hbs0. intro K. lia. }
  destruct (HX g 15 15 0 0 (fun _ => False) [] sd
              Hgeom HI HBsF HSide Havosd0)
    as (bs & s' & evs & Efast & HFor & HCh & Hcons & Hdnx & Hout & FwS
        & FcS & Htile2 & HSnapw & HEvX & HBsF').
  assert (Edisp : dispatch Z_FINISH sd = (bs, s')).
  { rewrite (dispatch_fast sd).
    - exact Efast.
    - rewrite Hcfgsd, Hlvl. lia.
    - rewrite Hcfgsd. exact Hstrat. }
  rewrite (deflate_run_arm sd bs s' Hstatsd Edisp).
  (* the snap and seam threads, instantiated at level 1 *)
  destruct (HSnapw ltac:(rewrite Hlvl; lia) HSnapsd) as (HSn' & HSevs).
  pose proof (HEvX ltac:(rewrite Hlvl; lia)) as HXevs.
  assert (HSnX : Forall (fun ev => fe_last ev = 0 ->
                    ts_symnext (d_ts (fe_s ev)) = dg_sym_end g) evs)
    by (eapply Forall_impl; [|exact HXevs]; intros ev HP; exact (proj1 HP)).
  assert (HSldX : Forall (fun ev => ls_blockstart (d_ls (fe_s ev)) < 0 ->
                    dg_max_dist g < fe_end ev - fe_start ev) evs)
    by (eapply Forall_impl; [|exact HXevs]; intros ev HP; exact (proj2 HP)).
  (* per-event budgets *)
  assert (Hbwv0 : bwv (ts_bw (d_ts sd)))
    by (unfold bwv; rewrite Fbv; unfold Buf_size; lia).
  pose proof (zho_evchain_budget_fast g 0 (zs_done (d_strm s')) evs
                _ _ _ _ _ _ HCh HFor HSevs HSldX
                ltac:(rewrite Hlvl; lia) Hstrat ltac:(rewrite Hse; lia)
                Hmaxd Hbwv0 Havosd0) as HBud.
  (* the tile from 0 *)
  destruct Htile2 as (te & Htile0 & Hte).
  assert (Htile : EvTile evs 0 te).
  { replace 0 with (0 + ls_blockstart (d_ls sd)) by (rewrite Hbs0; lia).
    exact Htile0. }
  assert (Hsp0 : Forall (fun ev => 0 <= fe_end ev - fe_start ev) evs).
  { eapply Forall_impl; [|exact HFor].
    intros ev HE.
    destruct HE as (_ & _ & _ & _ & _ & _ & Hspan & _). lia. }
  assert (Hte0 : 0 <= te)
    by (pose proof (evtile_nonneg evs 0 te Htile Hsp0); lia).
  assert (Hdone_le : zlen (zs_done (d_strm s')) <= zlen x).
  { rewrite Hdnsd, Hinsd in Hcons. cbn [app] in Hcons.
    rewrite <- Hcons, g6_zlen_app.
    pose proof (SwDrain.zlen_nonneg (zs_in (d_strm s'))).
    lia. }
  assert (HT : 0 <= te <= zlen x) by lia.
  assert (Esym : dg_sym_end g = 49149) by exact Hse.
  (* the block count *)
  assert (Hblocks : Z.of_nat (length evs) <= zr_hnblocks (zlen x)).
  { unfold zr_hnblocks.
    destruct Hout as [HL | HR].
    - destruct HL as (evs0 & evf & Ee & H0s & Hl1 & _ & _ & _ & _ & _ & _).
      subst evs.
      destruct (evtile_split evs0 [evf] 0 te Htile) as (m & Ht0 & Ht1).
      assert (HFull : Forall (fun ev => 16383 <= fe_end ev - fe_start ev)
                        evs0).
      { rewrite Forall_forall. intros ev Hin.
        rewrite Forall_forall in HFor, HSnX, H0s.
        assert (Hin' : In ev (evs0 ++ [evf]))
          by (apply in_or_app; left; exact Hin).
        exact (evsnap_min_span g 0 (zs_done (d_strm s')) ev (HFor ev Hin')
                 Esym (HSnX ev Hin') (H0s ev Hin)). }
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
        rewrite Forall_forall in HFor, HSnX, H0all.
        exact (evsnap_min_span g 0 (zs_done (d_strm s')) ev (HFor ev Hin)
                 Esym (HSnX ev Hin) (H0all ev Hin)). }
      pose proof (evtile_full_count evs 0 te Htile HFull) as Hcnt.
      assert (Hq : Z.of_nat (length evs) <= zlen x / 16383).
      { apply Z.div_le_lower_bound; lia. }
      lia. }
  (* the fits ledger at (B = bound + 1, hdr = 0, troom = 1) *)
  assert (H1avo : 1 <= zs_availout (d_strm s')).
  { refine (zr_bound_fits_p x evs (ts_bw (d_ts sd)) (ts_bw (d_ts s'))
             (zs_out (d_strm sd)) (zs_out (d_strm s'))
             (zs_availout (d_strm sd)) (zs_availout (d_strm s'))
             (zr_deflate_bound (-15) (zlen x) + 1) 0 1
             (conj Hxn Hcap)
             HCh te HT Htile HBud Hblocks
             _ _ _ _).
    - rewrite Houtsd. reflexivity.
    - rewrite (zbits_eqn _ ltac:(rewrite Fbv; lia)).
      rewrite Fbw, Fbv. reflexivity.
    - rewrite Havosd. ring.
    - unfold zr_deflate_bound, zr_wraplen.
      replace (Z.ltb (-15) 0) with true by reflexivity.
      rewrite !Z.shiftr_div_pow2 by lia.
      replace (2 ^ 12) with 4096 by reflexivity.
      replace (2 ^ 14) with 16384 by reflexivity.
      replace (2 ^ 25) with 33554432 by reflexivity.
      pose proof (zr_room_shifts (zlen x)
                    ltac:(unfold ZR_MAX_INPUT in Hcap; lia)) as Hr.
      lia. }
  (* the outcome: the exhausted arms are refuted, FinishDone remains *)
  destruct Hout as [HL | HR].
  2:{ destruct HR as (_ & Eav0 & _). exfalso. lia. }
  destruct HL as (evs0 & evf & Ee & H0s & Hl1 & Htilez & Ein' & Edone'
                  & HK & Hti' & Hbs2).
  destruct Hbs2 as [(Ebs & Eav0)|(Ebs & Hav1)].
  { exfalso. lia. }
  rewrite Ebs.
  cbv iota.
  assert (Ewleb : Z.leb (d_wrap (setD_status FINISH_STATE s')) 0 = true).
  { change (d_wrap (setD_status FINISH_STATE s')) with (d_wrap s').
    rewrite FwS, Hwrapsd. reflexivity. }
  rewrite Ewleb. cbv iota.
  change (Z.eqb Z_STREAM_END Z_STREAM_END) with true.
  cbv iota.
  change (zs_out (d_strm (setD_status FINISH_STATE s')))
    with (zs_out (d_strm s')).
  exists (zs_out (d_strm s')).
  split; [reflexivity|].
  (* the bound: conservation *)
  destruct (zho_evchain_avail_eq evs _ _ _ _ _ _ HCh Havosd0)
    as (_ & Hsum).
  rewrite Houtsd, Havosd in Hsum.
  change (zlen []) with 0 in Hsum.
  split; [lia|].
  (* byte range *)
  assert (Hbytes : Forall (fun b => 0 <= b < 256) (zs_out (d_strm s'))).
  { destruct (evchain_out_bytes evs _ _ _ _ _ _ HCh
                ltac:(unfold BwBytes; rewrite Fbw; constructor)
                ltac:(rewrite Houtsd; constructor))
      as (Hout' & _).
    exact Hout'. }
  split; [exact Hbytes|].
  (* the frame: input fully consumed, then the decode engine *)
  assert (Edx : zs_done (d_strm s') = x)
    by (rewrite Edone', Hdnsd, Hinsd; reflexivity).
  assert (HSpan : Forall ZR_SpanGuard evs).
  { rewrite Ee in HFor, HSevs |- *.
    apply Forall_forall. intros ev Hin.
    assert (HOev : EvOk g 0 (zs_done (d_strm s')) ev)
      by (exact (proj1 (Forall_forall _ _) HFor ev Hin)).
    assert (HSev : DfSnap (d_ts (fe_s ev)))
      by (exact (proj1 (Forall_forall _ _) HSevs ev Hin)).
    destruct HSev as (HT' & Ho & Hst).
    destruct HT' as (Hblc & Hblf & HdlL & HdlD & HdlBL).
    apply (span_guard_holds g 0 (zs_done (d_strm s')) ev HOev
             ltac:(rewrite Hlvl; lia)
             ltac:(rewrite Hse; lia)
             Ho Hst Hblc
             ltac:(intros v Hv; apply Hblf; unfold BL_CODES; exact Hv)
             HdlL HdlD). }
  assert (HDyn : Forall (fun e => ZR_DynEntry (d_ts (fe_s e))) evs).
  { apply Forall_forall. intros ev Hin.
    assert (HSev : DfSnap (d_ts (fe_s ev)))
      by (exact (proj1 (Forall_forall _ _) HSevs ev Hin)).
    destruct HSev as (HT' & _ & _).
    apply treeinv_dynentry.
    - exact HT'.
    - destruct HT' as (_ & Hblf & _).
      intros i Hi. apply Hblf. unfold BL_CODES. exact Hi.
    - apply maxcd_all. }
  rewrite Ee in HFor, HCh, HSpan, HDyn.
  pose proof (body_decodes g 0 x sd s' evs0 evf (zs_out (d_strm s')) []
           ltac:(rewrite Hlvl; lia) Hx HFor HCh
           Houtsd Fbw Fbv Hbufsd
           ltac:(rewrite Havosd; lia)
           H0s Hl1
           ltac:(rewrite <- Ee;
                 replace 0 with (0 + ls_blockstart (d_ls sd))
                   at 1 by (rewrite Hbs0; lia);
                 exact Htilez)
           Edx
           ltac:(cbn [app]; reflexivity)
           ltac:(lia)
           HSpan HDyn) as BD.
  exact (proj1 BD).
Qed.

(* ==========================================================================
   7.  The seam, proved: the unconditional counterfactual face.
   ========================================================================== *)

Theorem zr_l1_raw_room1 :
  forall x, ZR_Input x ->
    exists enc, zr_deflate_room 1 1 (-15) x = Some enc
             /\ zlen enc <= zr_deflate_bound (-15) (zlen x)
             /\ Forall (fun b => 0 <= b < 256) enc
             /\ ZR_FramedRaw enc x.
Proof.
  exact (zr_l1_raw_room1_of DfFast.deflate_fast_finish).
Qed.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Print Assumptions zr_l1_raw_none_exact.
Print Assumptions zr_l1_raw_none_exact_nonvacuous.
Print Assumptions zr_l1_raw_room1_of.
Print Assumptions zr_l1_raw_room1.
Unset Printing All.
