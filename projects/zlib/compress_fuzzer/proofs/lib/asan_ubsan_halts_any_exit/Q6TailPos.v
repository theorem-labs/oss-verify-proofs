(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn ZBitsBridge Checksum ChecksumThy
  InflateFast Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZRepro ZReproQ6A ZReproL0C ZReproL0E ZReproQ6C GtAdlerChunk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require W2Stream.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Q6TailPos () := "I47Corelib7Numbers7BinNums1Z00K47Corelib4Init5Logic2eq01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z4onesK47Corelib7Numbers7BinNums8positive02C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z=mod_pos_boundK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z9land_onesK46Stdlib9micromega=RingMicromega3Op203C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z7div_divC47Corelib4Init5Logic3notK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1Z7div_posC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC46Stdlib6ZArith4ZdivAZ_div_mod_eq_fullC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z9mod_smallK46Stdlib9micromega5Tauto8GFormula05C56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   0.  Byte ranges.
   ========================================================================== *)

Lemma u8_range : forall x, 0 <= u8 x < 256.
Proof. intro x. unfold u8. apply Z.mod_pos_bound. lia. Qed.

Lemma land255_range : forall x, 0 <= Z.land x 255 < 256.
Proof.
  ltac2:(KReplay.run1 (kr_t_Q6TailPos ()) [] "p%1p'2g0000S10g000NS11Q10g000hS12g001FS13Q13Q13Q13Q13Q13Q13g001kS14O1O1O1O1O1O1O1O1S15O2g002PS16Q10g002jQ12g003HS17Q17Q17Q14O1O1O1S18O1S19O1S1:Q15O3g003mQ10Q1:Q10g004IS1;g004dS1<g005@S1=g005^S1>f2f0O2S1?O2g006<S1@Q1?Q12Q17Q17Q17Q17Q17Q18O1O1O1O1O1O1S1AO2O2i201zpB0120g006XQ10g0076f1g007VQ12Q17Q14O1O1Q19O2O2Q10Q1;Q1<Q1=f0O2Q1@f0Q1AO2O2pB0120g0083f1Q1Ag008ZS1Bg009:S1CO1g009fS1DQ1CO1g00:FS1EQ10O1g00:dS1FQ10O1g00;BS1Gg00;fS1HQ10O1g00<QS1Ig00=0S1JQ1Jg00=PS1Kg00>0S1LQ10g00>[S1MQ10Q1=O2S1Ng00?>Q1MQ10Q1AO2O4g00?eS1OO7g00@EQ1HQ10O1Q1KO2S1Pg00@gf0f2Q11g00AYS1Qg00B9S1RO2Q16Q1Qg00BYf0f2O2Q1RO3dg00CEQ10Q1=f1O3O4S1Si214__ffpB2121i228__varmappB2122i235__witpB2123Q1@Q1=Q1AO2f0i247__arithpB2124O3Q1>f1Q1:O2g00Cdf1Q19Q1BQ1CO1Q1DQ1CO1Q1EQ10O1Q1FQ10O1Q1GQ1HQ10O1Q1IQ1JQ1JQ1KQ1LQ10Q1Ng00DGQ1MQ10Q19O2O4Q1OO7Q1PQ1SpB2121pB2122pB2123Q1<Q1=Q19O2f0pB2124O3O6Q15f0O6i251HpB2125i261xpB0126o").
Qed.

(* ==========================================================================
   1.  The aligned pull: a byte-aligned reader holding at least 32 bits
       of stream reaches bits = 32 exactly, preserving stream and wf.
       (Alignment is FREE at both call sites: availability 32 or 64
       forces bits = 8k.)
   ========================================================================== *)

Lemma inf_nb_align_go : forall f b,
  br_wf b ->
  br_bits b mod 8 = 0 ->
  br_bits b <= 32 ->
  32 <= br_bits b + 8 * br_have b ->
  32 <= br_bits b + 8 * Z.of_nat f ->
  exists b', inf_nb_go f 32 b = NBOk b'
    /\ br_bits b' = 32
    /\ 8 * br_have b' = br_bits b + 8 * br_have b - 32
    /\ br_stream b' = br_stream b
    /\ br_wf b'.
Proof.
  induction f as [|k IH]; intros b Hwf Hmod Hle Hav Hfuel.
  - assert (Hb : br_bits b = 32) by (cbn in Hfuel; lia).
    exists b. cbn [inf_nb_go].
    rewrite Hb, Z.ltb_irrefl.
    split; [reflexivity|].
    split; [reflexivity|].
    split; [lia|].
    split; [reflexivity|].
    exact Hwf.
  - cbn [inf_nb_go].
    destruct (Z.ltb_spec (br_bits b) 32) as [Hlt|Hge].
    + assert (Hhpos : 0 < br_have b) by lia.
      assert (EP : br_pullbyte b
        = Some {| br_in := br_in b; br_have := br_have b - 1;
                  br_next := br_next b + 1;
                  br_hold := br_hold b
                     + Z.shiftl (br_in b (br_next b)) (br_bits b);
                  br_bits := br_bits b + 8 |}).
      { unfold br_pullbyte.
        rewrite (proj2 (Z.eqb_neq (br_have b) 0) ltac:(lia)). reflexivity. }
      set (b1 := {| br_in := br_in b; br_have := br_have b - 1;
                    br_next := br_next b + 1;
                    br_hold := br_hold b
                       + Z.shiftl (br_in b (br_next b)) (br_bits b);
                    br_bits := br_bits b + 8 |}) in *.
      assert (Hwf1 : br_wf b1)
        by (apply (br_wf_pullbyte b b1 Hwf ltac:(lia) EP)).
      assert (Hst1 : br_stream b1 = br_stream b)
        by (apply (br_stream_pullbyte b b1 Hwf EP)).
      assert (Hb24 : br_bits b <= 24)
        by (pose proof (Z_div_mod_eq_full (br_bits b) 8); lia).
      assert (Hmod1 : br_bits b1 mod 8 = 0).
      { unfold b1; cbn [br_bits].
        replace (br_bits b + 8) with (br_bits b + 1 * 8) by lia.
        rewrite Z.mod_add by lia. exact Hmod. }
      rewrite EP.
      destruct (IH b1 Hwf1 Hmod1
                  ltac:(unfold b1; cbn [br_bits]; lia)
                  ltac:(unfold b1; cbn [br_bits br_have]; lia)
                  ltac:(unfold b1; cbn [br_bits]; lia))
        as (b' & E & Hb' & Hh' & Hs' & Hwf').
      exists b'.
      split; [exact E|].
      split; [exact Hb'|].
      split; [unfold b1 in Hh'; cbn [br_bits br_have] in Hh'; lia|].
      split; [rewrite Hs'; exact Hst1|].
      exact Hwf'.
    + assert (Hb : br_bits b = 32) by lia.
      exists b.
      split; [reflexivity|].
      split; [exact Hb|].
      split; [lia|].
      split; [reflexivity|].
      exact Hwf.
Qed.

Lemma inf_nb_align32 : forall b,
  br_wf b ->
  br_bits b mod 8 = 0 ->
  br_bits b <= 32 ->
  32 <= br_bits b + 8 * br_have b ->
  exists b', inf_nb 32 b = NBOk b'
    /\ br_bits b' = 32
    /\ 8 * br_have b' = br_bits b + 8 * br_have b - 32
    /\ br_stream b' = br_stream b
    /\ br_wf b'.
Proof.
  intros b Hwf Hmod Hle Hav.
  unfold inf_nb.
  change (Z.to_nat 32) with 32%nat.
  apply inf_nb_align_go; auto.
  change (Z.of_nat 32) with 32.
  destruct Hwf as (Hb & _). lia.
Qed.

(* ==========================================================================
   2.  Stream algebra: four bytes as one 32-bit write; the pinned hold.
   ========================================================================== *)

Lemma bytes4_write32 : forall c0 c1 c2 c3,
  0 <= c0 < 256 -> 0 <= c1 < 256 -> 0 <= c2 < 256 -> 0 <= c3 < 256 ->
  bytes_bits [c0; c1; c2; c3]
  = write_bits 32 (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3).
Proof.
  intros c0 c1 c2 c3 H0 H1 H2 H3.
  rewrite !bytes_bits_cons, bytes_bits_nil, app_nil_r.
  rewrite !byte_bits_write_bits.
  replace (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3)
    with (c0 + (c1 + (c2 + c3 * 2 ^ Z.of_nat 8) * 2 ^ Z.of_nat 8)
               * 2 ^ Z.of_nat 8)
    by (change (2 ^ Z.of_nat 8) with 256; lia).
  change 32%nat with (8 + 24)%nat.
  rewrite (write_bits_split 8 24)
    by (change (2 ^ Z.of_nat 8) with 256; lia).
  change 24%nat with (8 + 16)%nat.
  rewrite (write_bits_split 8 16)
    by (change (2 ^ Z.of_nat 8) with 256; lia).
  change 16%nat with (8 + 8)%nat.
  rewrite (write_bits_split 8 8)
    by (change (2 ^ Z.of_nat 8) with 256; lia).
  rewrite <- ?app_assoc.
  reflexivity.
Qed.

Lemma bytes_bits_app : forall xs ys,
  bytes_bits (xs ++ ys) = bytes_bits xs ++ bytes_bits ys.
Proof.
  induction xs as [|x r IH]; intro ys; [reflexivity|].
  cbn [app]. rewrite !bytes_bits_cons, IH, app_assoc. reflexivity.
Qed.

Lemma app_skipn32 : forall (l1 l2 : list bool),
  length l1 = 32%nat -> skipn 32 (l1 ++ l2) = l2.
Proof.
  intros l1 l2 HL.
  rewrite skipn_app.
  replace (skipn 32 l1) with (@nil bool)
    by (rewrite <- HL; symmetry; apply skipn_all).
  replace (32 - length l1)%nat with 0%nat by lia.
  reflexivity.
Qed.

(** The wrapper's [br_stream] (ZReproQ6A) and the bridge's are the same
    function by delta; the bridge's [skipn] lemmas transport across. *)
Lemma br_stream_agree : forall b,
  br_stream b = ZBitsBridge.br_stream b.
Proof. reflexivity. Qed.

(** A reader parked at bits = 32 whose stream opens with a pinned
    32-bit write holds exactly that value. *)
Lemma hold32_of_stream : forall b v rest,
  br_wf b -> br_bits b = 32 ->
  br_stream b = write_bits 32 v ++ rest ->
  0 <= v < 4294967296 ->
  br_hold b = v.
Proof.
  intros b v rest Hwf Hb Hs Hv.
  pose proof (br_read_agree 32 b Hwf ltac:(lia)) as HR.
  change (Z.to_nat 32) with 32%nat in HR.
  rewrite Hs in HR.
  rewrite read_bits_write_bits in HR
    by (change (2 ^ Z.of_nat 32) with 4294967296; exact Hv).
  injection HR as HR1 _.
  unfold br_bits_of in HR1.
  destruct Hwf as (_ & Hh & _ & _).
  rewrite Hb in Hh.
  change (Z.shiftl 1 32) with 4294967296 in Hh.
  replace (Z.shiftl 1 32 - 1) with (Z.ones 32) in HR1 by reflexivity.
  rewrite Z.land_ones in HR1 by lia.
  rewrite Z.mod_small in HR1 by (change (2 ^ 32) with 4294967296; lia).
  lia.
Qed.

(** LE recomposition: [zr_le32]'s bytes reassemble to the value. *)
Lemma le32_assemble : forall v, 0 <= v < 4294967296 ->
  Z.land v 255 + 256 * Z.land (Z.shiftr v 8) 255
  + 65536 * Z.land (Z.shiftr v 16) 255
  + 16777216 * Z.land (Z.shiftr v 24) 255 = v.
Proof.
  ltac2:(KReplay.run1 (kr_t_Q6TailPos ()) [] "p%1p%2p%3p%4p'2g0000S10g004IS11g004dS12g005@S13f0O2S14g006<S15f0g000hS16g003HS17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17g001kS18O1O1S19O1S1:O1S1;O1O1O1O1S1<O1O1O1O1O1O1O1O1S1=O1O1O1O1O1O1O1O1S1>O1O1O1O1O1O1O1O1O1S1?O2S1@O2g006XS1AQ10g00DnS1Bf1g007VS1CQ16Q17Q18O1O1S1DQ16Q1:O1S1EO2S1FO2Q10g002PS1GQ10g00EKS1HQ1HQ1Hg005^S1If2Q16g001FS1JQ1JQ1JQ1JQ1JQ1JQ1JQ18O1O1S1KO1O1O1O1O1O1S1LO2S1Mg00EhS1NQ16Q1<O1S1OQ1If0Q1LO2S1PO2O2Q1NQ16Q1=O1S1QQ1Ig00FES1Rf2Q16Q1;O1S1SO2Q1LO2O2O2Q1NQ16Q1>O1S1TQ1IQ1Rf2Q16Q17Q17Q17Q1JQ18O1O1S1UO1O1O1S1VO2Q1LO2O2S1WO2f2O3i201zpB0120Q1AQ10Q1Bf1Q1CQ1DQ1SO2S1XO2Q10Q1GQ10Q1HQ1HQ1HQ1MQ1NQ1OQ1IQ1Bf2Q1FO2S1YQ1LO2O2O2S1ZQ1NQ1QQ1PO2O2Q1WO2f2O3pB0120Q1AQ10Q1Bf1Q1CQ1DQ1VO2S1[O2Q10Q1GQ10Q1HQ1HQ1ZQ1NQ1QQ1IQ1Bf2Q1XO2S1\Q1LO2O2O2Q1NQ1TQ1PO2O2f2O3pB0120g000NS1]Q10Q1LO2Q1GQ10g002jQ1EO1S1^Q1LO3g003mS1_Q10Q1^Q10Q1GQ10Q1HQ1HQ1HQ1If3f0O2Q1NQ1OQ1IQ1Bf3Q1FO2S1`f0O2O2O2Q1NQ1QQ1IQ1Bf3Q1XO2S1af0O2O2O2Q1NQ1TQ1IQ1Bf3Q1[O2S1bf0O2O2O2f3O3pB0120Q1AQ10g0076S1cf2Q1FO2Q10Q1GQ10Q1HQ1HQ1Hf0Q1NQ1OQ1IQ1`Q1^O2O2O2Q1NQ1QQ1IQ1aQ1^O2O2S1dO2Q1NQ1TQ1IQ1bQ1^O2O2S1eO2f3O3pB0120Q1AQ10Q1cQ1YQ1FO2Q10Q1GQ10Q1HQ1HQ1HQ1cf3Q1FO2S1fQ1NQ1Of0O2O2Q1dO2Q1eO2f3O3pB0120Q1AQ10Q1cQ1\Q1FO2Q10Q1GQ10Q1HQ1HQ1HQ1fQ1NQ1OQ1cQ1`Q1FO2O2O2S1gQ1NQ1Qf0O2O2Q1eO2f3O3pB0120Q1AQ10Q1cQ1Bf2Q1[O2S1hQ1FO2Q10Q1GQ10Q1HQ1HQ1gQ1NQ1QQ1cQ1aQ1FO2O2O2Q1NQ1Tf0O2S1iO2f3O3pB0120Q1AQ10Q1Bf2Q1NQ1OQ1OO2S1jO2Q10Q1GQ10f0Q1aO3pB0120Q1]Q10Q1\O2Q1BQ1Bf2Q1OO2S1kQ1OO2S1lg00FeS1mf2Q1OQ1OQ11Q12Q13f2O2S1nQ15f2Q1?O2S1og00GFQ1GQ10Q1OQ13O3S1pO1S1qf1Q12Q13f4O2S1rQ15f5Q1?O2S1sg008ZS1tg009:S1uO1g009fS1vQ1uO1g00:FS1wQ10O1g00:dS1xQ10O1g00G_g00;fS1yQ10O1g00<QS1zg00=0S1{Q1{g00=PS1|g00;BS1}Q1yQ10O1Q1zQ1{Q1{Q1|g00>0S1~Q10g00>[S20Q10Q1OO2S21g00HCS22Q20Q10Q13O2S23O4g00?eS24O7O6S25g00@EQ1yQ10O1Q1|O2S26g00@gf0f2Q1]g00AYS27g00B9S28O2Q1GQ27g00BYf0f2O2Q28O3dg00CEQ10Q13f1O3O4S29i214__ffpB2121i228__varmappB2122i235__witpB2123Q1pg00HjpB1000S2:f0i247__arithpB2124S2;i252H0pB0125i261HpB0126f1f0O2n2011000000121000000Q11Q1nQ1oQ15Q13Q1OO2S2<f1Q1rQ1sQ1tQ1uO1Q1vQ1uO1Q1wQ10O1Q1xQ10O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23g00?>S2=Q21O4Q24O7Q26Q29pB2121pB2122pB2123Q2<f0pB2124S2>pB0125pB0126f1f0O2n2011000000121000000O5O6Q1GQ10Q1lQ1\O3Q1_Q10Q1BQ1Bf3Q1OO2S2?Q1OO2S2@Q10Q1GQ10Q1HQ1HQ1HQ1cf4Q1OO2S2AQ1NQ1OQ1cQ1Bf4Q1OO2S2BQ1OO2O2O2Q1NQ1QQ1cf0Q1OO2S2CO2O2Q1NQ1TQ1cQ1Bf4Q1[O2S2DQ1OO2O2O2f4O3pB0120Q1AQ10Q1BQ2?Q1jO2S2EQ10Q1GQ10f0Q2DO3pB0120S2FQ1AQ10Q1Bf3Q1NQ1OQ1jO2S2GO2Q2FQ1]Q10Q1bO2Q2EQ1mf3Q1OQ1jQ11Q12Q13f3O2S2HQ15f3Q1?O2S2IQ1qf2Q12Q13f5O2S2JQ15f6Q1?O2S2KQ2;pB0125pB0126f1f0O2n2011000000121000000S2LQ11Q2HQ2IQ15Q13Q1jO2S2Mf2Q2JQ2KQ1tQ1uO1Q1vQ1uO1Q1wQ10O1Q1xQ10O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23Q2=g00IGS2NQ10Q21Q21O3S2OO4Q24O7Q26Q29pB2121pB2122pB2123Q2Mf0pB2124pB0125pB0126f1f0O2n2011000000121000000O5O6Q1BQ2@Q1OO2S2PQ1mQ2?Q1OQ1OQ2LQ11Q2HQ2IQ2<f2Q2JQ2KQ2>pB0125pB0126f1f0O2n2011000000121000000O5O6Q1GQ10Q2PQ1bO3Q1_Q10Q1BQ1BQ2BQ1OO2S2QQ1OO2S2RQ10Q1GQ10Q1HQ1HQ1HQ1cf5Q1OO2Q1NQ1OQ1cQ1Bf5Q1OO2S2SQ1OO2O2O2Q1NQ1QQ1cQ1BQ2SQ1OO2S2TQ1OO2O2O2Q1NQ1TQ2CO2O2f5O3pB0120g00IjS2UQ2QQ1OQ1OQ11Q1rQ15f4Q1?O2S2VQ2<f3Q12Q13f6O2S2WQ15f7Q1?O2S2XQ2>pB0125pB0126f1f0O2n2011000000121000000S2YQ2UQ2BQ1OQ1jQ2YQ2Uf4Q1OQ2GQ2YQ11Q1rQ2VQ15f5Q1NQ1OQ2GO2S2ZO2f3Q2WQ2XQ10Q1tQ1uO1Q1vQ1uO1g00JVS2[Q10f1O2S2\Q1xQ10O1g00K4S2]Q1yQ10O1Q1zQ1{Q1{Q1|Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10g00KXS2^Q10Q18O2S2_Q2=Q20Q10Q1?O2O4Q24O7g00L;S2`Q1{O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q2_Q2=Q2NQ10Q21Q2NQ10Q21Q2OO3O3O4Q24O7O8Q26Q29pB2121pB2122pB2123i274__x1pB0127Q10Q1@Q15f1Q2ZO2pB1000pB1127f0f9f1O2pB2124pB0125pB0126f1f0O2n2011000010121000000O5O5O5Q15Q2RQ1OO2g00L]S2aQ2TQ1OQ2aQ2SQ1OQ2af5Q1Og00M>S2bQ2TQ1OO2S2cQ12Q13Q2TO2Q12Q13Q1OO2S2dQ12Q13Q1BQ1BQ1Bf7Q1OO2S2eQ1OO2S2fQ1OO2O2pB1000pB1000S2gQ2bf6Q1OO2S2hQ2WQ2dQ12Q13Q1Bf8Q1OO2S2iO2S2jpB1000pB1000S2kQ2bQ2eQ1OO2S2lQ12Q13Q2eO2Q2dQ12Q13Q1BQ1Bf9Q1OO2S2mQ1OO2S2nO2S2opB1000pB1000S2pg00MoS2qf8Q1OO2S2rQ1qQ1GQ10f9Q1HQ1NQ1OQ2mO2Q1cf9Q1OO2S2sO2O3pB1000S2tg0083S2uf9Q1OO2S2vQ2<Q11Q12Q13Q1cf:Q1OO2S2wO2Q15Q2wQ1OO2O2pB1000S2xg00NPS2yf:Q1OO2S2zQ15Q1OQ13O2S2{Q11Q15Q1OQ1cf;Q1OO2S2|O2Q12Q2|Q13O2O2pB1000S2}g00O7S2~f;Q1OO2S30Q1pQ1GQ10Q1Bf<Q1OO2S31Q13O3pB1000S32g00O]S33f<Q1OO2S34Q1pQ1GQ10Q1cf=Q1OO2S35f=O3pB1000S36Q1Bf=Q1OO2S37Q10Q1cf>Q1OO2S38Q10Q2qf1Q1OO2S39Q1qQ1GQ10f2Q1HQ1NQ1OQ1kO2Q1cf2Q1OO2O2O3pB1000S3:Q2uf2Q1OO2S3;Q2<Q11Q12Q13Q1cf3Q1OO2S3<O2Q15Q3<Q1OO2O2pB1000S3=Q2yf3Q1OO2S3>Q2{Q11Q15Q1OQ2AO2Q12Q2AQ13O2O2pB1000S3?Q2~f4Q1OO2S3@Q1pQ1GQ10Q2SQ13O3pB1000S3AQ33f5Q1OO2S3BQ1pQ1GQ10Q1cf6Q1OO2S3Cf6O3pB1000S3DQ1Bf6Q1OO2S3EQ10Q1cf7Q1OO2S3FQ10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q11Q12Q13fMO2S3GQ15fMQ1?O2S3HQ12Q13fNO2S3IfLQ12Q13fOO2S3JQ15fPQ1?O2S3KfJf1O1Q2dQ12Q13fDO2S3LpB1000S3MQ10Q1tQ1uO1Q1vQ1uO1Q2\Q1xQ10O1Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23g00DGS3NQ2_O4Q24O7S3OQ2`Q1{O1Q3OO8Q26Q29pB2121pB2122pB2123pB0127Q10Q14Q12Q13f1O2S3PpB1000pB1127f0fSf3O2pB2124i286__sat5pB2128i293H15pB0129i2:3H14pB012:f1f0O2n2011000000121000000i2;2r1pB212;i2<2q1pB212<i2=3H13pB212=i2>3H12pB212>i2?3H11pB212?i2@3H10pB212@i2A2H9pB212Ai2B2r0pB212Bi2C2q0pB212Ci2D2H8pB212Di2E2H7pB212Ei2F2H6pB212Fi2G2H5pB212Gi2H2H4pB212Hi2I1rpB212Ii2J1qpB212Ji2K2H3pB212Ki2L2H2pB212Li2M2H1pB212MpB2125pB2126i2N6__sat4pB212NpB2128i2O6__sat6pB212OQ2cQ2gQ2hQ2kQ2lQ2pQ2rQ2tQ2vQ2xQ2zQ2}Q30Q32Q34Q36Q37Q10Q38Q10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q11Q3GQ3HQ2<fLQ3JQ3KfJf1O1Q3MQ2>pB2128pB0129pB012:f1f0O2n2011000000121000000pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB2125pB2126pB212NpB2128pB212OS3QO4Q3QO4Q3QO4Q12Q13Q1BQ2TQ1OO2O2Q1AQ10Q1BQ1BQ3EQ1OO2S3RQ1OO2S3SQ10Q1GQ10Q1HQ1HQ1HQ3FQ1NQ1OQ1cQ2eQ1OO2S3TO2O2Q1NQ1QQ1cQ2fQ1OO2O2O2Q1iO2f7O3pB0120g00PCS3Uf6Q1OO2Q1GQ10f6Q1HQ1NQ1OQ3EO2Q3CO2O3Q3UQ2eQ1OO2Q1GQ10Q2eQ1HQ1NQ1OQ2fO2Q3TO2O3Q3UQ1BQ2iQ1OO2S3VQ1OO2Q1GQ10Q3VQ1HQ1NQ1OQ1BQ3VQ1OO2S3WO2Q1cQ3VQ1OO2O2O3Q2uf9Q1Og00PjS3XQ2nQ1OO2Q2oQ2dQ12Q13Q1cQ1BQ1Bf;Q1OO2Q1OO2S3YQ1OO2S3ZO2S3[pB1000pB1000Q2bQ1BQ1Bf:Q1OO2S3\Q1OO2S3]Q1OO2Q12Q13Q3]O2S3^Q2dQ12Q13Q1BQ1BQ31Q1OO2S3_Q1OO2O2pB1000pB1000Q3Xf;Q1OO2Q12Q13f;O2S3`Q2dQ12Q13Q35O2pB1000pB1000Q2bf<Q1OO2Q12Q13f<O2S3aQ2dQ12Q13Q1Bf>Q1OO2S3bO2S3cpB1000pB1000Q3XQ37Q1OO2Q12Q13Q37O2Q2dQ12Q13Q1cQ1Bf?Q1OO2S3dQ1OO2O2pB1000pB1000Q2bQ3bQ1OO2Q3cQ2dQ12Q13Q1BQ1Bf@Q1OO2S3eQ1OO2O2pB1000pB1000Q2qf?Q1OO2Q1qQ1GQ10f@Q1HQ1NQ1OQ3eO2Q1cf@Q1OO2S3fO2O3pB1000Q2uf@Q1OO2Q2<Q11Q12Q13Q1cfAQ1OO2S3gO2Q15Q3gQ1OO2O2pB1000Q2yfAQ1OO2Q2{Q11Q15Q1OQ1cfBQ1OO2S3hO2Q12Q3hQ13O2O2pB1000Q2~fBQ1OO2Q1pQ1GQ10Q1BfCQ1OO2S3iQ13O3pB1000Q33fCQ1OO2Q1pQ1GQ10Q1cfDQ1OO2S3jfDO3pB1000Q1BfDQ1OO2S3kQ10Q1cfEQ1OO2S3lQ10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q11Q12Q13fTO2Q15fTQ1?O2Q2<fSQ12Q13fVO2Q15fWQ1?O2fKf1O1Q3MfMf2O1Q3MQ2>i2P6__sat7pB212PpB212Oi2Q3H18pB012Qi2R3H17pB012Rf1f0O2n2011000000121000000pB212;pB212<i2S3H16pB212SpB2129pB212:pB212=pB212>pB212BpB212CpB212?pB212@pB212ApB212DpB212EpB212IpB212JpB212FpB212GpB212HpB212KpB212LpB212NpB2128pB212OpB212Pi2T6__sat8pB212Ti2U6__sat9pB212UO3Q11Q12Q13Q2sO2Q15Q2sQ1OO2O2Q2uQ3\Q1OQ3XQ3]Q1OO2Q3^Q2dQ12Q13Q1cQ3_Q1OO2S3mO2pB1000pB1000Q2bQ3YQ1OO2Q12Q13Q3YO2S3nQ2dQ12Q13Q1BQ1BQ37Q1OO2S3oQ1OO2S3pO2pB1000pB1000Q3Xf<Q1OO2Q3aQ2dQ12Q13Q38O2pB1000pB1000Q2bf=Q1OO2Q12Q13f=O2S3qQ2dQ12Q13Q3dO2S3rpB1000pB1000Q3XQ3bQ1OO2Q3cQ2dQ12Q13Q1cQ3eQ1OO2O2pB1000pB1000Q2bQ3dQ1OO2Q3rQ2dQ12Q13Q1BQ1BfAQ1OO2S3sQ1OO2S3tO2pB1000pB1000Q2qf@Q1OO2Q1qQ1GQ10fAQ1HQ1NQ1OQ3sO2Q3gO2O3pB1000Q2ufAQ1OO2Q2<Q11Q12Q13Q3hO2Q15Q3hQ1OO2O2pB1000Q2yfBQ1OO2Q2{Q11Q15Q1OQ1cfCQ1OO2S3uO2Q12Q3uQ13O2O2pB1000Q2~fCQ1OO2Q1pQ1GQ10Q3kQ13O3pB1000Q33fDQ1OO2Q1pQ1GQ10Q3lfEO3pB1000Q1BfEQ1OO2S3vQ10Q1cfFQ1OO2S3wQ10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q11Q12Q13f>O2S3xQ15f>Q1OO2S3yQ2<fKQ12Q13f@O2S3zQ15fAQ1OO2Q11Q12Q13fYO2Q15fYQ1?O2Q2<fXQ12Q13f[O2Q15f\Q1?O2fOf1O1Q2dQ12Q13fHO2S3{pB1000S3|fQf2O1Q3|Q2>pB212PpB212Oi2V3H20pB012Vi2W3H19pB012Wf1f0O2n2011000000121000000pB012QpB012Lf1f0O2n2001000000121000000pB212;pB212<pB212RpB212SpB2129pB212:pB212=pB212BpB212CpB212>pB212?pB212@pB212ApB212DpB212IpB212JpB212EpB212FpB212GpB212HpB212KpB212NpB2128pB212OpB212PpB212TpB212UO3Q11Q12Q13Q1cQ3\Q1OO2S3}O2Q15Q3}Q1OO2O2Q2uQ3YQ1OQ3XQ3YQ1OO2Q3nQ2dQ12Q13Q1cQ3oQ1OO2O2pB1000pB1000Q2bQ3_Q1OO2Q12Q13Q3_O2S3~Q2dQ12Q13Q1BQ1BQ3bQ1OO2S40Q1OO2S41O2pB1000pB1000Q3Xf=Q1OO2Q3qQ2dQ12Q13Q1cf?Q1OO2O2pB1000pB1000Q2bf>Q1OO2Q3xQ2dQ12Q13Q3eO2S42pB1000pB1000Q3XQ3dQ1OO2Q3rQ2dQ12Q13Q1cQ3sQ1OO2S43O2pB1000pB1000Q2bQ3eQ1OO2Q42Q2dQ12Q13Q1BQ1BfBQ1OO2S44Q1OO2O2pB1000pB1000Q2qfAQ1OO2Q1qQ1GQ10fBQ1HQ1NQ1OQ44O2Q3hO2O3pB1000Q2ufBQ1OO2Q2<Q11Q12Q13Q3uO2Q15Q3uQ1OO2O2pB1000Q2yfCQ1OO2Q2{Q11Q15Q1OQ3jO2Q12Q3jQ13O2O2pB1000Q2~fDQ1OO2Q1pQ1GQ10Q3vQ13O3pB1000Q33fEQ1OO2Q1pQ1GQ10Q3wfFO3pB1000Q1BfFQ1OO2S45Q10Q1cfGQ1OO2S46Q10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q11Q12Q13f7O2S47Q15f7Q1OO2Q2<fKQ12Q13f9O2Q15f:Q1OO2Q11Q12Q13fBO2Q15fBQ1OO2Q2<fPQ3LQ15fEQ1OO2Q11Q12Q13f^O2Q15f^Q1?O2Q2<f]Q12Q13f`O2Q15faQ1?O2fSf1O1Q2dQ12Q13fLO2pB1000S48fUf2O1Q48Q2>pB212PpB212Oi2X3H22pB012Xi2Y3H21pB012Yf1f0O2n2011000000121000000pB012VpB012Lf1f0O2n2001000000121000000pB012WpB012Kf1f0O2n2001000000121000000pB212;pB212<pB212QpB212RpB212SpB2129pB212:pB212BpB212CpB212=pB212>pB212?pB212@pB212ApB212IpB212JpB212DpB212EpB212FpB212GpB212HpB212NpB2128pB212OpB212PpB212TpB212UO3Q11Q3[Q15Q3ZQ1OO2O2S49Q3XQ3_Q1OO2Q3~Q2dQ12Q13Q1cQ40Q1OO2S4:O2pB1000pB1000Q2bQ3oQ1OO2Q12Q13Q3oO2Q2dQ12Q13Q1BQ1BQ3dQ1OO2S4;Q1OO2O2pB1000pB1000Q3Xf>Q1OO2Q3xQ2dQ12Q13Q3fO2pB1000pB1000Q2bf?Q1OO2Q12Q13f?O2Q2dQ12Q13Q3sO2S4<pB1000pB1000Q3XQ3eQ1OO2Q42Q2dQ12Q13Q1cQ44Q1OO2S4=O2S4>pB1000pB1000Q2bQ3sQ1OO2Q4<Q2dQ12Q13Q1BQ3iQ1OO2O2pB1000pB1000Q2qfBQ1OO2Q1qQ1GQ10fCQ1HQ1NQ1OQ3iO2Q3uO2O3pB1000Q2ufCQ1OO2Q2<Q11Q12Q13Q3jO2Q15Q3jQ1OO2O2pB1000Q2yfDQ1OO2Q2{Q11Q15Q1OQ3lO2Q12Q3lQ13O2O2pB1000Q2~fEQ1OO2Q1pQ1GQ10Q45Q13O3pB1000Q33fFQ1OO2Q1pQ1GQ10Q46fGO3pB1000Q1BfGQ1OO2Q10Q1cfHQ1OO2S4?Q10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q39Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3EQ10Q3FQ10Q11Q14Q15f0Q1OO2Q1GQ10Q1HQ1HQ1Hf?Q1NQ1Of8O2S4@O2Q1NQ1Qf1O2O2Q1NQ1Tf2O2O2fXO3fKQ1nQ15f3Q1OO2Q11Q3`Q15f;Q1OO2Q1GQ10Q1HQ1HQ1HfCQ1NQ1Of<O2O2Q1NQ1Qf5O2O2Q1NQ1Tf6O2O2f\O3fPQ3qQ3yQ11Q12Q13fFO2Q15fFQ1OO2Q1GQ10Q1HQ1HQ1HfGQ1NQ1Of@O2O2Q1NQ1Qf9O2O2Q1NQ1Tf:O2O2f`O3fUQ3{Q15fIQ1OO2Q11Q12Q13fcO2Q15fcQ1?O2Q1GQ10Q1HQ1HQ1HfKQ1NQ1OfDO2O2Q1NQ1Qf=O2O2Q1NQ1Tf>O2O2fdO3fbQ12Q13feO2Q15ffQ1?O2fWf1O1Q2dQ12Q13fPO2S4ApB1000S4BfYf2O1Q4BQ10Q10Q10Q10Q10Q10Q10g00Q[S4CQ1ug00R;S4Dg00RgS4EQ10g00SPS4FQ10g00T9S4GQ10Q1QO2g00TbS4HQ10g00UKS4IQ4IQ4IQ4IQ4Ig00UjS4JO1O1O1S4KO1S4LO1O2S4MO3Q4EQ10Q4FQ10Q4GQ10Q1OO2Q4HQ10Q4LO2S4NO3Q4EQ10Q4HQ10Q4KO2S4OQ4HQ10Q4JO2S4PO3O3O3g00VIS4QO2Q4CQ1uQ4DQ4EQ10g00W5S4RQ10g00W^S4SQ10g00X?S4TQ1=O1O2Q4MO3Q4EQ10Q4RQ10Q4SQ10Q4TQ1<O1O2Q4NO3Q4EQ10Q4RQ10Q4SQ10Q4TQ18O1O2Q4OO3Q4PO3O3O3Q4QO2Q1tQ1uO1O3O3Q1vQ1uO1g00X]S4UQ10Q4UQ10Q2[Q10f4O2f2Q2[Q10f6O2O4f1Q4UQ10Q2[Q10f5O2f3Q2[Q10f7O2O4O4Q1xQ10O1Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q25Q2`Q1{O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q2^Q10Q1KO2S4VQ22g00Y;S4WQ10Q2NQ10Q21Q2^Q10Q19O2S4XO3Q2^Q10Q1JQ18O1O2S4YO3O4Q24O7O8Q2`Q1{O1Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q25Q2`Q1{O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q2^Q10Q1UO2S4ZQ22Q4WQ10Q2NQ10Q21Q4VO3Q2^Q10Q17Q18O1O2S4[O3O4Q24O7O8Q2`Q1{O1Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q25Q2`Q1{O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q2^Q10Q1JQ17Q18O1O1O2S4\Q22Q4WQ10Q2NQ10Q21Q4ZO3Q2_O3O4Q24O7O8Q2`Q1{O1Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23Q3NQ4ZO4Q24O7S4]Q2`Q1{O1Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23Q3NQ21O4Q24O7S4^Q2`Q1{O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23Q3NQ4VO4Q24O7O8O8Q2`Q1{O1Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q4^Q2`Q1{O1Q4]O8Q2`Q1{O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q4WQ10Q4WQ10Q4WQ10Q2_Q2NQ10Q21Q4[O3O3Q2NQ10Q20Q10Q1QO2Q4YO3O3Q2NQ10Q20Q10Q1TO2Q4XO3O3Q22Q4\O4Q24O7O8O8O8O8O8Q26Q29pB2121pB2122pB2123pB0127i2Z4__x2pB012Zi2[4__x3pB012[i2\4__x4pB012\i2]4__x5pB012]i2^4__x6pB012^i2_4__x7pB012_Q10Q10Q10Q10Q10Q10Q10Q2:Q1GQ10f7Q1HQ1NQ1Of4O2f3O2O3pB1000Q2:Q1GQ10f7Q1HQ4@f3O2O3pB1000S4_Q4_Q12Q13f8O2Q2dQ3`pB1000pB1000Q2dQ12Q13f:O2pB1000Q1GQ10Q1HQ1HQ1Hf5Q1NQ1Of6O2O2Q1NQ1Qf7O2O2Q1NQ1Tf8O2O2f9O3pB1000pB1000pB1000pB1000pB1000pB1127pB112ZpB112[pB112\pB112]pB112^pB112_f0fKfRfjfDfCfJfQfIfPfWfXf2O<pB2124pB212TpB212Pi2`3H24pB012`i2a3H23pB012af1f0O2n2011000010121000000pB012XpB012Lf1f0O2n2001000010121000000pB012YpB012Kf1f0O2n2001000010121000000pB012VpB012Hf1f0O2n2001000010121000000pB212;pB212<pB212WpB212QpB212RpB212SpB2129pB212BpB212CpB212:pB212=pB212>pB212?pB212@pB212IpB212JpB212ApB212DpB212EpB212FpB212GpB2128pB212OpB212PpB212TpB212Ui2b7__sat10pB212bpB212HpB212KpB212LpB212MpB2125pB2126Q1cQ3SQ1OO2g00Y^Q3SQ1OQ2bQ3RQ1OO2Q12Q13Q3RO2Q2dQ12Q13Q3WO2pB1000pB1000Q2bf7Q1OO2Q47Q2dQ12Q13Q2mO2pB1000pB1000Q2bQ2iQ1OO2Q2jQ2dQ3^pB1000pB1000Q2qQ2nQ1OO2Q1qQ1GQ10Q3]Q1HQ1NQ1OQ1BQ3]Q1OO2O2Q1cQ3]Q1OO2O2O3pB1000Q2uQ3]Q1OO2Q2<Q49pB1000Q2yQ3YQ1OO2Q2{Q11Q15Q1OQ3mO2Q12Q3mQ13O2O2pB1000Q2~Q3_Q1OO2Q1pQ1GQ10Q3pQ13O3pB1000Q33Q3oQ1OO2Q1pQ1GQ10Q4:Q40O3pB1000Q41Q10Q1cQ4;Q1OO2Q10Q2qQ3eQ1OO2Q1qQ1GQ10Q3sQ1HQ1NQ1OQ3tO2Q43O2O3pB1000Q2uQ3sQ1OO2Q2<Q11Q4>Q15Q4=Q1OO2O2pB1000Q2yQ44Q1OO2Q2{Q11Q15Q1OQ1cQ3iQ1OO2S4`O2Q12Q4`Q13O2O2pB1000Q2~Q3iQ1OO2Q1pQ1GQ10Q1BQ3kQ1OO2Q13O3pB1000Q33Q3kQ1OO2Q1pQ1GQ10Q1cQ3vQ1OO2Q3vO3pB1000Q1BQ3vQ1OO2Q10Q1cQ45Q1OO2Q10Q2qfGQ1OO2Q1qQ1GQ10fHQ1HQ1NQ1OQ1BfHQ1OO2O2Q4?O2O3pB1000Q2ufHQ1OO2Q2<Q11Q12Q13Q1cfIQ1OO2S4aO2Q15Q4aQ1OO2O2pB1000Q2yfIQ1OO2Q2{Q11Q15Q1OQ1cfJQ1OO2S4bO2Q12Q4bQ13O2O2pB1000Q2~fJQ1OO2Q1pQ1GQ10Q1BfKQ1OO2Q13O3pB1000Q33fKQ1OO2Q1pQ1GQ10Q1cfLQ1OO2fLO3pB1000Q1BfLQ1OO2Q10Q1cfMQ1OO2Q10Q11Q3IQ15fNQ1?O2Q11Q3zQ15f@Q1OO2O2fMQ4AQ15fQQ1?O2fJf1O1Q2dQ2WpB1000Q10Q1tQ1uO1Q1vQ1uO1Q2\Q1xQ10O1Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q3OQ2`Q1{O1Q2]Q1yQ10O1Q1zQ1{Q1{Q1|Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q2_Q2=Q21O4Q24O7S4cQ2`Q1{O1g00ZAQ1yQ10O1Q1zQ1{Q1{Q1|Q3OQ4cO7O8O8Q26Q29pB2121pB2122pB2123pB0127Q10Q14Q15f1Q1OO2Q11Q1nQ15f2Q1OO2O2pB1000pB1000pB1127f0fEfNfOO3pB2124pB2128pB0129pB012:f1f0O2n2011000000121000000pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB2125pB2126pB212NpB2128pB212OO3O6i2c4Hd3npB212ci2d3Hd3pB212dQ2Df0O6pB2126Q1af0O6pB2126Q1IQ1hQ1^O2g00CdS4dQ1hQ1EQ11Q1nQ1oQ12Q13Q1EO2S4ef1Q1rQ1sQ1tQ1uO1Q1vQ1uO1Q1wQ10O1Q1xQ10O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23Q3NQ20Q10Q1EO2O4Q24O7Q26Q29pB2121pB2122pB2123Q4ef0pB2124S4fpB0125pB0126f1f0O2n2011000000121000000S4gO3O6Q1IQ1\Q1^O2Q4dQ1\Q1EQ4gO3O6Q1IQ1YQ1^O2Q4dQ1YQ1EQ4gO3O6Q1If2Q1^O2Q4df2Q1EQ4gO3O6Q1Lf0O6pB2126Q1Rf1Q1VO2g00ZeS4hf1Q1VQ11Q3PQ15f1Q1?O2S4iQ12Q13Q1VO2S4jf0Q2HQ2VQ1tQ1uO1Q1vQ1uO1Q1wQ10O1Q1xQ10O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23Q3NQ20Q10Q1VO2O4Q24O7Q26Q29pB2121pB2122pB2123Q4jf0pB2124pB0125pB0126f1f0O2n2011000000121000000O3O6Q1Rf1Q1SO2Q4hf1Q1SQ11Q3PQ4iQ12Q13Q1SO2S4kf0Q2HQ2VQ1tQ1uO1Q1vQ1uO1Q1wQ10O1Q1xQ10O1Q1}Q1yQ10O1Q1zQ1{Q1{Q1|Q1~Q10Q23Q3NQ20Q10Q1SO2O4Q24O7Q26Q29pB2121pB2122pB2123Q4kf0pB2124pB0125pB0126f1f0O2n2011000000121000000O3O6Q1Rf1Q1EO2Q4hf1Q1EQ11Q3PQ4iQ4ef0Q2HQ2VQ4fpB0125pB0126f1f0O2n2011000000121000000O3O6i2e2HvpB012ei2f1vpB012fo").
Qed.

(* ==========================================================================
   3.  The nil-fixed-point discharge lemmas (the added fixed-point premises).
   ========================================================================== *)

(** A canonical adler value is a fixed point of the empty update. *)
Lemma adler32_z_nil_fix : forall a,
  AdVal a -> adler32_z a false [] = a.
Proof.
  intros a [[Hlo Hhi] Hw].
  unfold adler32_z. cbv zeta.
  cbn [length].
  change (Z.of_nat 0) with 0.
  change (0 =? 1) with false. cbv beta iota.
  change (0 <? 16) with true. cbv beta iota.
  cbn [ad_run fold_left a_adler a_sum2].
  rewrite (proj2 (Z.leb_gt ADLER_BASE (Z.land a 65535)) (proj2 Hlo)).
  cbv iota.
  rewrite (Z.mod_small _ ADLER_BASE Hhi).
  assert (Ha16 : 0 <= Z.land a 65535 < 65536)
    by (rewrite land16_mod; apply Z.mod_pos_bound; lia).
  assert (Hs16 : 0 <= Z.land (Z.shiftr a 16) 65535) by lia.
  rewrite (lor_is_add16 _ _ Ha16 Hs16).
  rewrite !land16_mod.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 16) with 65536.
  rewrite (Z.mod_small (a / 65536) 65536)
    by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (Z_div_mod_eq_full a 65536). lia.
Qed.

(** A word-ranged crc value is a fixed point of the empty update. *)
Lemma crc32_z_nil_fix : forall c,
  0 <= c < 4294967296 -> crc32_z c false 0 [] = c.
Proof.
  intros c Hc.
  unfold crc32_z, crc32_z_at. cbv beta iota zeta.
  cbn [length].
  change (Z.of_nat 0) with 0.
  change (NBRAID * WBYTES + WBYTES - 1 <=? 0) with false. cbv beta iota.
  cbn [crc_tail crc_bytes fold_left].
  rewrite u32_lnot_lxor.
  unfold u32. rewrite (Z.mod_small c 4294967296 Hc).
  rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
  reflexivity.
Qed.

(* ==========================================================================
   4.  initbits: wf and stream shape.
   ========================================================================== *)

Lemma br_wf_initbits : forall b, br_wf b -> br_wf (br_initbits b).
Proof.
  intros b (Hb & Hh & Hv & Hr).
  unfold br_initbits, br_wf; cbn [br_bits br_hold br_have br_in].
  change (Z.shiftl 1 0) with 1.
  repeat split; try lia; apply Hr.
Qed.

Lemma br_stream_initbits : forall b,
  br_stream (br_initbits b) = bytes_bits (br_bytes b).
Proof. reflexivity. Qed.

(* ==========================================================================
   5.  The positive zlib CHECK arm.
   ========================================================================== *)

Lemma zr_zl_check_pos : forall q AD,
  h_wrap (s_hdr (q_st q)) = 5 ->
  h_flags (s_hdr (q_st q)) = 0 ->
  br_wf (q_br q) ->
  br_bits (q_br q) + 8 * br_have (q_br q) = 32 ->
  br_stream (q_br q) = bytes_bits (be32 AD) ->
  0 <= AD < 4294967296 ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  upd_check (h_flags (s_hdr (q_st q))) (h_check (s_hdr (q_st q)))
            (ob_slice (q_ob q) 0 (o_put (q_ob q))) = AD ->
  upd_check (h_flags (s_hdr (q_st q))) (h_check (s_hdr (q_st q))) []
    = h_check (s_hdr (q_st q)) ->
  exists q'', inf_CHECK q = InfLeave q''
    /\ q_ret q'' = Z_STREAM_END
    /\ h_mode (s_hdr (q_st q'')) = M_DONE
    /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q)).
Proof.
  intros q AD Hw Hf Hwf Hav Hpin HAD Htie Hval Hfix.
  rewrite Hf in Hval, Hfix.
  unfold inf_CHECK. cbv zeta.
  rewrite Hw.
  change (5 =? 0) with false. cbv beta iota.
  assert (Hmod : br_bits (q_br q) mod 8 = 0).
  { replace (br_bits (q_br q)) with (0 + (4 - br_have (q_br q)) * 8)
      by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  assert (Hble : br_bits (q_br q) <= 32)
    by (destruct Hwf as (_ & _ & Hhv & _); lia).
  destruct (inf_nb_align32 (q_br q) Hwf Hmod Hble ltac:(lia))
    as (b & EN & Hb32 & Hh0 & Hst & Hwfb).
  rewrite EN.
  (* the hold is exactly the LE assembly of the four trailer bytes *)
  assert (Hhold : br_hold b
    = u8 (AD / 16777216) + 256 * u8 (AD / 65536)
      + 65536 * u8 (AD / 256) + 16777216 * u8 AD).
  { apply (hold32_of_stream b _ []); auto.
    - rewrite app_nil_r, Hst, Hpin. unfold be32.
      apply bytes4_write32; apply u8_range.
    - pose proof (u8_range (AD / 16777216)).
      pose proof (u8_range (AD / 65536)).
      pose proof (u8_range (AD / 256)).
      pose proof (u8_range AD). lia. }
  assert (Hswap : zswap32 (br_hold b) = AD).
  { rewrite Hhold, <- zr_hold4. apply zr_zswap32_be. exact HAD. }
  cbv zeta.
  set (wrote := q_out q - o_left (q_ob q)) in *.
  assert (Hwrote : wrote = o_put (q_ob q)) by (unfold wrote; lia).
  rewrite Hf.
  change (Z.land 5 4) with 4.
  change (negb (4 =? 0)) with true.
  cbn [andb].
  change (0 =? 0) with true. cbv beta iota.
  rewrite Hswap.
  destruct (Z.eqb_spec wrote 0) as [W0|WN].
  - (* no output: the update is skipped; the fixed-point premise makes
       the raw h_check equal AD *)
    cbn [negb]. cbv beta iota.
    assert (Hck : h_check (s_hdr (q_st q)) = AD).
    { rewrite <- Hval.
      replace (o_put (q_ob q)) with 0 by lia.
      unfold ob_slice. change (Z.to_nat 0) with O. cbn [seq map].
      exact (eq_sym Hfix). }
    match goal with |- context [AD =? ?ck] =>
      replace ck with AD by (rewrite <- Hck; reflexivity) end.
    rewrite Z.eqb_refl.
    cbn [negb andb]. cbv beta iota.
    unfold inf_LENGTH. cbv zeta.
    match goal with |- context [if negb (?w =? 0) && negb (?f' =? 0)
                                then _ else _] =>
      replace w with (h_wrap (s_hdr (q_st q))) by reflexivity;
      replace f' with (h_flags (s_hdr (q_st q))) by reflexivity end.
    rewrite Hw, Hf.
    change (negb (5 =? 0) && negb (0 =? 0)) with false.
    cbv beta iota.
    unfold inf_DONE.
    eexists. split; [reflexivity|].
    split; [reflexivity|].
    split; [reflexivity|].
    reflexivity.
  - (* output present: the update fires over the WHOLE slice (the tie) *)
    cbn [negb]. cbv beta iota.
    replace (o_put (q_ob q) - wrote) with 0 by lia.
    rewrite Hwrote.
    match goal with |- context [AD =? ?ck] =>
      replace ck with AD by (rewrite <- Hval; reflexivity) end.
    rewrite Z.eqb_refl.
    cbn [negb andb]. cbv beta iota.
    unfold inf_LENGTH. cbv zeta.
    match goal with |- context [if negb (?w =? 0) && negb (?f' =? 0)
                                then _ else _] =>
      replace w with (h_wrap (s_hdr (q_st q))) by reflexivity;
      replace f' with (h_flags (s_hdr (q_st q))) by reflexivity end.
    rewrite Hw, Hf.
    change (negb (5 =? 0) && negb (0 =? 0)) with false.
    cbv beta iota.
    unfold inf_DONE.
    eexists. split; [reflexivity|].
    split; [reflexivity|].
    split; [reflexivity|].
    reflexivity.
Qed.

(* ==========================================================================
   6.  The composed zlib positive tail — Hzltail's spelling
       with one added fixed-point premise, last.
   ========================================================================== *)

Lemma zr_zl_tail_pos : forall q remb AD,
  h_wrap (s_hdr (q_st q)) = 5 ->
  h_flags (s_hdr (q_st q)) = 0 ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) <> 0 ->
  br_wf (q_br q) ->
  W2Stream.br_haligned (q_br q) ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  br_stream (q_br q) = remb ++ bytes_bits (be32 AD) ->
  (length remb < 8)%nat ->
  0 <= AD < 4294967296 ->
  upd_check (h_flags (s_hdr (q_st q))) (h_check (s_hdr (q_st q)))
            (ob_slice (q_ob q) 0 (o_put (q_ob q))) = AD ->
  upd_check (h_flags (s_hdr (q_st q))) (h_check (s_hdr (q_st q))) []
    = h_check (s_hdr (q_st q)) ->
  exists n q'',
    inf_loop n zr_ic q = Some (InfLeave q'')
    /\ q_ret q'' = Z_STREAM_END
    /\ h_mode (s_hdr (q_st q'')) = M_DONE
    /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q)).
Proof.
  intros q remb AD Hw Hf Hmode Hlast Hwf Hal Htie Hpin Hremb HAD Hval Hfix.
  assert (Hfl : zr_cflush_ok zr_ic).
  { unfold zr_cflush_ok, zr_ic. cbn [n_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  set (q1 := qmode (qset_br q (br_bytebits (q_br q))) M_CHECK).
  assert (S1 : inf_step zr_ic q = InfCont q1).
  { unfold inf_step, q_mode. rewrite Hmode.
    unfold inf_TYPE.
    rewrite (zr_eqb_nB zr_ic Hfl), (zr_eqb_nT zr_ic Hfl). cbn [orb].
    unfold inf_TYPEDO. cbv zeta.
    rewrite (proj2 (Z.eqb_neq _ _) Hlast). reflexivity. }
  assert (Hm1 : h_mode (s_hdr (q_st q1)) = M_CHECK) by reflexivity.
  assert (Hk : 0 <= Z.land (br_bits (q_br q)) 7 <= br_bits (q_br q)).
  { destruct Hwf as (Hb & _).
    replace 7 with (Z.ones 3) by reflexivity.
    rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    pose proof (Z.mod_le (br_bits (q_br q)) 8 ltac:(lia) ltac:(lia)).
    lia. }
  assert (Hwf1 : br_wf (q_br q1)).
  { change (q_br q1) with (br_bytebits (q_br q)).
    unfold br_bytebits.
    apply br_wf_dropbits; [exact Hwf | exact Hk]. }
  (* transport: the drop is exactly the padding *)
  pose proof (br_stream_length (q_br q) Hwf) as HL0.
  assert (HLtr : length (bytes_bits (be32 AD)) = 32%nat).
  { unfold be32. rewrite bytes4_write32 by apply u8_range.
    apply write_bits_length. }
  assert (HLr : Z.of_nat (length remb) = Z.land (br_bits (q_br q)) 7).
  { rewrite Hpin, length_app, HLtr, Nat2Z.inj_add in HL0.
    change (Z.of_nat 32%nat) with 32 in HL0.
    replace (Z.land (br_bits (q_br q)) 7) with (br_bits (q_br q) mod 8)
      by (replace 7 with (Z.ones 3) by reflexivity;
          rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z_div_mod_eq_full (br_bits (q_br q)) 8).
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    lia. }
  assert (Hpin1 : br_stream (q_br q1) = bytes_bits (be32 AD)).
  { change (q_br q1) with (br_bytebits (q_br q)).
    rewrite br_stream_agree, (br_stream_bytebits _ Hwf),
            <- br_stream_agree, Hpin.
    replace (Z.to_nat (Z.land (br_bits (q_br q)) 7)) with (length remb)
      by (rewrite <- HLr, Nat2Z.id; reflexivity).
    rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  assert (Hav1 : br_bits (q_br q1) + 8 * br_have (q_br q1) = 32).
  { pose proof (br_stream_length (q_br q1) Hwf1) as HL1.
    rewrite Hpin1, HLtr in HL1.
    change (Z.of_nat 32%nat) with 32 in HL1. lia. }
  destruct (zr_zl_check_pos q1 AD Hw Hf Hwf1 Hav1 Hpin1 HAD Htie Hval Hfix)
    as (q2 & E2 & R2 & M2 & W2).
  exists 2%nat, q2. split.
  - cbn [inf_loop]. rewrite S1. cbv iota.
    unfold inf_step, q_mode. rewrite Hm1.
    rewrite E2. reflexivity.
  - split; [exact R2|].
    split; [exact M2|].
    rewrite W2. reflexivity.
Qed.

(* ==========================================================================
   7.  The positive gzip CHECK arm (flags = 8: raw-hold crc compare,
       then the ACTIVE LENGTH arm reads ISIZE from the drained bytes).
   ========================================================================== *)

Lemma zr_gz_check_pos : forall q CRC ISIZE,
  h_wrap (s_hdr (q_st q)) = 6 ->
  h_flags (s_hdr (q_st q)) = 8 ->
  br_wf (q_br q) ->
  br_bits (q_br q) + 8 * br_have (q_br q) = 64 ->
  br_stream (q_br q) = bytes_bits (zr_le32 CRC ++ zr_le32 ISIZE) ->
  0 <= CRC < 4294967296 ->
  0 <= ISIZE < 4294967296 ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  crc32_z (h_check (s_hdr (q_st q))) false 0
          (ob_slice (q_ob q) 0 (o_put (q_ob q))) = CRC ->
  crc32_z (h_check (s_hdr (q_st q))) false 0 [] = h_check (s_hdr (q_st q)) ->
  Z.land (h_total (s_hdr (q_st q)) + o_put (q_ob q)) 4294967295 = ISIZE ->
  exists q'', inf_CHECK q = InfLeave q''
    /\ q_ret q'' = Z_STREAM_END
    /\ h_mode (s_hdr (q_st q'')) = M_DONE
    /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q)).
Proof.
  intros q CRC ISIZE Hw Hf Hwf Hav Hpin HCRC HIS Htie Hval Hfix Htot.
  unfold inf_CHECK. cbv zeta.
  rewrite Hw.
  change (6 =? 0) with false. cbv beta iota.
  assert (Hmod : br_bits (q_br q) mod 8 = 0).
  { replace (br_bits (q_br q)) with (0 + (8 - br_have (q_br q)) * 8)
      by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  assert (Hble : br_bits (q_br q) <= 32)
    by (destruct Hwf as (Hb & _); lia).
  destruct (inf_nb_align32 (q_br q) Hwf Hmod Hble ltac:(lia))
    as (b & EN & Hb32 & Hh4 & Hst & Hwfb).
  rewrite EN.
  (* stream lengths for the split *)
  assert (HLc : length (bytes_bits (zr_le32 CRC)) = 32%nat).
  { unfold zr_le32. rewrite bytes4_write32 by apply land255_range.
    apply write_bits_length. }
  assert (Hstb : br_stream b
    = bytes_bits (zr_le32 CRC) ++ bytes_bits (zr_le32 ISIZE))
    by (rewrite Hst, Hpin; apply bytes_bits_app).
  (* the CRC hold *)
  assert (Hhold : br_hold b = CRC).
  { assert (H4 : br_hold b
      = Z.land CRC 255 + 256 * Z.land (Z.shiftr CRC 8) 255
        + 65536 * Z.land (Z.shiftr CRC 16) 255
        + 16777216 * Z.land (Z.shiftr CRC 24) 255).
    { apply (hold32_of_stream b _ (bytes_bits (zr_le32 ISIZE))); auto.
      - rewrite Hstb. unfold zr_le32 at 1.
        rewrite bytes4_write32 by apply land255_range. reflexivity.
      - pose proof (land255_range CRC).
        pose proof (land255_range (Z.shiftr CRC 8)).
        pose proof (land255_range (Z.shiftr CRC 16)).
        pose proof (land255_range (Z.shiftr CRC 24)). lia. }
    rewrite H4. apply le32_assemble. exact HCRC. }
  (* the drained bytes carry ISIZE *)
  assert (HB : bytes_bits (br_bytes b) = bytes_bits (zr_le32 ISIZE)).
  { pose proof Hstb as HS.
    unfold br_stream, zwrite in HS. rewrite Hb32 in HS.
    change (Z.to_nat 32) with 32%nat in HS.
    pose proof (f_equal (skipn 32%nat) HS) as HSK.
    rewrite (app_skipn32 _ _ (write_bits_length _ _)) in HSK.
    rewrite (app_skipn32 _ _ HLc) in HSK.
    exact HSK. }
  cbv zeta.
  set (wrote := q_out q - o_left (q_ob q)) in *.
  assert (Hwrote : wrote = o_put (q_ob q)) by (unfold wrote; lia).
  rewrite Hf.
  change (Z.land 6 4) with 4.
  change (negb (4 =? 0)) with true.
  cbn [andb].
  change (8 =? 0) with false. cbv beta iota.
  rewrite Hhold.
  (* the LENGTH continuation, shared by both wrote-branches *)
  assert (HLEN : forall q5 : InfSt,
      h_wrap (s_hdr (q_st q5)) = 6 ->
      h_flags (s_hdr (q_st q5)) = 8 ->
      h_total (s_hdr (q_st q5)) = h_total (s_hdr (q_st q)) + wrote ->
      w_wsize (s_win (q_st q5)) = w_wsize (s_win (q_st q)) ->
      exists q'',
        inf_LENGTH (qmode (qset_br q5 (br_initbits b)) M_LENGTH)
          = InfLeave q''
        /\ q_ret q'' = Z_STREAM_END
        /\ h_mode (s_hdr (q_st q'')) = M_DONE
        /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q))).
  { intros q5 Hw5 Hf5 Ht5 Hws5.
    unfold inf_LENGTH. cbv zeta.
    match goal with |- context [if negb (?w =? 0) && negb (?f' =? 0)
                                then _ else _] =>
      replace w with (h_wrap (s_hdr (q_st q5))) by reflexivity;
      replace f' with (h_flags (s_hdr (q_st q5))) by reflexivity end.
    rewrite Hw5, Hf5.
    change (negb (6 =? 0) && negb (8 =? 0)) with true.
    cbv beta iota.
    (* the second read: 32 bits over the 4 drained bytes *)
    assert (Hwfi : br_wf (br_initbits b)) by (apply br_wf_initbits; auto).
    assert (Havi : br_bits (br_initbits b) + 8 * br_have (br_initbits b)
                   = 32)
      by (unfold br_initbits; cbn [br_bits br_have]; lia).
    destruct (inf_nb_align32 (br_initbits b) Hwfi
                ltac:(reflexivity)
                ltac:(unfold br_initbits; cbn [br_bits]; lia)
                ltac:(lia))
      as (b2 & EN2 & Hb232 & Hh20 & Hst2 & Hwfb2).
    match goal with |- context [inf_nb 32 ?r] =>
      replace r with (br_initbits b) by reflexivity end.
    rewrite EN2.
    assert (Hhold2 : br_hold b2 = ISIZE).
    { assert (H4 : br_hold b2
        = Z.land ISIZE 255 + 256 * Z.land (Z.shiftr ISIZE 8) 255
          + 65536 * Z.land (Z.shiftr ISIZE 16) 255
          + 16777216 * Z.land (Z.shiftr ISIZE 24) 255).
      { apply (hold32_of_stream b2 _ []); auto.
        - rewrite app_nil_r, Hst2, br_stream_initbits, HB.
          unfold zr_le32.
          rewrite bytes4_write32 by apply land255_range. reflexivity.
        - pose proof (land255_range ISIZE).
          pose proof (land255_range (Z.shiftr ISIZE 8)).
          pose proof (land255_range (Z.shiftr ISIZE 16)).
          pose proof (land255_range (Z.shiftr ISIZE 24)). lia. }
      rewrite H4. apply le32_assemble. exact HIS. }
    change (Z.land 6 4) with 4.
    change (negb (4 =? 0)) with true.
    cbn [andb].
    rewrite Hhold2.
    match goal with |- context [ISIZE =? Z.land ?t 4294967295] =>
      replace t with (h_total (s_hdr (q_st q5))) by reflexivity end.
    rewrite Ht5, Hwrote, Htot.
    rewrite Z.eqb_refl.
    cbn [negb]. cbv beta iota.
    unfold inf_DONE.
    eexists. split; [reflexivity|].
    split; [reflexivity|].
    split; [reflexivity|].
    exact Hws5. }
  destruct (Z.eqb_spec wrote 0) as [W0|WN].
  - (* no output: the update is skipped; fixed point closes the gate *)
    cbn [negb]. cbv beta iota.
    assert (Hck : h_check (s_hdr (q_st q)) = CRC).
    { rewrite <- Hval.
      replace (o_put (q_ob q)) with 0 by lia.
      unfold ob_slice. change (Z.to_nat 0) with O. cbn [seq map].
      exact (eq_sym Hfix). }
    match goal with |- context [CRC =? ?ck] =>
      replace ck with CRC by (rewrite <- Hck; reflexivity) end.
    rewrite Z.eqb_refl.
    cbn [negb andb]. cbv beta iota.
    match goal with |- context [qset_br ?X (br_initbits b)] =>
      destruct (HLEN X ltac:(exact Hw) ltac:(exact Hf)
                  ltac:(reflexivity) ltac:(reflexivity))
        as (q'' & EL & RL & ML & WL)
    end.
    exists q''. rewrite EL.
    split; [reflexivity|]. split; [exact RL|]. split; [exact ML|].
    exact WL.
  - (* output present: the tie makes the update span the whole slice *)
    cbn [negb]. cbv beta iota.
    replace (o_put (q_ob q) - wrote) with 0 by lia.
    rewrite Hwrote.
    match goal with |- context [CRC =? ?ck] =>
      replace ck with CRC by
        (rewrite <- Hval; unfold upd_check;
         change (8 =? 0) with false; cbv beta iota; reflexivity) end.
    rewrite Z.eqb_refl.
    cbn [negb andb]. cbv beta iota.
    match goal with |- context [qset_br ?X (br_initbits b)] =>
      destruct (HLEN X ltac:(exact Hw) ltac:(exact Hf)
                  ltac:(rewrite Hwrote; reflexivity) ltac:(reflexivity))
        as (q'' & EL & RL & ML & WL)
    end.
    exists q''. rewrite EL.
    split; [reflexivity|]. split; [exact RL|]. split; [exact ML|].
    exact WL.
Qed.

(* ==========================================================================
   8.  The composed gzip positive tail — Hgztail's spelling
       with one added fixed-point premise, after the crc one.
   ========================================================================== *)

Lemma zr_gz_tail_pos : forall q remb CRC ISIZE,
  h_wrap (s_hdr (q_st q)) = 6 ->
  h_flags (s_hdr (q_st q)) = 8 ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) <> 0 ->
  br_wf (q_br q) ->
  W2Stream.br_haligned (q_br q) ->
  q_out q = o_put (q_ob q) + o_left (q_ob q) ->
  br_stream (q_br q) = remb ++ bytes_bits (zr_le32 CRC ++ zr_le32 ISIZE) ->
  (length remb < 8)%nat ->
  0 <= CRC < 4294967296 ->
  0 <= ISIZE < 4294967296 ->
  crc32_z (h_check (s_hdr (q_st q))) false 0
          (ob_slice (q_ob q) 0 (o_put (q_ob q))) = CRC ->
  crc32_z (h_check (s_hdr (q_st q))) false 0 [] = h_check (s_hdr (q_st q)) ->
  Z.land (h_total (s_hdr (q_st q)) + o_put (q_ob q)) 4294967295 = ISIZE ->
  exists n q'',
    inf_loop n zr_ic q = Some (InfLeave q'')
    /\ q_ret q'' = Z_STREAM_END
    /\ h_mode (s_hdr (q_st q'')) = M_DONE
    /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q)).
Proof.
  intros q remb CRC ISIZE Hw Hf Hmode Hlast Hwf Hal Htie Hpin Hremb
         HCRC HIS Hval Hfix Htot.
  assert (Hfl : zr_cflush_ok zr_ic).
  { unfold zr_cflush_ok, zr_ic. cbn [n_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  set (q1 := qmode (qset_br q (br_bytebits (q_br q))) M_CHECK).
  assert (S1 : inf_step zr_ic q = InfCont q1).
  { unfold inf_step, q_mode. rewrite Hmode.
    unfold inf_TYPE.
    rewrite (zr_eqb_nB zr_ic Hfl), (zr_eqb_nT zr_ic Hfl). cbn [orb].
    unfold inf_TYPEDO. cbv zeta.
    rewrite (proj2 (Z.eqb_neq _ _) Hlast). reflexivity. }
  assert (Hm1 : h_mode (s_hdr (q_st q1)) = M_CHECK) by reflexivity.
  assert (Hk : 0 <= Z.land (br_bits (q_br q)) 7 <= br_bits (q_br q)).
  { destruct Hwf as (Hb & _).
    replace 7 with (Z.ones 3) by reflexivity.
    rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8.
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    pose proof (Z.mod_le (br_bits (q_br q)) 8 ltac:(lia) ltac:(lia)).
    lia. }
  assert (Hwf1 : br_wf (q_br q1)).
  { change (q_br q1) with (br_bytebits (q_br q)).
    unfold br_bytebits.
    apply br_wf_dropbits; [exact Hwf | exact Hk]. }
  pose proof (br_stream_length (q_br q) Hwf) as HL0.
  assert (HLtr : length (bytes_bits (zr_le32 CRC ++ zr_le32 ISIZE))
                 = 64%nat).
  { rewrite bytes_bits_app, length_app.
    unfold zr_le32.
    rewrite !bytes4_write32 by apply land255_range.
    rewrite !write_bits_length. reflexivity. }
  assert (HLr : Z.of_nat (length remb) = Z.land (br_bits (q_br q)) 7).
  { rewrite Hpin, length_app, HLtr, Nat2Z.inj_add in HL0.
    change (Z.of_nat 64%nat) with 64 in HL0.
    replace (Z.land (br_bits (q_br q)) 7) with (br_bits (q_br q) mod 8)
      by (replace 7 with (Z.ones 3) by reflexivity;
          rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z_div_mod_eq_full (br_bits (q_br q)) 8).
    pose proof (Z.mod_pos_bound (br_bits (q_br q)) 8 ltac:(lia)).
    lia. }
  assert (Hpin1 : br_stream (q_br q1)
                  = bytes_bits (zr_le32 CRC ++ zr_le32 ISIZE)).
  { change (q_br q1) with (br_bytebits (q_br q)).
    rewrite br_stream_agree, (br_stream_bytebits _ Hwf),
            <- br_stream_agree, Hpin.
    replace (Z.to_nat (Z.land (br_bits (q_br q)) 7)) with (length remb)
      by (rewrite <- HLr, Nat2Z.id; reflexivity).
    rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  assert (Hav1 : br_bits (q_br q1) + 8 * br_have (q_br q1) = 64).
  { pose proof (br_stream_length (q_br q1) Hwf1) as HL1.
    rewrite Hpin1, HLtr in HL1.
    change (Z.of_nat 64%nat) with 64 in HL1. lia. }
  destruct (zr_gz_check_pos q1 CRC ISIZE Hw Hf Hwf1 Hav1 Hpin1 HCRC HIS
              Htie Hval Hfix Htot)
    as (q2 & E2 & R2 & M2 & W2).
  exists 2%nat, q2. split.
  - cbn [inf_loop]. rewrite S1. cbv iota.
    unfold inf_step, q_mode. rewrite Hm1.
    rewrite E2. reflexivity.
  - split; [exact R2|].
    split; [exact M2|].
    rewrite W2. reflexivity.
Qed.

Print Assumptions zr_zl_tail_pos.
Print Assumptions zr_gz_tail_pos.
Print Assumptions adler32_z_nil_fix.
Print Assumptions crc32_z_nil_fix.
