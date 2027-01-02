(* SPDX-License-Identifier: MIT *)
(** * ZHOHeap — the heap ORDER side: zlib's priority queue extracts the
      (freq, depth)-lex minima.

    The proved corpus (PqDown/BtCensus1) has the
    MULTISET side (lcount preservation); nothing anywhere orders the heap.
    This file adds exactly that: [smaller] is a total transitive preorder,
    [HeapOkFrom] is the array-heap property, [bt_heapify] establishes it,
    the two [pqdownheap] calls inside [bt_step] restore it, and therefore
    each combine-loop trip pops the two lex-minimal live elements.

    The cost-optimality proof consumes [bt_step_minima] to inhabit
    Théry's [one_step].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  BtWin BtStep BtCensus1.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZHOHeap () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4Tree00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z8ltb_specC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6t_freqI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3ltbI47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2or00I47Corelib4Init5Logic2eq00C47Corelib4Init9Datatypes3orbC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z3lebK47Corelib4Init9Datatypes4bool01C56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z8leb_specK47Corelib4Init5Logic2or02K47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic3notK47Corelib4Init5Logic2or01C46Stdlib4Bool4Bool>absurd_eq_trueC47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib7Numbers7BinNums1Z01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7smaller".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 0. Helpers (window counts, tree-projection frames, div facts) *)

Lemma zho_div2_lt : forall j, 1 <= j -> j / 2 < j.
Proof. intros j Hj. apply Z.div_lt; lia. Qed.

Lemma zho_div2_ge1 : forall j, 2 <= j -> 1 <= j / 2.
Proof. intros j Hj. apply Z.div_le_lower_bound; lia. Qed.

Lemma zho_child_of : forall j k, 2 <= j -> j / 2 = k -> j = 2 * k \/ j = 2 * k + 1.
Proof.
  intros j k Hj Hd.
  pose proof (Z.div_mod j 2 ltac:(lia)) as He.
  pose proof (Z.mod_pos_bound j 2 ltac:(lia)) as Hm.
  lia.
Qed.

Lemma zho_mul2_div : forall k, (2 * k) / 2 = k.
Proof. intro k. rewrite Z.mul_comm. apply Z.div_mul. lia. Qed.

Lemma zho_mul2p1_div : forall k, (2 * k + 1) / 2 = k.
Proof.
  intro k. replace (2 * k + 1) with (1 + k * 2) by ring.
  rewrite Z.div_add by lia.
  rewrite Z.div_small by lia. ring.
Qed.

Lemma t_freq_setfreq_other : forall t i v j,
  j <> i -> t_freq (t_setfreq t i v) j = t_freq t j.
Proof.
  intros t i v j H. unfold t_freq, t_setfreq. cbn [tr_fc].
  apply zset_other. exact H.
Qed.

Lemma t_freq_setdad : forall t i v j,
  t_freq (t_setdad t i v) j = t_freq t j.
Proof. reflexivity. Qed.

Lemma lcount_split_last : forall a hlen x,
  1 <= hlen ->
  lcount a hlen x = lcount a (hlen - 1) x + ind (Z.eqb (a hlen) x).
Proof.
  intros a hlen x H. unfold lcount, wcount.
  replace (Z.to_nat hlen) with (S (Z.to_nat (hlen - 1))) by lia.
  rewrite wsum_split_last.
  replace (1 + Z.of_nat (Z.to_nat (hlen - 1))) with hlen by lia.
  reflexivity.
Qed.

Lemma lcount_zset_out : forall a hlen i v x,
  hlen < i ->
  lcount (zset a i v) hlen x = lcount a hlen x.
Proof.
  intros a hlen i v x H. unfold lcount. apply wcount_ext_window.
  intros j Hj. apply zset_other. lia.
Qed.

Lemma lcount_pos_inv : forall a hlen x,
  1 <= lcount a hlen x -> exists i, 1 <= i <= hlen /\ a i = x.
Proof.
  intros a hlen x H.
  destruct (wcount_pos_inv a 1 (Z.to_nat hlen) x H) as (i & Hi & Hx).
  exists i. split; [lia | exact Hx].
Qed.

Lemma lcount_of_member : forall a hlen i,
  1 <= i <= hlen -> 1 <= lcount a hlen (a i).
Proof.
  intros a hlen i Hi.
  apply (wcount_of_member a 1 (Z.to_nat hlen) (a i) i); [lia | reflexivity].
Qed.

(** ** 1. [smaller] is a total transitive preorder *)

Lemma smaller_total : forall t dep n m,
  smaller t dep n m = true \/ smaller t dep m n = true.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZHOHeap ()) [] "p%1p%2p%3p'2g0000g001Kg002cS10Q10g003AS11g003cS12f3f1O2S13Q12f3f0O2S14O2g005>S15g005bS16Q13Q14O2g006>S17Q14Q13O2g006ZS18Q13Q14O2O3Q18Q12f4f2O2Q12f4f1O2O2g0077S19Q15Q16Q12f5f3O2S1:Q12f5f2O2S1;O2Q17Q1;Q1:O2g007WS1<g0081S1=Q19g008KS1>f1g008hS1?g009FS1@Q12f7f5O2S1AQ12f7f4O2S1BO2g009cS1Cf6f5O1f6f4O1O2O2O2g00:@S1DO3Q1=Q19Q1>Q18Q1BQ1AO2S1EQ1?Q1@Q1BQ1AO2Q1Cf6f4O1f6f5O1O2O2O2Q1DO3O2f1Q16Q12f6f4O2S1FQ12f6f3O2S1GO2Q11Q1BQ1AO2S1HQ15Q16Q1BQ1AO2Q17Q1AQ1BO2Q1EO3S1IQ18Q12f8f5O2Q12f8f6O2O2S1JQ19Q15Q16Q12f9f6O2S1KQ12f9f7O2S1LO2S1MQ17Q1LQ1KO2S1NQ1<Q1=Q19Q1>Q1DQ1?Q1@Q12f;f9O2S1OQ12f;f8O2S1PO2S1QQ1Cf:f9O1f:f8O1O2O2S1RO2Q1DO3Q1=Q19Q1>f1Q1?Q1@Q1PQ1OO2Q1Cf:f8O1f:f9O1O2O2O2Q1DO3S1SO2f1Q16Q12f:f7O2S1TQ12f:f8O2S1UO2S1Vg00:`S1WQ1OQ1PO2S1Xg00;BS1YQ1=Q10Q1OQ1PO3Q1QO2S1ZQ1@Q12f<f:O2Q12f<f9O2O2S1[Q19Q1YQ1=Q10Q12f=f;O2Q12f=f:O2O3S1\Q1<Q1=Q19Q1>Q1DQ1?f1Q1Cf>f=O1f>f<O1O2O2S1]O2Q1DO3S1^Q1=Q19Q1>Q1DQ1?Q1@Q12f?f<O2S1_Q12f?f=O2S1`O2S1aQ1Cf>f<O1f>f=O1O2O2S1bO2Q1DO3S1cO2f1Q1=Q10Q12f>f<O2Q12f>f;O2O3S1dQ1WQ1_Q1`O2S1eQ1YQ1=Q10Q1_Q1`O3Q1aO2S1fQ1@Q12f@f=O2Q12f@f>O2O2S1gQ19Q1YQ1=Q10Q12fAf>O2Q12fAf?O2O3S1hQ1<Q1=Q19Q1>Q1DQ1?Q1DQ1CfBfAO1fBf@O1O2S1iO2S1jO2Q1DO3S1kQ1=Q19Q1>Q1DQ1?f1Q1CfBf@O1fBfAO1O2O2S1lO2Q1DO3S1mO2f1Q1=Q10Q12fBf?O2Q12fBf@O2O3S1ng00;eS1ofBfAO1fBf@O1O2S1pQ15Q17fBfAO1fBf@O1O2Q16fBf@O1fBfAO1O2Q1iO3S1qQ1CfCfBO1fCfAO1O2S1rQ19Q15Q17fDfCO1fDfBO1O2S1sQ16fDfBO1fDfCO1O2S1tQ1<Q1=Q19Q1>Q1DQ1?Q1Df1O2S1uO2Q1DO3S1vQ1=Q19Q1>Q1DQ1?Q1DQ1CfFfDO1fFfEO1O2S1wO2S1xO2Q1DO3S1yO2f1Q17fEfDO1fEfCO1O2S1zQ1ofFfDO1fFfEO1O2S1{Q15Q17fFfDO1fFfEO1O2Q16fFfEO1fFfDO1O2Q1wO3S1|Q1CfGfEO1fGfFO1O2S1}Q19Q15Q17fHfFO1fHfGO1O2S1~Q16fHfGO1fHfFO1O2S20Q1<Q1=Q19Q1>Q1DQ1?Q1DQ1DO2S21O2Q1DO3S22Q1vO2f1Q17fIfGO1fIfHO1O2S23g00<GS24Q1=Q19Q1DQ1DO3S25Q25g00<aQ19Q1DO2S26O3S27Q1<Q22Q22O2ei202H2pB0120f0O1Q16fIfHO1fIfGO1O2S28Q27Q1<Q22Q1=Q19Q1>Q1DQ1?Q1Dg00=;S29O2S2:O2Q1DO3S2;O2epB0120f0O1i211bn200212100000021000010000i222b0pB2122pB2121i232H1pB0123f0O1Q16fEfCO1fEfDO1O2S2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2;Q1vO2f1Q23Q27Q1<Q2;Q22O2epB0120f0O1Q28Q27Q1<Q2;Q2;O2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121i242e0pB0124f0O1g00=[S2=Q1nO1S2>Q1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q1vQ1=Q19Q1>Q1DQ1?Q29Q1wO2S2?O2Q1DO3S2@O2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q22Q1=Q19Q1>Q1DQ1?Q29f1O2S2AO2Q1DO3S2BO2f1Q23Q27Q1<Q22Q1=Q19Q1>Q1DQ1?Q29Q1DO2S2CO2Q1DO3S2DO2epB0120f0O1Q28Q27Q1<Q22Q1=Q19Q1>Q1DQ1?Q29Q29O2S2EO2Q1DO3S2FO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2;Q2BO2f1Q23Q27Q1<Q2;Q2DO2epB0120f0O1Q28Q27Q1<Q2;Q2FO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121i252n0pB0125f0O1i261ri271ei281nn10212112600021112711128pB2121pB2126pB0127f0O1Q2=Q1dO1S2GQ1eQ1fQ1gQ19Q1YQ1hQ1<Q1=Q19Q1>Q1DQ1?Q29Q1iO2S2HO2Q1DO3S2IQ1mO2f1Q1nQ1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2BQ1yO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2DQ1vO2f1Q23Q27Q1<Q2DQ22O2epB0120f0O1Q28Q27Q1<Q2DQ2;O2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2FQ1vO2f1Q23Q27Q1<Q2FQ22O2epB0120f0O1Q28Q27Q1<Q2FQ2;O2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0127f0O1Q2>Q1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2BQ2@O2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2DQ2BO2f1Q23Q27Q1<Q2DQ2DO2epB0120f0O1Q28Q27Q1<Q2DQ2FO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2FQ2BO2f1Q23Q27Q1<Q2FQ2DO2epB0120f0O1Q28Q27Q1<Q2FQ2FO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121i292n1pB0129f0O1n10212112600021112711128pB2121pB2126pB0125f0O1n10212112600021112711128pB2121pB2126i2:2H0pB012:f0O1Q17Q1UQ1TO2S2JQ1XQ1ZQ1[Q19Q1YQ1\Q1<Q1^Q1=Q19Q1>Q29Q1bO2Q1DO3S2KO2f1Q1dQ1eQ1fQ1gQ19Q1YQ1hQ1<Q1kQ1=Q19Q1>Q29Q1lO2Q1DO3S2LO2f1Q1nQ1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q1vQ1=Q19Q1>Q29Q1xO2Q1DO3S2MO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q22Q1=Q19Q1>Q29Q1uO2Q1DO3S2NO2f1Q23Q27Q1<Q22Q1=Q19Q1>Q29Q21O2Q1DO3S2OO2epB0120f0O1Q28g00>4Q25Q1=Q19Q29Q1DO3S2PQ26O3S2QQ1<Q22Q1=Q19Q1>Q29Q2:O2Q1DO3S2RO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2;Q2NO2f1Q23Q27Q1<Q2;Q2OO2epB0120f0O1Q28Q2QQ1<Q2;Q2RO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0124f0O1Q2>Q1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q1vQ1=Q19Q1>Q29Q2?O2Q1DO3S2SO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q22Q1=Q19Q1>Q29Q2AO2Q1DO3S2TO2f1Q23Q24Q25Q2Pg00>NS2UQ29f8g00?0S2VQ10Q12fKfIO2S2WQ12fKfHO2S2Xf<O4O1O2S2YO3S2ZQ1<Q22Q1=Q19Q1>Q29Q2CO2Q1DO3S2[O2epB0120f0O1Q28Q2ZQ1<Q22Q1=Q19Q1>Q29Q2EO2Q1DO3S2\O2epB0120f0O1n200212100000021100011000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2;Q2TO2f1Q23Q2ZQ1<Q2;Q2[O2epB0120f0O1Q28Q2ZQ1<Q2;Q2\O2epB0120f0O1n200212100000021100011000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0125f0O1n10212112600021112711128pB2121pB2126pB0127f0O1Q2GQ1eQ1fQ1gQ19Q1YQ1hQ1<Q2IQ2LO2f1Q1nQ1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2BQ2MO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2DQ2NO2f1Q23Q27Q1<Q2DQ2OO2epB0120f0O1Q28Q24Q25Q2PQ2UQ29f<Q2VQ10Q2XQ2Wf8O4O1O2S2]O3S2^Q1<Q2DQ2RO2epB0120f0O1n200212100000021000011000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2FQ2NO2f1Q23Q27Q1<Q2FQ2OO2epB0120f0O1Q28Q2^Q1<Q2FQ2RO2epB0120f0O1n200212100000021000011000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0127f0O1Q2>Q1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2BQ2SO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2DQ2TO2f1Q23Q2QQ1<Q2DQ2[O2epB0120f0O1Q28Q2QQ1<Q2DQ2\O2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2FQ2TO2f1Q23Q2QQ1<Q2FQ2[O2epB0120f0O1Q28Q2QQ1<Q2FQ2\O2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0129f0O1n10212112600021112711128pB2121pB2126pB0125f0O1n10212112600021112711128pB2121pB2126pB012:f0O1n200212100000021100011000pB2122pB2121i2;1HpB012;f0O1Q17Q1GQ1FO2Q1HQ1IQ1JQ19Q15Q1MQ1NQ1<Q1=Q19Q1>Q29Q1RO2Q1DO3Q1SO2f1Q1VQ1XQ1ZQ1[Q19Q1YQ1\Q1<Q1=Q19Q1>Q29Q1]O2Q1DO3S2_Q1cO2f1Q1dQ1eQ1fQ1gQ19Q1YQ1hQ1<Q1=Q19Q1>Q29Q1jO2Q1DO3S2`Q1mO2f1Q1nQ1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2NQ1yO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2OQ1vO2f1Q23Q27Q1<Q2OQ22O2epB0120f0O1Q28Q27Q1<Q2OQ2;O2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2RQ1vO2f1Q23Q24Q2PQ25Q26O3S2aQ1<Q2RQ22O2epB0120f0O1Q28Q2aQ1<Q2RQ2;O2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0124f0O1Q2>Q1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2NQ2@O2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2OQ2BO2f1Q23Q27Q1<Q2OQ2DO2epB0120f0O1Q28Q27Q1<Q2OQ2FO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2RQ2BO2f1Q23Q2aQ1<Q2RQ2DO2epB0120f0O1Q28Q2aQ1<Q2RQ2FO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0125f0O1n10212112600021112711128pB2121pB2126pB0127f0O1Q2GQ1eQ1fQ1gQ19Q1YQ1hQ1<Q1=Q19Q1>Q29Q2HO2Q1DO3S2bQ1mO2f1Q1nQ1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2TQ1yO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2[Q1vO2f1Q23Q2aQ1<Q2[Q22O2epB0120f0O1Q28Q2aQ1<Q2[Q2;O2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2\Q1vO2f1Q23Q2aQ1<Q2\Q22O2epB0120f0O1Q28Q2aQ1<Q2\Q2;O2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0127f0O1Q2>Q1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2TQ2@O2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2[Q2BO2f1Q23Q2aQ1<Q2[Q2DO2epB0120f0O1Q28Q2aQ1<Q2[Q2FO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2\Q2BO2f1Q23Q2aQ1<Q2\Q2DO2epB0120f0O1Q28Q2aQ1<Q2\Q2FO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0129f0O1n10212112600021112711128pB2121pB2126pB0125f0O1n10212112600021112711128pB2121pB2126pB012:f0O1Q2JQ1XQ1ZQ1[Q19Q1YQ1\Q1<Q2_Q2KO2f1Q1dQ1eQ1fQ1gQ19Q1YQ1hQ1<Q2`Q2LO2f1Q1nQ1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2NQ2MO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2OQ2NO2f1Q23Q27Q1<Q2OQ2OO2epB0120f0O1Q28Q2QQ1<Q2OQ2RO2epB0120f0O1n200212100000021000010000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2RQ2NO2f1Q23Q2aQ1<Q2RQ2OO2epB0120f0O1Q28p-0Q10Q10g00?LS2cg00?lS2dO1g00@XS2eQ2dO1g00A8S2fQ10Q2fQ10g00AVS2gQ10f2O2S2hf2g00B4S2iQ10O1O4f2Q2gQ10f1O2O4g00BRS2jQ10O1g00C0S2kg00CTS2lQ10O1g00D?S2mg00D^S2nQ2ng00E>S2og00E^S2pQ2lQ10O1Q2mQ2nQ2nQ2og00FBS2qQ10g00FmS2rQ10g00GPS2sQ2sg00H5S2tO1O1O2S2ug00HZS2vQ2rQ10g00IAQ2tO1O2S2wO4g00IfS2xO7g00JFS2yQ2nO1Q2kQ2lQ10O1Q2mQ2nQ2nQ2oQ2pQ2lQ10O1Q2mQ2nQ2nQ2oQ2qQ10Q2wQ2vQ2uO4Q2xO7Q2yQ2nO1g00JhQ2lQ10O1Q2mQ2nQ2nQ2of4O6S2zO8O8g00KLQ2lQ10O1Q2oO2S2{g00Knf0f2Q26Q1=Q19g00L`f0f2O2Q1DO3dg00MLQ10g00Mkf1O3O4S2|i2<4__ffpB212<i2=8__varmappB212=i2>5__witpB212>i2?4__x1pB012?i2@4__x2pB012@i2A4__p1pB012Ap-0Q10Q10Q16f1f0O2Q16f1f2O2f4pB1000pB1000pB112?pB112@pB112Af0Q1<Q2PQ2PO2S2}fKfJO1fKfIO1f1f5O5i2B7__arithpB212BQ1<Q2RQ2RO2epB0120f0O1n200212100000021000011000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0124f0O1Q2>Q1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2NQ2SO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2OQ2TO2f1Q23Q2ZQ1<Q2OQ2[O2epB0120f0O1Q28Q2ZQ1<Q2OQ2\O2epB0120f0O1n200212100000021100011000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2RQ2TO2f1Q23Q24Q2PQ2PQ2YO3S2~Q1<Q2RQ2[O2epB0120f0O1Q28Q2~Q1<Q2RQ2\O2epB0120f0O1n200212100000021100011000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0125f0O1n10212112600021112711128pB2121pB2126pB0127f0O1Q2GQ1eQ1fQ1gQ19Q1YQ1hQ1<Q2bQ2LO2f1Q1nQ1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2TQ2MO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2[Q2NO2f1Q23Q2aQ1<Q2[Q2OO2epB0120f0O1Q28Q24Q2PQ2PQ2]O3S30Q1<Q2[Q2RO2epB0120f0O1n200212100000021000011000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2\Q2NO2f1Q23Q2aQ1<Q2\Q2OO2epB0120f0O1Q28Q30Q1<Q2\Q2RO2epB0120f0O1n200212100000021000011000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0127f0O1Q2>Q1pQ1qQ1rQ19Q15Q1sQ1tQ1<Q2TQ2SO2f1Q1zQ1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2[Q2TO2f1Q23p-0Q10Q10Q2cQ2dO1Q2eQ2dO1Q2fQ10Q2hf1Q2iQ10O1O4Q2jQ10O1Q2kQ2lQ10O1Q2mQ2nQ2nQ2og00NIQ2lQ10O1Q2mQ2nQ2nQ2oQ2pQ2lQ10O1Q2mQ2nQ2nQ2oQ2qQ10Q2rQ10Q2sQ2tO1O2S31g00NmQ2rQ10Q2tO2S32O4Q2xO7O6Q2yQ2nO1Q2kQ2lQ10O1Q2mQ2nQ2nQ2oQ2pQ2lQ10O1Q2mQ2nQ2nQ2oQ2qQ10Q31g00OTS33Q32O4Q2xO7Q2yQ2nO1Q2kQ2lQ10O1Q2mQ2nQ2nQ2oQ2pQ2lQ10O1Q2mQ2nQ2nQ2oQ2qQ10Q32Q33Q31O4Q2xO7Q2yQ2nO1Q2zO8O8O8Q2{Q2|pB212<pB212=pB212>pB012?pB012@pB012Ap-0Q10Q10Q1=Q10f1f0O3g00P;pB1000Q17f2f1O2Q17f2f3O2f5pB1000pB1000pB1000pB112?pB112@pB112Af0Q2}Q12fLfJO2Q12fLfIO2f=fAfEO6pB212BS34Q1<Q2[Q2[O2epB0120f0O1Q28Q34Q1<Q2[Q2\O2epB0120f0O1n200212100000021100011000pB2122pB2121pB0123f0O1Q2<Q1{Q1|Q1}Q19Q15Q1~Q20Q1<Q2\Q2TO2f1Q23Q34Q1<Q2\Q2[O2epB0120f0O1Q28Q34Q1<Q2\Q2\O2epB0120f0O1n200212100000021100011000pB2122pB2121pB0123f0O1n200212100000021100011000pB2122pB2121pB0129f0O1n10212112600021112711128pB2121pB2126pB0125f0O1n10212112600021112711128pB2121pB2126pB012:f0O1n200212100000021100011000pB2122pB2121pB012;f0O1n200212100001021100011000pB2122pB2121Q1<Q1=Q19g00PXS35f3f2f1f0O4Q1DO3Q1=Q19Q35f3f2f0f1O4Q1DO3O2ei2C1mpB012CpB0128i2D3deppB012Di2E1tpB012Eo").
Qed.

Lemma smaller_trans : forall t dep a b c,
  smaller t dep a b = true -> smaller t dep b c = true ->
  smaller t dep a c = true.
Proof.
  intros t dep a b c Hab Hbc. unfold smaller in *.
  apply orb_true_iff in Hab. apply orb_true_iff in Hbc.
  apply orb_true_iff.
  destruct Hab as [Hab|Hab]; destruct Hbc as [Hbc|Hbc].
  - left. apply Z.ltb_lt in Hab. apply Z.ltb_lt in Hbc.
    apply Z.ltb_lt. lia.
  - apply andb_true_iff in Hbc as [He Hd]. apply Z.eqb_eq in He.
    left. apply Z.ltb_lt in Hab. apply Z.ltb_lt. lia.
  - apply andb_true_iff in Hab as [He Hd]. apply Z.eqb_eq in He.
    left. apply Z.ltb_lt in Hbc. apply Z.ltb_lt. lia.
  - apply andb_true_iff in Hab as [He1 Hd1].
    apply andb_true_iff in Hbc as [He2 Hd2].
    apply Z.eqb_eq in He1. apply Z.eqb_eq in He2.
    apply Z.leb_le in Hd1. apply Z.leb_le in Hd2.
    right. apply andb_true_iff. split.
    + apply Z.eqb_eq. lia.
    + apply Z.leb_le. lia.
Qed.

Lemma smaller_refl : forall t dep n, smaller t dep n n = true.
Proof.
  intros t dep n. unfold smaller.
  rewrite Z.eqb_refl, Z.leb_refl, andb_true_r, orb_true_r.
  reflexivity.
Qed.

(** [smaller] reads only [t_freq] and [dep] at its two indices: frame. *)
Lemma smaller_frame : forall t t' dep dep' a b,
  t_freq t a = t_freq t' a -> t_freq t b = t_freq t' b ->
  dep a = dep' a -> dep b = dep' b ->
  smaller t dep a b = smaller t' dep' a b.
Proof.
  intros t t' dep dep' a b H1 H2 H3 H4. unfold smaller.
  rewrite H1, H2, H3, H4. reflexivity.
Qed.

(** ** 2. The array-heap property *)

(** All parent-child pairs with parent slot [>= n] are ordered.  The full
    heap property is [HeapOkFrom .. 1]; [bt_heapify]'s loop invariant is
    [HeapOkFrom .. (n+1)]; "heap with a fresh root" is [HeapOkFrom .. 2]. *)
Definition HeapOkFrom (t : Tree) (dep hp : zarr) (hlen n : Z) : Prop :=
  forall j, 2 <= j <= hlen -> n <= j / 2 ->
    smaller t dep (hp (j / 2)) (hp j) = true.

Lemma heapokfrom_vacuous : forall t dep hp hlen n,
  hlen < 2 * n -> HeapOkFrom t dep hp hlen n.
Proof.
  intros t dep hp hlen n Hlt j Hj Hn. exfalso.
  assert (j / 2 < n) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

(** the root of a heap is lex-minimal over the window *)
Theorem heap_root_min : forall t dep hp hlen j,
  HeapOkFrom t dep hp hlen 1 -> 1 <= j <= hlen ->
  smaller t dep (hp 1) (hp j) = true.
Proof.
  intros t dep hp hlen j Hok.
  remember (Z.to_nat j) as nj eqn:Enj. revert j Enj.
  induction nj as [nj IH] using Wf_nat.lt_wf_ind; intros j Enj Hj.
  destruct (Z.eqb_spec j 1) as [->|Hne]; [apply smaller_refl|].
  assert (Hd1 : 1 <= j / 2) by (apply zho_div2_ge1; lia).
  assert (Hdlt : j / 2 < j) by (apply zho_div2_lt; lia).
  eapply smaller_trans.
  - apply (IH (Z.to_nat (j / 2))); [lia | reflexivity | lia].
  - apply Hok; lia.
Qed.

(** ** 3. Sift-down: [pqdownheap] at [n] extends the heap region by one *)

(** [pq_down]'s slots below [k] are never written. *)
Lemma pq_down_below : forall fuel t dep hp hlen v k p,
  1 <= p < k -> pq_down fuel t dep hp hlen v k p = hp p.
Proof.
  induction fuel as [|f IH]; intros t dep hp hlen v k p Hp.
  - cbn [pq_down]. apply zset_other. lia.
  - cbn [pq_down].
    destruct (Z.leb (2 * k) hlen) eqn:E2k;
      [apply Z.leb_le in E2k | apply zset_other; lia].
    remember (if (Z.ltb (2 * k) hlen)
                 && smaller t dep (hp (2 * k + 1)) (hp (2 * k))
              then 2 * k + 1 else 2 * k) as j' eqn:Ej'.
    assert (Hkj : k < j').
    { subst j'.
      destruct ((Z.ltb (2 * k) hlen)
                  && smaller t dep (hp (2 * k + 1)) (hp (2 * k))); lia. }
    destruct (smaller t dep v (hp j')) eqn:Es.
    + apply zset_other. lia.
    + rewrite IH by lia. apply zset_other. lia.
Qed.

(** The generalized sift-down invariant.  The hole is at slot [k]; [v] is
    the value descending; (A') = all in-region pairs not touching the hole;
    (B') = if the hole has an in-region parent, that parent beats [v] AND
    both of the hole's children (the values the promotion can move up). *)
Lemma pq_down_heapok : forall fuel t dep hp hlen v k n,
  1 <= n -> n <= k <= hlen ->
  2 ^ Z.of_nat fuel * k > hlen ->
  (forall j, 2 <= j <= hlen -> n <= j / 2 -> j / 2 <> k -> j <> k ->
     smaller t dep (hp (j / 2)) (hp j) = true) ->
  (2 <= k -> n <= k / 2 ->
     smaller t dep (hp (k / 2)) v = true
     /\ (2 * k <= hlen -> smaller t dep (hp (k / 2)) (hp (2 * k)) = true)
     /\ (2 * k + 1 <= hlen ->
           smaller t dep (hp (k / 2)) (hp (2 * k + 1)) = true)) ->
  HeapOkFrom t dep (pq_down fuel t dep hp hlen v k) hlen n.
Proof.
  induction fuel as [|f IH]; intros t dep hp hlen v k n Hn Hk Hfuel HA HB.
  - exfalso.
    change (Z.of_nat 0) with 0 in Hfuel.
    rewrite Z.pow_0_r in Hfuel. lia.
  - cbn [pq_down].
    destruct (Z.leb_spec (2 * k) hlen) as [Hch|Hch].
    + (* children exist *)
      remember (if (Z.ltb (2 * k) hlen)
                   && smaller t dep (hp (2 * k + 1)) (hp (2 * k))
                then 2 * k + 1 else 2 * k) as j' eqn:Ej'.
      assert (Hj'w : 2 * k <= j' <= hlen).
      { subst j'.
        destruct ((Z.ltb (2 * k) hlen)
                    && smaller t dep (hp (2 * k + 1)) (hp (2 * k))) eqn:Eb;
          [|lia].
        apply andb_prop in Eb as [Hlt _]. apply Z.ltb_lt in Hlt. lia. }
      assert (Hj'or : j' = 2 * k \/ j' = 2 * k + 1).
      { subst j'.
        destruct ((Z.ltb (2 * k) hlen)
                    && smaller t dep (hp (2 * k + 1)) (hp (2 * k))); lia. }
      assert (Hj'd : j' / 2 = k).
      { destruct Hj'or as [->| ->];
          [apply zho_mul2_div | apply zho_mul2p1_div]. }
      (* j' is a lex-least child *)
      assert (Hminc : forall c, c = 2 * k \/ c = 2 * k + 1 -> c <= hlen ->
                smaller t dep (hp j') (hp c) = true).
      { intros c Hc Hcw. subst j'.
        destruct ((Z.ltb (2 * k) hlen)
                    && smaller t dep (hp (2 * k + 1)) (hp (2 * k))) eqn:Eb.
        - apply andb_prop in Eb as [_ Hs].
          destruct Hc as [->| ->]; [exact Hs | apply smaller_refl].
        - destruct Hc as [->| ->]; [apply smaller_refl|].
          apply andb_false_iff in Eb as [Hlt | Hs].
          + apply Z.ltb_ge in Hlt. lia.
          + destruct (smaller_total t dep (hp (2 * k)) (hp (2 * k + 1)))
              as [Hx|Hx]; [exact Hx | congruence]. }
      destruct (smaller t dep v (hp j')) eqn:Estop.
      * (* STOP: write v at k *)
        intros j Hjw Hjn.
        destruct (Z.eqb_spec j k) as [->|Hjk].
        { (* pair (k/2, k): parent slot untouched, k now holds v *)
          assert (Hkd : k / 2 < k) by (apply zho_div2_lt; lia).
          rewrite zset_same, zset_other by lia.
          destruct (HB ltac:(lia) ltac:(lia)) as [HB1 _]. exact HB1. }
        destruct (Z.eqb_spec (j / 2) k) as [Hpk|Hpk].
        { (* pair (k, child of k): parent now v, child untouched *)
          rewrite Hpk, zset_same, zset_other by lia.
          assert (Hjc : j = 2 * k \/ j = 2 * k + 1)
            by (apply zho_child_of; [lia | exact Hpk]).
          eapply smaller_trans; [exact Estop|].
          apply Hminc; [exact Hjc | lia]. }
        { (* untouched pair *)
          rewrite zset_other by lia. rewrite zset_other by lia.
          apply HA; [lia | exact Hjn | exact Hpk | exact Hjk]. }
      * (* DESCEND: promote hp j' into k, hole moves to j' *)
        assert (Hj'v : smaller t dep (hp j') v = true).
        { destruct (smaller_total t dep v (hp j')) as [Hx|Hx];
            [congruence | exact Hx]. }
        apply IH.
        { exact Hn. }
        { lia. }
        { rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hfuel by lia.
          assert (0 < 2 ^ Z.of_nat f)
            by (apply Z.pow_pos_nonneg; lia).
          nia. }
        { (* A' for the new hole j' *)
          intros j Hjw Hjn Hpj' Hjj'.
          destruct (Z.eqb_spec j k) as [->|Hjk].
          { (* pair (k/2, k): k now holds hp j', a child of the old hole *)
            assert (Hkd : k / 2 < k) by (apply zho_div2_lt; lia).
            rewrite zset_same, zset_other by lia.
            destruct (HB ltac:(lia) ltac:(lia)) as [_ [HB2 HB3]].
            destruct Hj'or as [Ej2|Ej2]; rewrite Ej2.
            - apply HB2; lia.
            - apply HB3; lia. }
          destruct (Z.eqb_spec (j / 2) k) as [Hpk|Hpk].
          { (* pair (k, other child): parent now holds hp j' *)
            rewrite Hpk, zset_same, zset_other by lia.
            assert (Hjc : j = 2 * k \/ j = 2 * k + 1)
              by (apply zho_child_of; [lia | exact Hpk]).
            apply Hminc; [exact Hjc | lia]. }
          { rewrite zset_other by lia. rewrite zset_other by lia.
            apply HA; [lia | exact Hjn | exact Hpk | exact Hjk]. }
        }
        { (* B' for the new hole j': its parent slot is k, holding hp j' *)
          intros H2j' Hnj'2.
          rewrite Hj'd, zset_same.
          split; [|split].
          - exact Hj'v.
          - intro Hw. rewrite zset_other by lia.
            assert (E : (2 * j') / 2 = j') by apply zho_mul2_div.
            specialize (HA (2 * j') ltac:(lia)).
            rewrite E in HA. apply HA; lia.
          - intro Hw. rewrite zset_other by lia.
            assert (E : (2 * j' + 1) / 2 = j') by apply zho_mul2p1_div.
            specialize (HA (2 * j' + 1) ltac:(lia)).
            rewrite E in HA. apply HA; lia.
        }
    + (* no children: write v at k *)
      intros j Hjw Hjn.
      destruct (Z.eqb_spec j k) as [->|Hjk].
      { assert (Hkd : k / 2 < k) by (apply zho_div2_lt; lia).
        rewrite zset_same, zset_other by lia.
        destruct (HB ltac:(lia) ltac:(lia)) as [HB1 _]. exact HB1. }
      destruct (Z.eqb_spec (j / 2) k) as [Hpk|Hpk].
      { exfalso.
        assert (Hjc : j = 2 * k \/ j = 2 * k + 1)
          by (apply zho_child_of; [lia | exact Hpk]).
        lia. }
      { rewrite zset_other by lia. rewrite zset_other by lia.
        apply HA; [lia | exact Hjn | exact Hpk | exact Hjk]. }
Qed.

Theorem pqdownheap_extend : forall t dep hp hlen n,
  1 <= n <= hlen -> hlen <= 573 ->
  HeapOkFrom t dep hp hlen (n + 1) ->
  HeapOkFrom t dep (pqdownheap t dep hp hlen n) hlen n.
Proof.
  intros t dep hp hlen n Hn Hcap Hok.
  unfold pqdownheap.
  apply pq_down_heapok.
  - lia.
  - lia.
  - assert (E : 2 ^ Z.of_nat 12 = 4096) by reflexivity. nia.
  - intros j Hj Hn2 Hne _. apply Hok; [lia | lia].
  - intros H2 Hle. exfalso.
    assert (n / 2 < n) by (apply zho_div2_lt; lia). lia.
Qed.

(** ** 4. [bt_heapify] establishes the heap property *)

Theorem bt_heapify_heapok : forall fuel t dep hp hlen n,
  Z.of_nat fuel >= n -> 0 <= n <= hlen -> hlen <= 573 ->
  HeapOkFrom t dep hp hlen (n + 1) ->
  HeapOkFrom t dep (bt_heapify fuel t dep hp hlen n) hlen 1.
Proof.
  induction fuel as [|f IH]; intros t dep hp hlen n Hf Hn Hcap Hok.
  - cbn [bt_heapify]. assert (n = 0) by lia. subst n.
    replace 1 with (0 + 1) by lia. exact Hok.
  - cbn [bt_heapify].
    destruct (Z.ltb_spec n 1) as [Hlt|Hge].
    + assert (n = 0) by lia. subst n.
      replace 1 with (0 + 1) by lia. exact Hok.
    + apply IH; [lia | lia | lia |].
      replace (n - 1 + 1) with n by lia.
      apply pqdownheap_extend; [lia | lia | exact Hok].
Qed.

(** ** 5. One [bt_step] trip pops the two lex-minima *)

(** live indices sit strictly below the node counter (freshness), so the
    trip's [t_setfreq]/[t_setdad]/[dep] writes at [node]/[n]/[m] cannot
    alias a surviving live slot.  Discharged from the
    proved census invariant. *)
Record StepPre (st : BtSt) : Prop := mkStepPre {
  sp_hlen  : 2 <= b_hlen st;
  sp_cap   : 2 * b_hlen st + 1 <= b_hmax st /\ b_hmax st <= HEAP_SIZE;
  sp_heap  : HeapOkFrom (b_tree st) (b_dep st) (b_heap st) (b_hlen st) 1;
  sp_fresh : forall p, 1 <= p <= b_hlen st -> b_heap st p < b_node st
}.

(** the two pqremove results, named as [bt_step] computes them *)
Definition zho_n (st : BtSt) : Z := b_heap st SMALLEST.
Definition zho_hp2 (st : BtSt) : zarr :=
  pqdownheap (b_tree st) (b_dep st)
             (zset (b_heap st) SMALLEST (b_heap st (b_hlen st)))
             (b_hlen st - 1) SMALLEST.
Definition zho_m (st : BtSt) : Z := zho_hp2 st SMALLEST.

(** the successor record, mirroring [bt_step]'s let-chain verbatim so that
    [bt_step_eq] holds by conversion *)
Definition zho_succ (st : BtSt) : BtSt :=
  let n     := b_heap st SMALLEST in
  let hp1   := zset (b_heap st) SMALLEST (b_heap st (b_hlen st)) in
  let hlen1 := b_hlen st - 1 in
  let hp2   := pqdownheap (b_tree st) (b_dep st) hp1 hlen1 SMALLEST in
  let m     := hp2 SMALLEST in
  let hmax1 := b_hmax st - 1 in
  let hp3   := zset hp2 hmax1 n in
  let hmax2 := hmax1 - 1 in
  let hp4   := zset hp3 hmax2 m in
  let node  := b_node st in
  let t1    := t_setfreq (b_tree st) node
                 (t_freq (b_tree st) n + t_freq (b_tree st) m) in
  let dep1  := zset (b_dep st) node
                 (u8 ((if Z.leb (b_dep st m) (b_dep st n)
                       then b_dep st n else b_dep st m) + 1)) in
  let t2    := t_setdad (t_setdad t1 m node) n node in
  let hp5   := zset hp4 SMALLEST node in
  let hp6   := pqdownheap t2 dep1 hp5 hlen1 SMALLEST in
  {| b_tree := t2; b_heap := hp6; b_dep := dep1;
     b_hlen := hlen1; b_hmax := hmax2; b_node := node + 1 |}.

Lemma bt_step_eq : forall st,
  bt_step st = if Z.leb 2 (b_hlen st - 1)
               then BtCont (zho_succ st) else BtDone (zho_succ st).
Proof. reflexivity. Qed.

Lemma bt_step_succ : forall st st',
  bt_step st = BtCont st' \/ bt_step st = BtDone st' -> st' = zho_succ st.
Proof.
  intros st st' H. rewrite bt_step_eq in H.
  destruct (Z.leb 2 (b_hlen st - 1));
    destruct H as [H|H]; try discriminate; now inversion H.
Qed.

Theorem bt_step_minima : forall st,
  StepPre st ->
  (* (i) n is lex-minimal over the live window *)
  (forall j, 1 <= j <= b_hlen st ->
     smaller (b_tree st) (b_dep st) (zho_n st) (b_heap st j) = true)
  (* (ii) m is lex-minimal over the remainder *)
  /\ (forall j, 1 <= j <= b_hlen st - 1 ->
     smaller (b_tree st) (b_dep st) (zho_m st) (zho_hp2 st j) = true)
  (* (iii) the remainder is the live multiset minus one occurrence of n *)
  /\ (forall x, lcount (zho_hp2 st) (b_hlen st - 1) x
       = lcount (b_heap st) (b_hlen st) x - ind (Z.eqb (zho_n st) x))
  (* (iv) the successor state: multiset = remainder minus m plus node,
          and StepPre is preserved when the loop continues *)
  /\ (forall st', bt_step st = BtCont st' \/ bt_step st = BtDone st' ->
        b_node st' = b_node st + 1
        /\ b_hlen st' = b_hlen st - 1
        /\ (forall x, lcount (b_heap st') (b_hlen st') x
             = lcount (zho_hp2 st) (b_hlen st - 1) x
               - ind (Z.eqb (zho_m st) x) + ind (Z.eqb (b_node st) x))
        /\ (2 <= b_hlen st' -> StepPre st')).
Proof.
  intros st Hpre.
  destruct Hpre as [Hhl Hcap Hheap Hfresh].
  destruct Hcap as [Hgap Hhs].
  assert (Hlen286 : b_hlen st <= 286) by (unfold HEAP_SIZE in Hhs; lia).
  unfold zho_n, zho_m, zho_hp2, SMALLEST.
  (* the remainder heap: root replaced by the last slot, then sifted *)
  assert (Hok2' : HeapOkFrom (b_tree st) (b_dep st)
                    (zset (b_heap st) 1 (b_heap st (b_hlen st)))
                    (b_hlen st - 1) 2).
  { intros j Hj Hn.
    pose proof (Z.mul_div_le j 2 ltac:(lia)) as Hmd.
    assert (Hjge : 4 <= j) by lia.
    assert (Hjd1 : 1 <= j / 2) by (apply zho_div2_ge1; lia).
    rewrite zset_other by lia.
    rewrite zset_other by lia.
    apply Hheap; lia. }
  assert (Hokr : HeapOkFrom (b_tree st) (b_dep st)
                   (pqdownheap (b_tree st) (b_dep st)
                      (zset (b_heap st) 1 (b_heap st (b_hlen st)))
                      (b_hlen st - 1) 1)
                   (b_hlen st - 1) 1).
  { apply pqdownheap_extend; [lia | lia |].
    replace (1 + 1) with 2 by lia. exact Hok2'. }
  set (hp2 := pqdownheap (b_tree st) (b_dep st)
                (zset (b_heap st) 1 (b_heap st (b_hlen st)))
                (b_hlen st - 1) 1) in *.
  assert (Hcnt : forall x, lcount hp2 (b_hlen st - 1) x
       = lcount (b_heap st) (b_hlen st) x - ind (Z.eqb (b_heap st 1) x)).
  { intro x. unfold hp2.
    rewrite pqdownheap_count by lia.
    rewrite lcount_zset by lia.
    rewrite (lcount_split_last (b_heap st) (b_hlen st) x) by lia.
    lia. }
  assert (Hfresh2 : forall p, 1 <= p <= b_hlen st - 1 -> hp2 p < b_node st).
  { intros p Hp.
    assert (H1 : 1 <= lcount hp2 (b_hlen st - 1) (hp2 p))
      by (apply lcount_of_member; lia).
    rewrite Hcnt in H1.
    pose proof (ind_0_1 (Z.eqb (b_heap st 1) (hp2 p))).
    assert (H2 : 1 <= lcount (b_heap st) (b_hlen st) (hp2 p)) by lia.
    destruct (lcount_pos_inv _ _ _ H2) as (i & Hi & Hx).
    rewrite <- Hx. apply Hfresh. exact Hi. }
  split; [|split; [|split]].
  - (* (i) *)
    intros j Hj.
    apply (heap_root_min _ _ _ (b_hlen st)); [exact Hheap | exact Hj].
  - (* (ii) *)
    intros j Hj.
    apply (heap_root_min _ _ _ (b_hlen st - 1)); [exact Hokr | exact Hj].
  - exact Hcnt.
  - (* (iv) *)
    intros st' Hst.
    apply bt_step_succ in Hst. subst st'.
    unfold zho_succ, SMALLEST. cbv zeta.
    cbn [b_tree b_heap b_dep b_hlen b_hmax b_node].
    fold hp2.
    set (n0 := b_heap st 1) in *.
    set (m0 := hp2 1) in *.
    set (node0 := b_node st) in *.
    set (t1' := t_setfreq (b_tree st) node0
                  (t_freq (b_tree st) n0 + t_freq (b_tree st) m0)) in *.
    set (dep1 := zset (b_dep st) node0
                   (u8 ((if Z.leb (b_dep st m0) (b_dep st n0)
                         then b_dep st n0 else b_dep st m0) + 1))) in *.
    set (t2' := t_setdad (t_setdad t1' m0 node0) n0 node0) in *.
    set (hp4 := zset (zset hp2 (b_hmax st - 1) n0)
                  (b_hmax st - 1 - 1) m0) in *.
    set (hp5 := zset hp4 1 node0) in *.
    set (hp6 := pqdownheap t2' dep1 hp5 (b_hlen st - 1) 1) in *.
    assert (Ehp41 : hp4 1 = m0).
    { unfold hp4. rewrite zset_other by lia.
      rewrite zset_other by lia. reflexivity. }
    assert (Hcnt6 : forall x, lcount hp6 (b_hlen st - 1) x
                = lcount hp2 (b_hlen st - 1) x
                  - ind (Z.eqb m0 x) + ind (Z.eqb node0 x)).
    { intro x. unfold hp6.
      rewrite pqdownheap_count by lia.
      unfold hp5.
      rewrite lcount_zset by lia.
      rewrite Ehp41.
      unfold hp4.
      rewrite lcount_zset_out by lia.
      rewrite lcount_zset_out by lia.
      lia. }
    assert (Hfresh6 : forall p, 1 <= p <= b_hlen st - 1 ->
              hp6 p < node0 + 1).
    { intros p Hp.
      assert (H1 : 1 <= lcount hp6 (b_hlen st - 1) (hp6 p))
        by (apply lcount_of_member; lia).
      rewrite Hcnt6 in H1.
      destruct (Z.eqb_spec node0 (hp6 p)) as [Heq|Hne]; [lia|].
      cbn [ind] in H1.
      pose proof (ind_0_1 (Z.eqb m0 (hp6 p))).
      assert (H2 : 1 <= lcount hp2 (b_hlen st - 1) (hp6 p)) by lia.
      destruct (lcount_pos_inv _ _ _ H2) as (i & Hi & Hx).
      rewrite <- Hx.
      assert (hp2 i < b_node st) by (apply Hfresh2; exact Hi).
      unfold node0. lia. }
    assert (Hheap6 : HeapOkFrom t2' dep1 hp6 (b_hlen st - 1) 1).
    { unfold hp6. apply pqdownheap_extend; [lia | lia |].
      replace (1 + 1) with 2 by lia.
      intros j Hj Hn2.
      pose proof (Z.mul_div_le j 2 ltac:(lia)) as Hmd.
      assert (Hjge : 4 <= j) by lia.
      assert (Hjd1 : 1 <= j / 2) by (apply zho_div2_ge1; lia).
      unfold hp5.
      rewrite zset_other by lia.
      rewrite zset_other by lia.
      unfold hp4.
      rewrite zset_other by lia. rewrite zset_other by lia.
      rewrite zset_other by lia. rewrite zset_other by lia.
      assert (Hv1 : hp2 (j / 2) < node0) by (apply Hfresh2; lia).
      assert (Hv2 : hp2 j < node0) by (apply Hfresh2; lia).
      rewrite (smaller_frame t2' (b_tree st) dep1 (b_dep st)).
      - apply Hokr; lia.
      - unfold t2'. rewrite !t_freq_setdad.
        apply t_freq_setfreq_other. lia.
      - unfold t2'. rewrite !t_freq_setdad.
        apply t_freq_setfreq_other. lia.
      - unfold dep1. apply zset_other. lia.
      - unfold dep1. apply zset_other. lia. }
    split; [reflexivity | split; [reflexivity | split]].
    + intro x. apply Hcnt6.
    + intro Hhl'.
      constructor; cbn [b_tree b_heap b_dep b_hlen b_hmax b_node].
      * exact Hhl'.
      * split; lia.
      * exact Hheap6.
      * exact Hfresh6.
Qed.
