(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees DeflateSpec Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  HuffGenCodes SendGo Kraft15 KraftTree KraftAdjust.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  BtWin BtCensus2 BtCensus4 BtCensus5 BtPass1 BtPass2 BtItem6 BtItem6b
  BtBlSide BtClPack BtSized BtTerm BuildTree.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import ZRKraftEq.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZRStrictSupply () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees3TSt00I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:ts_blcountK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula05I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees7D_CODESC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees7L_CODESC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees8sd_elemsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4TK_DC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees=sd_max_lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees7bt_initC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6to_natK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees8ts_treesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees7ts_heapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees8ts_depthK47Corelib7Numbers7BinNums1Z03I47Corelib4Init9Datatypes4prod00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4Tree00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zarrI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff9kraft_sumC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6SendGo9tree_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:build_treeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:ts_maxcodeC47Corelib4Init3Nat;of_num_uintK47Corelib4Init6Number4uint01K47Corelib4Init7Decimal4uint05K47Corelib4Init7Decimal4uint04K47Corelib4Init7Decimal4uint09K47Corelib4Init7Decimal4uint08K47Corelib4Init7Decimal4uint0:K47Corelib4Init7Decimal4uint01C46Stdlib5Lists4List2InI47Corelib4Init5Peano2le00K47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees9bt_force2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees8sd_streeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees9ts_optlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:ts_statlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7BtSized8bt_sizedK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega6VarMap1t03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees7bt_loopC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees9HEAP_SIZEK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4BtSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees:bt_heapifyC56Stdlib6ZArith6BinInt1Z3divI47Corelib4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4BtSt00K47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega3Op205C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3powC89OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit9ZRKraftEqCbuild_tree_kraft_eqC56Stdlib5Arith8PeanoNat3Nat3powC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01C47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6BtTermBbt_loop_terminatesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees6b_hlenC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Z2Nat2id".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** TK_L: heap bounded by [bt_sized], overflow premise at 2^15 *)

Lemma kraft_L : forall s,
  (forall b, b < 0 \/ 15 < b -> ts_blcount s b = 0) ->
  (kraft_sum (SendGo.tree_lens (ts_trees (build_tree TK_L s) TK_L)
       (ts_maxcode (build_tree TK_L s) TK_L)) 15
   = 32768)%nat
  /\ (forall len,
        In len (SendGo.tree_lens (ts_trees (build_tree TK_L s) TK_L)
                  (ts_maxcode (build_tree TK_L s) TK_L)) ->
        (len <= 15)%nat).
Proof.
  intros s Hblc.
  assert (HelL : 3 <= sd_elems TK_L <= L_CODES)
    by (change (sd_elems TK_L) with L_CODES; unfold L_CODES; lia).
  assert (HM : 1 <= sd_max_length TK_L <= 15)
    by (change (sd_max_length TK_L) with 15; lia).
  destruct (bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems TK_L)
              (ts_trees s TK_L) (ts_heap s) (ts_depth s) 0 (-1))
    as [[[[t0 hp0] dep0] hlen0] maxc0] eqn:E0.
  destruct (bt_force2 3%nat (sd_stree TK_L) t0 hp0 dep0 hlen0 maxc0
              (ts_optlen s) (ts_statlen s))
    as [[[[[[t1 hp1] dep1] hlen1] maxc1] ol1] sl1] eqn:E2.
  assert (Hsz : 2 <= hlen1 <= L_CODES)
    by (eapply bt_sized; try eassumption; lia).
  destruct (bt_loop (Z.to_nat HEAP_SIZE)
              {| b_tree := t1;
                 b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1
                             (hlen1 / 2);
                 b_dep := dep1; b_hlen := hlen1; b_hmax := HEAP_SIZE;
                 b_node := sd_elems TK_L |}) as [stf|] eqn:Eloop.
  2:{ exfalso.
      eapply (bt_loop_terminates (Z.to_nat HEAP_SIZE)); [| | exact Eloop].
      - cbn [b_hlen]. lia.
      - cbn [b_hlen].
        rewrite Z2Nat.id by (unfold HEAP_SIZE, L_CODES; lia).
        unfold HEAP_SIZE, L_CODES in *. lia. }
  assert (HK : 4 * (hlen1 - 1) < 2 ^ sd_max_length TK_L)
    by (change (sd_max_length TK_L) with 15;
        change (2 ^ 15) with 32768;
        unfold L_CODES in Hsz; lia).
  destruct (build_tree_kraft_eq TK_L s t0 hp0 dep0 hlen0 maxc0
              t1 hp1 dep1 hlen1 maxc1 ol1 sl1 stf
              HelL HM HK Hblc E0 E2 Eloop)
    as (Emc & Hkr & Hub & _).
  rewrite Emc.
  change (Z.to_nat (sd_max_length TK_L)) with 15%nat in Hkr, Hub.
  change (2 ^ 15)%nat with 32768%nat in Hkr.
  split; [exact Hkr | exact Hub].
Qed.

(** ** TK_D: same route (D_CODES fits the same bounds) *)

Lemma kraft_D : forall s,
  (forall b, b < 0 \/ 15 < b -> ts_blcount s b = 0) ->
  (kraft_sum (SendGo.tree_lens (ts_trees (build_tree TK_D s) TK_D)
       (ts_maxcode (build_tree TK_D s) TK_D)) 15
   = 32768)%nat
  /\ (forall len,
        In len (SendGo.tree_lens (ts_trees (build_tree TK_D s) TK_D)
                  (ts_maxcode (build_tree TK_D s) TK_D)) ->
        (len <= 15)%nat).
Proof.
  ltac2:(KReplay.run1 (kr_t_ZRStrictSupply ()) [] "p%1p%2p%3p'2g0000g001KS10g001ig002CS11f0g002_S12O2Q11g003=S13g003[S14Q14Q14g004@S15O1O1O1S16O1S17f0O2O2g004eS18Q10g005?f2f1O2Q12O3pB1000i201bpB1120g006_S19g007?S1:O1g007kS1;Q1:O1g008KS1<Q10O1g008iS1=Q10O1g009GS1>g009kS1?Q10O1g00:VS1@g00;5S1AQ1Ag00;US1Bg00<5S1CQ1?Q10O1Q1@Q1AQ1AQ1Bg00<YS1DQ10g00=DS1EQ10Q13Q14Q15O1O1S1FO2S1Gg00=gS1HQ1EQ10Q13g00>NS1IQ16O1O1S1JO2S1KO4g00?3S1LO7Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1KQ1HQ1EQ10Q13Q1IQ14Q14Q14Q14Q1IQ1IQ1IQ15O1O1S1MO1S1NO1O1O1O1O1S1OO1S1PO2S1QO4Q1LO7O7g00?SQ1?Q10O1Q1BO2S1Rg00@5f0f2g00@gS1Sg00AAS1Tg00AaS1UO2Q18Q1Tg00BAf0f2O2Q1UO3dg00BmQ10Q12f1O3O4S1Vi214__ffpB2121i228__varmappB2122i235__witpB2123g00CLS1Wg00CgS1XQ1FQ1JO2Q1XQ1JQ1PO2O2f0i247__arithpB2124Q1WQ1XQ1Fg00DCS1YO2Q1XQ1Yg00E`S1ZO2O2eQ1WQ1XQ1Fg00G=S1[g00H[S1\O1O2S1]Q1XQ1[Q1\O1Q1ZO2S1^O2Q19Q1:O1Q1;Q1:O1Q1<Q10O1Q1=Q10O1Q1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1EQ10Q13Q15O1O2S1_Q1HQ1EQ10Q17O2S1`O4Q1LO7Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1`Q1HQ1`O4Q1LO7O7Q1RQ1VpB2121pB2122pB2123Q1WQ1XQ13Q15O1Q17O2Q1XQ17Q17O2O2f0pB2124Q1WQ1XQ13Q15O1g00J5S1aQ1\O1O2Q1XQ1aQ1\O1Q17O2O2g00KXS1bg00M5g00MLS1cQ1ZO1g00MlS1dQ1dg00NKS1eO1O1S1fO2S1gQ12Q1[Q1\O1g00NjS1hf3Q1\O2g00PHS1if3O1g00QeS1jf3O1Q12g00SCS1kQ15O1O8g00SaS1lQ1lQ1lQ1lg00TAS1mg00U]S1nO2S1oQ1nO2S1pQ10O2S1qQ10O2S1rQ1SQ1rf0O2Q18Q1rQ1bQ1gQ12Q1[Q1\O1Q1hf4Q1\O2Q1if4O1Q1jf4O1Q12Q1kQ15O1O8f0O3Q1lQ1qQ10Q18Q1rQ1bQ1gQ12Q1[Q1\O1Q1hf6Q1\O2Q1if6O1Q1jf6O1Q12Q1kQ15O1O8f0O3Q1WQ18g00W6S1sg00WUS1tg00Y3S1uQ1hg00ZSS1vQ1\f7O2S1wQ1\O2g00\3S1xQ1wQ1\O2O2Q1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1dQ1fO1S1yO1O1O1O1O1O1O1O1O1O1O1O1S1zO2g00]Sg00^2g00^Og00^mg00_Kg00_ig00`Gg00`eO1O1O1O1O1O1O1S1{O3Q1sg00aCS1|Q1sf0Q1uQ1hQ1vQ1\f8O2S1}Q1\O2Q1xQ1}Q1\O2O2O3g00aZS1~f1Q1zO2S20pB1000i253lenpB1125O2i262E0pB1126f1Q1qQ1lQ1pQ10Q10Q18Q1rQ1bQ1gQ12Q1[Q1\O1Q1hf:Q1\O2Q1if:O1Q1jf:O1Q12Q1kQ15O1O8g00b4S21Q1qQ10f1f0O4O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\f;O2S22Q1\O2Q1xQ22Q1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\f<O2S23Q1\O2Q1xQ23Q1\O2O2O3Q20pB1000pB1125O2pB1126i271zpB1127f0Q1pQ1lQ1oQ1nQ10Q10Q18Q1rQ1bQ1gQ12Q1[Q1\O1Q1hf>Q1\O2Q1if>O1Q1jf>O1Q12Q1kQ15O1O8Q21Q1qQ10Q21Q1pQ10f2f1O4f0O4O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\f?O2S24Q1\O2Q1xQ24Q1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\f@O2S25Q1\O2Q1xQ25Q1\O2O2O3Q20pB1000pB1125O2pB1126pB1127pB1127f0Q1oQ1lQ1mQ1nQ1nQ10Q10Q18Q1rQ1bQ1gQ12Q1[Q1\O1Q1hfBQ1\O2Q1ifBO1Q1jfBO1Q12Q1kQ15O1O8Q21Q1qQ10Q21Q1pQ10Q21Q1oQ1nf3f2O4f1O4f0O4O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\fCO2S26Q1\O2Q1xQ26Q1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\fDO2S27Q1\O2Q1xQ27Q1\O2O2O3Q20pB1000pB1125O2pB1126pB1127pB1127pB1127f0Q1mQ1nQ1nQ10Q10Q18Q1rQ1bQ1gQ12Q1[Q1\O1Q1hfEQ1\O2Q1ifEO1Q1jfEO1Q12Q1kQ15O1O8Q21Q1qQ10Q21Q1pQ10Q21Q1oQ1nQ21Q1mQ1nf4f3O4f2O4f1O4f0O4O3g00bTS28Q1yg00d3S29Q1\O1f5f4f3f2f1g00eQS2:fFO1g00g0S2;fFO1O9Q1lQ1lQ1rQ10O2S2<Q10O2S2=Q1SQ2=f0O2Q18Q2=Q28Q1yQ29Q1\O1f6f5f4f3f2Q2:fGO1Q2;fGO1O9f0O3Q1lQ2<Q10Q18Q2=Q28Q1yQ29Q1\O1f8f7f6f5f4Q2:fIO1Q2;fIO1O9f0O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\fJO2S2>Q1\O2Q1xQ2>Q1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\fKO2S2?Q1\O2Q1xQ2?Q1\O2O2O3Q20pB1000pB1125O2i282E2pB1128f1Q2<Q1lQ1rQ10Q10Q18Q2=Q28Q1yQ29Q1\O1f<f;f:f9f8Q2:fMO1Q2;fMO1O9Q21Q2<Q10f1f0O4O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\fNO2S2@Q1\O2Q1xQ2@Q1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\fOO2S2AQ1\O2Q1xQ2AQ1\O2O2O3Q20pB1000pB1125O2pB1128pB1127f0Q1rQ1lQ1qQ10Q10Q10Q18Q2=Q28Q1yQ29Q1\O1f@f?f>f=f<Q2:fQO1Q2;fQO1O9Q21Q2<Q10Q21Q1rQ10f2f1O4f0O4O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\fRO2S2BQ1\O2Q1xQ2BQ1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\fSO2S2CQ1\O2Q1xQ2CQ1\O2O2O3Q20pB1000pB1125O2pB1128pB1127pB1127f0Q1qQ1lQ1pQ10Q10Q10Q10Q18Q2=Q28Q1yQ29Q1\O1fDfCfBfAf@Q2:fUO1Q2;fUO1O9Q21Q2<Q10Q21Q1rQ10Q21Q1qQ10f3f2O4f1O4f0O4O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\fVO2S2DQ1\O2Q1xQ2DQ1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\fWO2S2EQ1\O2Q1xQ2EQ1\O2O2O3Q20pB1000pB1125O2pB1128pB1127pB1127pB1127f0Q1pQ1lQ1oQ1nQ10Q10Q10Q10Q18Q2=Q28Q1yQ29Q1\O1fHfGfFfEfDQ2:fYO1Q2;fYO1O9Q21Q2<Q10Q21Q1rQ10Q21Q1qQ10Q21Q1pQ10f4f3O4f2O4f1O4f0O4O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\fZO2S2FQ1\O2Q1xQ2FQ1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\f[O2S2GQ1\O2Q1xQ2GQ1\O2O2O3Q20pB1000pB1125O2pB1128pB1127pB1127pB1127pB1127f0Q1oQ1lQ1mQ1nQ1nQ10Q10Q10Q10Q18Q2=Q28Q1yQ29Q1\O1fLfKfJfIfHQ2:f]O1Q2;f]O1O9Q21Q2<Q10Q21Q1rQ10Q21Q1qQ10Q21Q1pQ10Q21Q1oQ1nf5f4O4f3O4f2O4f1O4f0O4O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\f^O2S2HQ1\O2Q1xQ2HQ1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\f_O2S2IQ1\O2Q1xQ2IQ1\O2O2O3Q20pB1000pB1125O2pB1128pB1127pB1127pB1127pB1127pB1127f0Q1mQ1nQ1nQ10Q10Q10Q10Q18Q2=Q28Q1yQ29Q1\O1fOfNfMfLfKQ2:f`O1Q2;f`O1O9Q21Q2<Q10Q21Q1rQ10Q21Q1qQ10Q21Q1pQ10Q21Q1oQ1nQ21Q1mQ1nf6f5O4f4O4f3O4f2O4f1O4f0O4O3g00hPQ1\fafPfOfNfMfLf7f6f5f4f3f2f1p-0Q10Q19Q1:O1Q1;Q1:O1g00j0S2JQ10f1O2S2KQ1=Q10O1g00jNS2LQ1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1GQ1Hg00k2S2MQ10Q15O2S2NO4Q1LO7g00kUS2OQ1?Q10O1Q1@Q1AQ1AQ1Bf3O6S2PO7g00l9S2QQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1EQ10Q12O2S2RQ1HQ2NO4Q1LO7O8Q1RQ1VpB2121pB2122pB2123i294__x1pB0129i2:4__p1pB012:p-0Q10Q1WQ1XQ1Ff0O2f1O2Q1XQ12f1O2pB1000pB1129pB112:f0Q1^Q1[Q1\O1f`O3pB2124p-0Q10Q10Q19Q1:O1Q1;Q1:O1g00l[Q10Q2JQ10f2O2f1Q1<Q10O1O4Q1=Q10O1Q2LQ1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ2OQ1?Q10O1Q1@Q1AQ1AQ1Bf4O6Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q2NQ1HQ2MQ10Q1IQ15O1O2O4Q1LO7S2SO7Q2QQ1AO1Q2SO8Q1RQ1VpB2121pB2122pB2123pB0129i2;4__x2pB012;pB012:p-0Q10Q10Q1Wf2Q1Xf0f1O2O2Q1Xf1f2O2pB1000pB1129pB112;pB112:f0Q1]Q1ZQ1[Q1\O1f`O4pB2124fKf0OBQ1WQ1XQ13Q1IQ15O1O1S2Tf4O2Q1Xf4Q1ZO2O2g00m9S2UQ1cg00nVS2VO1g0105S2Wf8g011QS2XQ1cQ2VO1f8f6f7f5g0131S2Yf5Q2TO2O6f6f5Q2VQ1[Q1\O1O6O2g013NS2Zg0140S2[O1Q1SQ2ZQ2[O1f0O2Q18Q2ZQ2[O1Q2UQ1cQ2VO1Q2Wf9Q2XQ1cQ2VO1f9f7f8f6Q2Yf6Q2TO2O6f7f6Q2VQ1[Q1\O1O6O2f0O3Q2ZQ2[Q18Q2ZQ2[O1Q2UQ1cQ2VO1Q2Wf;Q2XQ1cQ2VO1f;f9f:f8Q2Yf8Q2TO2O6f9f8Q2VQ1[Q1\O1O6S2\O2f0O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\ffO2S2]Q1\O2Q1xQ2]Q1\O2O2S2^Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\fgO2S2_Q1\O2Q1xQ2_Q1\O2O2O3Q20pB1000pB1125O2i2<5ElooppB112<f1Q2[Q18Q2ZQ2[O1Q2UQ1cQ2VO1Q2Wf<Q2XQ1cQ2VO1f<f:f;f9Q2Yf9Q2TO2O6f:f9Q2VQ1[Q1\O1O6O2g015LQ2[f0O2O3p-0Q10g015nQ1:g016Ng017:Q10g017cQ10g018LQ10Q13Q1MO1S2`O2g0195S2aQ10Q1dQ1eO1O2O3Q2aQ10Q1eO2O3g019^O2Q19Q1:O1O3Q1;Q1:O1Q2KQ1=Q10O1Q2LQ1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ2PQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q2NQ1HQ1QO4Q1LO7O7S2bQ2QQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10g01:JQ10Q1EQ10Q2`O2g01:mQ10Q2NQ1_O3S2cO3g01;PQ1EQ10Q13Q1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1IQ1NO1O1O1O1O1O1O1O1O1O1O1O1O1S2dO2O4Q1LO7O8Q1RQ1VpB2121pB2122pB2123pB0129pB012:p-0Q10Q1Wf1Q1Xf0Q1PO2O2S2eQ11g01<7S2fQ2`g01<TS2gf1Q13Q15O1O2S2hO2Q2dO2pB1000pB1129pB112:f0Q1XQ2Tf;O2f;f6O3pB2124Q11Q2fQ2`Q2gf:Q13Q15O1O2O2g01=1Q2TQ1aQ1\O1O2O2g01=NQ1\fhfWfVfUfTfSf>f=f<f;f:f9f8f2fffef0fgfRf7f1OFQ1WQ18Q10Q1xQ1vQ1\fhO2S2iQ1\O2f:O3Q1WQ18Q1sQ1tQ1uQ1hQ2iQ1\O2f:O2S2jQ1cQ1aQ1\O1O1S2kO2g01>mQ1fQ2kO2S2lO3Q1WQ1sQ1|Q1sf0Q1uQ1hQ1vQ1\fiO2S2mQ1\O2f;O2S2nO3Q1~f1Q2kO2S2opB1000pB1125Q18Q1sg01?MS2pQ1sQ2jO2Q1cg01?mS2qf:Q13Q15O1O2O1O3O2O2O2Q1WQ18Q10Q1xQ2mQ1\O2f;O3Q1WQ18Q1sQ1tQ2nQ2kO2Q2lO3Q1WQ1sQ1|Q1sf0Q1uQ1hQ1vQ1\fjO2S2rQ1\O2S2sf<O2O3Q2opB1000pB1125Q18Q1sQ2pQ1sQ2nO2Q1cQ2qf;Q13Q15O1O2O1O3O2O2Q1WQ18Q1sQ1tQ1uQ2sQ1xQ2rQ1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\fkO2S2tQ1\O2Q1xQ2tQ1\O2S2uO2O3Q20pB1000pB1125O2f0Q18Q10Q2uf=O3Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\flO2Q1\O2f>O2S2vQ2kO2Q2lO3Q1WQ1sQ1|Q1sf0Q1uQ1hQ1vQ1\fmO2Q1\O2f?O2S2wO3Q2opB1000pB1125Q18Q1sQ2pQ1sQ2vO2Q1cQ2qf>Q13Q15O1O2O1O3O2O2Q1WQ18Q1sQ1tQ2wQ2kO2Q2lO3Q1WQ1sQ1|Q1sf0Q1uQ1hQ1vQ1\fnO2S2xQ1\O2S2yf@O2O3Q2opB1000pB1125Q18Q1sQ2pQ1sQ2wO2Q1cQ2qf?Q13Q15O1O2O1O3O2Q1WQ18Q1sQ1tQ1uQ2yQ1xQ2xQ1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\foO2S2zQ1\O2S2{Q1xQ2zQ1\O2O2O3Q20pB1000pB1125O2f0Q18Q1sQ1tQ1uQ2{fAO2Q2kO2Q2lO3Q1WQ1sQ1|Q1sf0Q1uQ1hQ1vQ1\fqO2Q1\O2fCO2S2|O3Q2opB1000pB1125Q18Q1sQ2pQ1sQ1uQ1hQ1vQ1\fpO2Q1\O2fBO2O2Q1cQ2qfBQ13Q15O1O2O1O3O2Q1WQ1sQ1|Q1sf0Q1uQ1hQ1vQ1\frO2S2}Q1\O2S2~fDO2O3Q2opB1000pB1125Q18Q1sQ2pQ1sQ2|O2Q1cQ2qfCQ13Q15O1O2O1O3Q1WQ18Q1sQ1tQ1uQ2~Q1xQ2}Q1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\fsO2S30Q1\O2Q1xQ30Q1\O2O2O3Q20pB1000pB1125O2f0Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\ftO2Q1\O2fFO2S31O3Q2opB1000pB1125Q18Q1sQ2pQ1sQ31O2Q1cQ2qfFQ13Q15O1O2O1O3g01@JS32Q10fGQ10Q1WQ18Q1sQ1tQ1uQ1hQ1vQ1\fvO2Q1\O2S33f0O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ1hQ1vQ1\fwO2Q1\O2f1O2O3Q20pB1000pB1125O2pB0127g01@hQ18Q1sQ1tQ1uQ1hQ1vQ1\fuO2S34Q1\O2fGO2Q1zO2Q1{O3Q1sQ1|Q1sf0Q1uQ33fHO2O3Q20pB1000pB1125f5f1O4Q1xQ34Q1\O2f9O6i2=2_HpB012=i2>3HubpB012>f1f0O2n2001000010121000000i2?1HpB012?i2@3HkrpB012@f1f0O2n2001000010121000000pB012?i2A3EmcpB012Af1f0O2n2011000010121000000i2B1apB212Bi2C2HKpB212CpB012<i2D3stfpB012Df0O1Q18Q2ZQ2[O1Q2UQ1cQ2VO1Q2Wf:Q2XQ1cQ2VO1f:f8f9f7Q2Yf7Q2TO2O6f8f7Q2VQ1[Q1\O1O6O2Q2QQ2[O1O3g01ACQ1WQ18Q1sQ1tQ1uQ1hQ1vQ1\feO2S35Q1\O2Q1xQ35Q1\O2O2Q1zO2Q1{O3Q1sQ1|Q1sf0Q2^O3Q20pB1000pB1125O2g01AbQ1cQ2VO1Q2\p-0Q10Q19Q1:O1Q1;Q1:O1Q2KQ1=Q10O1Q2LQ1?Q10O1Q1@Q1AQ1AQ1BQ1>Q1?Q10O1Q1@Q1AQ1AQ1BQ1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q1EQ10Q2TO2Q1HQ2NO4Q1LO7S36Q2PO7Q2QQ1AO1Q36O8Q1RQ1VpB2121pB2122pB2123pB0129pB012:p-0Q10Q1WQ1XQ2Tf0O2f1O2Q1XQ2Tf1O2pB1000pB1129pB112:f0Q1Xf9Q1ZO2f9f4O3pB2124Q1XQ2Tg01CKQ2\O1S37O2eQ32Q10Q2VQ10Q1XQ2gf9Q13Q15O1O2f0O2pB0127p-0Q10Q19Q1:O1Q1;Q1:O1Q2KQ1=Q10O1Q2LQ1?Q10O1Q1@Q1AQ1AQ1BQ2bQ2QQ1AO1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q2cQ1HQ1EQ10Q13Q14Q1OO1O1S38O2S39O4Q1LO7O8Q1RQ1VpB2121pB2122pB2123pB0129pB012:p-0Q10Q2eQ1XQ2hQ38O2pB1000pB1129pB112:f0Q1XQ2Tf9O2f9f4O3pB2124Q1XQ2gf8Q13Q15O1O2Q2VO2eg01DgQ1cQ2VO1O1S3:g01EGQ2VQ19Q1:O1Q1;Q1:O1Q1<Q10O1Q1=Q10O1Q1CQ1?Q10O1Q1@Q1AQ1AQ1BQ1DQ10Q2RQ1HQ39O4Q1LO7Q1RQ1VpB2121pB2122pB2123Q1XQ12Q38O2f0pB2124Q1XQ12Q2VO2eO2O6Q1XQ2gQ37Q13Q15O1O2Q3:O2ef0O5O2pB012<i2E1on10112E01021112001f0O1pB212<pB212Ei2F3HszpB212FpB0128i2G3sl1pB012Gi2H3ol1pB012Hi2I5maxc1pB012Ii2J5hlen1pB012Ji2K4dep1pB012Ki2L3hp1pB012Li2M2t1pB012Mf1f0O2i2N1pi2O1tn200112N01012112O127pB012Nf1f0O2n200112N01012112N127pB012Nf1f0O2n200112N01012112N127pB012Nf1f0O2n200112N01012112N127pB012Nf1f0O2n200112N01012112N127pB012Nf1f0O2n200112N01012112N127f0O1pB2128pB212NpB0126i2P5maxc0pB012Pi2Q5hlen0pB012Qi2R4dep0pB012Ri2S3hp0pB012Si2T2t0pB012Tf1f0O2n200112N01012112O127pB012Nf1f0O2n200112N01012112N127pB012Nf1f0O2n200112N01012112N127pB012Nf1f0O2n200112N01012112N127f0O1pB2126pB212Ni2U2HMpB212Ui2V4HelLpB212Vi2W4HblcpB012Wi2X1spB012Xo").
Qed.

(** ** TK_BL: the parked route bounds the heap by the SMALL alphabet
    (mirrors [BtClPack.bl_cl_pack]'s opening), which is what makes the
    overflow premise true at [2^7].  The dead tail rides along for the
    19-vector extension. *)

Lemma kraft_BL : forall s,
  (forall b, b < 0 \/ 15 < b -> ts_blcount s b = 0) ->
  (kraft_sum (SendGo.tree_lens (ts_trees (build_tree TK_BL s) TK_BL)
       (ts_maxcode (build_tree TK_BL s) TK_BL)) 7
   = 128)%nat
  /\ (forall len,
        In len (SendGo.tree_lens (ts_trees (build_tree TK_BL s) TK_BL)
                  (ts_maxcode (build_tree TK_BL s) TK_BL)) ->
        (len <= 7)%nat)
  /\ -1 <= ts_maxcode (build_tree TK_BL s) TK_BL <= 18
  /\ (forall i, ts_maxcode (build_tree TK_BL s) TK_BL < i <= 18 ->
      t_len (ts_trees (build_tree TK_BL s) TK_BL) i = 0).
Proof.
  intros s Hblc.
  assert (Hel : sd_elems TK_BL = 19) by reflexivity.
  assert (Hml : sd_max_length TK_BL = 7) by reflexivity.
  destruct (bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems TK_BL)
              (ts_trees s TK_BL) (ts_heap s) (ts_depth s) 0 (-1))
    as [[[[t0 hp0] dep0] hlen0] maxc0] eqn:E0.
  destruct (bt_force2 3%nat (sd_stree TK_BL) t0 hp0 dep0 hlen0 maxc0
              (ts_optlen s) (ts_statlen s))
    as [[[[[[t1 hp1] dep1] hlen1] maxc1] ol1] sl1] eqn:E2.
  destruct (bt_loop (Z.to_nat HEAP_SIZE)
              {| b_tree := t1;
                 b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1
                             (hlen1 / 2);
                 b_dep := dep1; b_hlen := hlen1; b_hmax := HEAP_SIZE;
                 b_node := sd_elems TK_BL |}) as [stf|] eqn:Eloop.
  2:{ exfalso.
      pose proof (bt_sized TK_BL s t0 hp0 dep0 hlen0 maxc0
                    t1 hp1 dep1 hlen1 maxc1 ol1 sl1
                    ltac:(rewrite Hel; lia) ltac:(rewrite Hel; unfold L_CODES; lia)
                    E0 E2) as Hsz.
      eapply (bt_loop_terminates (Z.to_nat HEAP_SIZE)); [| | exact Eloop].
      - cbn [b_hlen]. lia.
      - cbn [b_hlen].
        rewrite Z2Nat.id by (unfold HEAP_SIZE, L_CODES; lia).
        unfold HEAP_SIZE, L_CODES in *. lia. }
  destruct (build_tree_parked TK_BL s t0 hp0 dep0 hlen0 maxc0
              t1 hp1 dep1 hlen1 maxc1 ol1 sl1
              (bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1 (hlen1 / 2))
              stf ltac:(rewrite Hel; unfold L_CODES; lia)
              E0 E2 eq_refl Eloop)
    as [Hpk [Hout1 [Hsz [Hcen Hfr0]]]].
  assert (Hh19 : hlen1 <= 19).
  { pose proof (io_total _ _ _ _ _ Hout1) as Ht.
    unfold live_total in Ht.
    pose proof (wsum_ind_ub (fun s' => live_b t1 maxc1 s') 0
                  (Z.to_nat (sd_elems TK_BL))) as HB.
    cbn beta in HB.
    rewrite Hel in Ht, HB.
    change (Z.of_nat (Z.to_nat 19)) with 19 in HB. lia. }
  assert (HK : 4 * (hlen1 - 1) < 2 ^ sd_max_length TK_BL)
    by (rewrite Hml; replace (2 ^ 7) with 128 by reflexivity; lia).
  assert (Hmax : -1 <= maxc1 < 19)
    by (pose proof (io_maxc _ _ _ _ _ Hout1) as H; rewrite Hel in H; lia).
  destruct (build_tree_kraft_eq TK_BL s t0 hp0 dep0 hlen0 maxc0
              t1 hp1 dep1 hlen1 maxc1 ol1 sl1 stf
              ltac:(rewrite Hel; unfold L_CODES; lia)
              ltac:(rewrite Hml; lia)
              HK Hblc E0 E2 Eloop)
    as (Emc & Hkr & Hub & _).
  destruct (build_tree_out TK_BL s t0 hp0 dep0 hlen0 maxc0
              t1 hp1 dep1 hlen1 maxc1 ol1 sl1 stf
              ltac:(rewrite Hel; unfold L_CODES; lia)
              ltac:(rewrite Hml; lia)
              HK Hblc E0 E2 Eloop)
    as (_ & _ & _ & _ & Gdead & Ggap & _).
  rewrite Hel in Gdead, Ggap.
  rewrite Emc.
  change (Z.to_nat (sd_max_length TK_BL)) with 7%nat in Hkr, Hub.
  change (2 ^ 7)%nat with 128%nat in Hkr.
  split; [exact Hkr|].
  split; [exact Hub|].
  split; [lia|].
  intros i Hi. apply Gdead; [lia|]. apply Ggap. lia.
Qed.

Print Assumptions kraft_L.
Print Assumptions kraft_D.
Print Assumptions kraft_BL.

(* ==========================================================================
   The strict-guard discharge at the flush state: given the
   characterization statement (taken as premise) and
   the ENOUGH residue, the five facts that
   [dyn_arm_dec_blk] asks for.
   ========================================================================== *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require Import G3DynA Gap7Strict.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

(** local copy of G3DynB's [tree_lens_ext] (importing G3DynB here would
    couple the supply below the site it feeds) *)
Lemma tree_lens_ext_s : forall t t' maxc,
  (forall i, 0 <= i <= maxc -> t_len t' i = t_len t i) ->
  SendGo.tree_lens t' maxc = SendGo.tree_lens t maxc.
Proof.
  intros t t' maxc He.
  unfold SendGo.tree_lens.
  apply map_ext_in.
  intros a Ha. apply in_seq in Ha.
  rewrite He; [reflexivity|lia].
Qed.

Theorem dyn_strict_guards : forall ts0,
  build_accepts_of_kraft_STMT ->
  EnoughFits_STMT ->
  t_freq (ts_trees ts0 TK_L) END_BLOCK <> 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts0 b = 0) ->
  (forall i, 0 <= i < 19 -> t_freq (ts_trees ts0 TK_BL) i = 0) ->
  (forall i, 0 <= t_len (ts_trees ts0 TK_BL) i) ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount (build_tree TK_L ts0) b = 0) ->
  (forall i, 0 <= t_len (ts_trees (build_tree TK_L ts0) TK_L) i) ->
  (forall b, b < 0 \/ 15 < b ->
   ts_blcount (build_tree TK_D (build_tree TK_L ts0)) b = 0) ->
  (forall i, 0 <= t_len
     (ts_trees (build_tree TK_D (build_tree TK_L ts0)) TK_D) i) ->
  1 <= ts_maxcode (build_tree TK_D (build_tree TK_L ts0)) TK_D ->
  (forall b, b < 0 \/ 15 < b ->
   ts_blcount
     (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0)))) b = 0) ->
  (forall i, 0 <= t_len
     (ts_trees (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
        TK_BL) i) ->
  build_accepts_b CT_CODES
    (SendGo.tree_lens
       (ts_trees (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
          TK_BL) 18) 7 = true
  /\ build_accepts_b CT_LENS
       (SendGo.tree_lens
          (ts_trees
             (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
             TK_L)
          (ts_maxcode (build_tree TK_L ts0) TK_L)) 9 = true
  /\ build_accepts_b CT_DISTS
       (SendGo.tree_lens
          (ts_trees
             (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
             TK_D)
          (ts_maxcode (build_tree TK_D (build_tree TK_L ts0)) TK_D)) 6 = true
  /\ ts_maxcode (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
       TK_L + 1 <= 286
  /\ ts_maxcode (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
       TK_D + 1 <= 30.
Proof.
  intros ts0 HB EF Heob Hblc0 Hblf0 Hbln0 HR1L HR2L HR1D HR2D HR3D HR1B HR2B.
  set (s1L := build_tree TK_L ts0) in *.
  set (s1D := build_tree TK_D s1L) in *.
  set (s2 := snd (build_bl_tree s1D)) in *.
  (* ---- the L and D builds ---- *)
  destruct (inst_L ts0 Hblc0 Heob HR1L HR2L)
    as (LmcR & LVL & Lrng & Leob & Llive & Lcodes).
  cbv zeta in LmcR, LVL, Lrng, Leob, Llive, Lcodes.
  fold s1L in LmcR, LVL, Lrng, Leob, Llive, Lcodes.
  destruct (inst_D s1L HR1L HR1D HR2D HR3D)
    as (DmcR & DVL & Drng & Dlive & Dcodes).
  cbv zeta in DmcR, DVL, Drng, Dlive, Dcodes.
  fold s1D in DmcR, DVL, Drng, Dlive, Dcodes.
  (* frames *)
  assert (FL_D : ts_trees s1D TK_L = ts_trees s1L TK_L)
    by (apply build_tree_tree_other; unfold TK_L, TK_D; lia).
  assert (FLmc_D : ts_maxcode s1D TK_L = ts_maxcode s1L TK_L)
    by (apply build_tree_maxcode_other; unfold TK_L, TK_D; lia).
  assert (FBL_L : ts_trees s1L TK_BL = ts_trees ts0 TK_BL)
    by (apply build_tree_tree_other; unfold TK_L, TK_BL; lia).
  assert (FBL_D : ts_trees s1D TK_BL = ts_trees s1L TK_BL)
    by (apply build_tree_tree_other; unfold TK_D, TK_BL; lia).
  (* ---- the BL pipeline ---- *)
  destruct (inst_BL s1D HR1D
              ltac:(intros i Hi; rewrite FBL_D, FBL_L;
                    exact (Hblf0 i Hi))
              ltac:(intro i; rewrite FBL_D, FBL_L; apply Hbln0)
              ltac:(rewrite FLmc_D; exact LmcR)
              DmcR
              ltac:(intro i; rewrite FL_D; apply HR2L)
              HR2D
              ltac:(intros i Hi; rewrite FL_D; apply Lrng;
                    rewrite FLmc_D in Hi; exact Hi)
              ltac:(intros i Hi; apply Drng; exact Hi)
              ltac:(rewrite FL_D; exact Leob)
              HR1B HR2B)
    as (Bmbi & Bcllen & BV7 & Bfits & Btail & Bpack & BbitsL & BbitsD
        & BgL & BgD & BmL & BmD & BLnn & BLrng & BDnn & BDrng
        & BLcode & BLlen & BDcode & BDlen & Bsb & Bsn & Bbw).
  cbv zeta in Bmbi, Bcllen, BV7, Bfits, Btail, Bpack, BbitsL, BbitsD,
    BgL, BgD, BmL, BmD, BLnn, BLrng, BDnn, BDrng,
    BLcode, BLlen, BDcode, BDlen, Bsb, Bsn, Bbw.
  fold s2 in Bmbi, Bcllen, BV7, Bfits, Btail, Bpack, BbitsL, BbitsD,
    BgL, BgD, BmL, BmD, BLnn, BLrng, BDnn, BDrng,
    BLcode, BLlen, BDcode, BDlen, Bsb, Bsn, Bbw.
  (* the two maxcode caps *)
  assert (A4 : ts_maxcode s2 TK_L + 1 <= 286)
    by (rewrite BmL, FLmc_D; lia).
  assert (A5 : ts_maxcode s2 TK_D + 1 <= 30)
    by (rewrite BmD; lia).
  (* ---- A2: the L list ---- *)
  destruct (kraft_L ts0 Hblc0) as (KL & KLub).
  fold s1L in KL, KLub.
  assert (EllL : SendGo.tree_lens (ts_trees s2 TK_L) (ts_maxcode s1L TK_L)
                 = SendGo.tree_lens (ts_trees s1L TK_L)
                     (ts_maxcode s1L TK_L)).
  { apply tree_lens_ext_s.
    intros i Hi.
    rewrite BLlen by (rewrite FLmc_D; lia).
    rewrite FL_D. reflexivity. }
  assert (A2 : build_accepts_b CT_LENS
                 (SendGo.tree_lens (ts_trees s2 TK_L) (ts_maxcode s1L TK_L))
                 9 = true).
  { apply (HB CT_LENS
             (SendGo.tree_lens (ts_trees s2 TK_L) (ts_maxcode s1L TK_L)) 9).
    - right; left.
      split; [reflexivity|].
      split.
      { rewrite tree_lens_length. lia. }
      split; [reflexivity|].
      split.
      { left. rewrite EllL.
        change (2 ^ 15)%nat with 32768%nat. exact KL. }
      { intros len Hin. rewrite EllL in Hin. exact (KLub len Hin). }
    - intros c st Hpre n t.
      refine (EF CT_LENS _ 9 c st _ _ Hpre n t).
      + right; left.
        split; [reflexivity|].
        split; [rewrite tree_lens_length; lia | reflexivity].
      + (* lens_capped, from the kraft export's In-bound *)
        intros len Hin. rewrite EllL in Hin. exact (KLub len Hin). }
  (* ---- A3: the D list ---- *)
  destruct (kraft_D s1L HR1L) as (KD & KDub).
  fold s1D in KD, KDub.
  assert (EllD : SendGo.tree_lens (ts_trees s2 TK_D) (ts_maxcode s1D TK_D)
                 = SendGo.tree_lens (ts_trees s1D TK_D)
                     (ts_maxcode s1D TK_D)).
  { apply tree_lens_ext_s.
    intros i Hi.
    rewrite BDlen by lia. reflexivity. }
  assert (A3 : build_accepts_b CT_DISTS
                 (SendGo.tree_lens (ts_trees s2 TK_D) (ts_maxcode s1D TK_D))
                 6 = true).
  { apply (HB CT_DISTS
             (SendGo.tree_lens (ts_trees s2 TK_D) (ts_maxcode s1D TK_D)) 6).
    - right; right.
      split; [reflexivity|].
      split.
      { rewrite tree_lens_length. lia. }
      split; [reflexivity|].
      split.
      { left. rewrite EllD.
        change (2 ^ 15)%nat with 32768%nat. exact KD. }
      { intros len Hin. rewrite EllD in Hin. exact (KDub len Hin). }
    - intros c st Hpre n t.
      refine (EF CT_DISTS _ 6 c st _ _ Hpre n t).
      + right; right.
        split; [reflexivity|].
        split; [rewrite tree_lens_length; lia | reflexivity].
      + intros len Hin. rewrite EllD in Hin. exact (KDub len Hin). }
  (* ---- A1: the 19-slot CL list ---- *)
  (* name build_bl_tree's internal pipeline at s1D *)
  set (p1 := scan_tree (ts_trees s1D TK_L) (ts_maxcode s1D TK_L)
               (ts_trees s1D TK_BL)) in *.
  set (s1sc := set_tree TK_BL (snd p1) (set_tree TK_L (fst p1) s1D)) in *.
  set (p2 := scan_tree (ts_trees s1sc TK_D) (ts_maxcode s1sc TK_D)
               (ts_trees s1sc TK_BL)) in *.
  set (s2sc := set_tree TK_BL (snd p2) (set_tree TK_D (fst p2) s1sc)) in *.
  assert (Es3 : ts_trees s2 TK_BL
                = ts_trees (build_tree TK_BL s2sc) TK_BL).
  { unfold s2, s2sc, p2, s1sc, p1, build_bl_tree.
    cbv zeta.
    cbn [snd].
    unfold set_optlen.
    cbn [ts_trees].
    reflexivity. }
  assert (Hblsc : forall b, b < 0 \/ 15 < b -> ts_blcount s2sc b = 0).
  { intros b Hb. unfold s2sc, s1sc.
    rewrite !bc_settree. exact (HR1D b Hb). }
  destruct (kraft_BL s2sc Hblsc) as (Kbl & Kblub & Kmaxr & Kdead).
  set (bt := ts_trees (build_tree TK_BL s2sc) TK_BL) in *.
  set (mb := ts_maxcode (build_tree TK_BL s2sc) TK_BL) in *.
  assert (E19 : SendGo.tree_lens bt 18
                = SendGo.tree_lens bt mb
                  ++ map (fun i => Z.to_nat (t_len bt (Z.of_nat i)))
                       (seq (Z.to_nat (mb + 1))
                          (Z.to_nat (18 + 1) - Z.to_nat (mb + 1)))).
  { apply tree_lens_app. lia. }
  assert (Htail0 : forall x,
            In x (map (fun i => Z.to_nat (t_len bt (Z.of_nat i)))
                    (seq (Z.to_nat (mb + 1))
                       (Z.to_nat (18 + 1) - Z.to_nat (mb + 1)))) ->
            x = 0%nat).
  { intros x Hx.
    apply in_map_iff in Hx.
    destruct Hx as (i & <- & Hi).
    apply in_seq in Hi.
    rewrite Kdead; [reflexivity|].
    split; [lia|].
    destruct Hi as [Hlo Hhi]. lia. }
  assert (K19 : (kraft_sum (SendGo.tree_lens bt 18) 7 = 128)%nat).
  { rewrite E19, kraft_sum_app_zeros by exact Htail0. exact Kbl. }
  assert (K19ub : forall len, In len (SendGo.tree_lens bt 18) ->
                  (len <= 7)%nat).
  { intros len Hin.
    rewrite E19 in Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin|Hin].
    - exact (Kblub len Hin).
    - rewrite (Htail0 len Hin). lia. }
  assert (A1 : build_accepts_b CT_CODES
                 (SendGo.tree_lens (ts_trees s2 TK_BL) 18) 7 = true).
  { rewrite Es3. fold bt.
    apply (HB CT_CODES (SendGo.tree_lens bt 18) 7).
    - left.
      split; [reflexivity|].
      split.
      { rewrite tree_lens_length. lia. }
      split; [reflexivity|].
      split.
      { change (2 ^ 7)%nat with 128%nat. exact K19. }
      { exact K19ub. }
    - intros c st Hpre n t.
      refine (EF CT_CODES _ 7 c st _ _ Hpre n t).
      + left.
        split; [reflexivity|].
        split; [rewrite tree_lens_length; lia | reflexivity].
      + (* lens_capped at 15, weakened from the CL bound at 7 *)
        intros len Hin.
        pose proof (K19ub len Hin). lia. }
  (* package *)
  refine (conj A1 (conj _ (conj _ (conj A4 A5)))).
  - exact A2.
  - exact A3.
Qed.

Print Assumptions dyn_strict_guards.
