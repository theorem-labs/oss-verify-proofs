(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBuildTree2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BuildTreeRod.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBitsLib.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBuildTreeLib.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBuildTree1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefBuildTree2 () := "I47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees@build_tree_loop2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel6bt_updK47Corelib4Init9Datatypes4prod01K47Corelib4Init5Logic2eq01C47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_lenI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3ltbK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9stree_hasC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>set_static_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;set_opt_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9depth_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_FreqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees8heap_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap64C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9stree_LenC47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z6ltb_geK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel;bt_heap_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_heap_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel?bt_set_heap_lenK47Corelib4Init9Datatypes3nat02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable F : franges.
Variable S : Z.
Variable p : ds_ptrs.
Variable PBL : Z.
Variable ds : deflate_state.
Variable sp : Z.
Variable (t : tree_id).
Local Notation PB := (p_pending_buf p).
Local Notation T := (S + toff t).
Local Notation E := (sd_elems t).
Local Notation SP := (sp - 192).
Local Notation U := (bt_upd ds t).
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
Local Notation stree_dl := (RefBuildTree1.stree_dl t).
Local Notation stF := (RefBuildTree1.stF t).
Local Notation X0 := (RefBuildTree1.X0 ds t).
Local Notation L1 := (RefBuildTree1.L1 t).
Local Notation tsize_elems := (RefBuildTree1.tsize_elems t).
Local Notation elems_range := (RefBuildTree1.elems_range t).
Local Notation dsc_off_val := (RefBuildTree1.dsc_off_val t).
Local Notation SDA_range := (RefBuildTree1.SDA_range t).
Local Notation STP_range := (RefBuildTree1.STP_range t).

Local Ltac nf := cbn [RefBuildTree1.stF].

Lemma stree_has_STP : stree_has t = true <-> STP t <> 0.
Proof. destruct t; cbn; unfold A_static_ltree, A_static_dtree; split; intros; try congruence; lia. Qed.

Definition slen : Z := match t with TL => 288 | TD => 30 | TB => 1 end.

Lemma stree_Len_dl : forall n, stree_Len t n = arr_get stree_dl n.
Proof. intros n. unfold RefBuildTree1.stree_dl. destruct t; cbn [stree_Len]; rewrite ?arr_get_make; reflexivity. Qed.

Lemma stree_dl_bound : forall n, 0 <= n < slen -> 0 <= arr_get stree_dl n < 16.
Proof.
  intros n _. unfold RefBuildTree1.stree_dl. destruct t.
  - pose proof (static_ltree_dl_bound n). lia.
  - pose proof (static_dtree_dl_bound n). lia.
  - rewrite arr_get_make. lia.
Qed.

Lemma slen_ge : STP t <> 0 -> 3 <= slen.
Proof. unfold slen. destruct t; cbn; intros; lia. Qed.

Section PhaseC.
Variable DL : arr.
Variable HM : Z.
Variable BC : arr.
Variable MC : Z.
Local Notation W FC HP HL DP OL SL := (U FC DL HP HL HM DP BC OL SL MC).

Definition l2node (mc : Z) : Z * Z := if mc <? 2 then (mc + 1, mc + 1) else (0, mc).

Definition L2 (X : deflate_state) (mc : Z) : deflate_state * Z := build_tree_loop2 2 X t mc.

Lemma L2_out : forall f FC HP HL DP OL SL mc, 2 <= HL ->
  build_tree_loop2 f (W FC HP HL DP OL SL) t mc = (W FC HP HL DP OL SL, mc).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefBuildTree2 ()) [] "p%1p'2g0000S10Q10g000OS11Q11g001bS12Q11Q12Q12Q12g002@S13g002\S14g003:g003_S15O1O1S16f4O2S17g004DS18g004^S19g005>S1:Q12O2S1;g006cS1<f8g008BS1=p,2dsp,1tf7p,2DLf6f5p,2HMf4p,2BCf3f2p,2MCO<S1>p,1tf1O4g009`S1?Q1:Q12Q1>f1O4S1@O3pB1000i202mcpB1120i212SLpB1121i222OLpB1122i232DPpB1123i242HLpB1124i252HPpB1125i262FCpB1126f0Q11Q11Q12Q11Q12Q12Q12Q17g00:@S1AQ1;Q1@O2i273HhlpB0127pB0120pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q11Q12Q11Q12Q12Q12Q17g00:ZS1BQ1:Q1=p,2dsp,1tf7p,2DLf6g00;8S1Cg00;US1DQ1>O1S1EQ14Q15O1O2S1Fp,2HMf4p,2BCf3f2p,2MCO<Q1:Q18Q1;g00=6S1GQ1;g00=VS1HQ1DQ1=p,2dsp,1tf8p,2DLf7f6p,2HMf5p,2BCf4f3p,2MCO<S1IO1Q16O2Q19Q12Q12Q1;Q1GQ19Q12Q12O2S1JQ1Hf2Q16O2Q1?Q12Q12Q1Cf2Q14Q15O1O2S1KQ1KO4Q1?Q12Q12g00>3S1Lf2O4n0100000020000S1MQ1<f;Q1GQ1:g00>QS1Np,1tO1g00@0S1Og00ATS1Pg00C5S1Qg00DMS1Rg00EkS1Sf2Q1Df2O1f1O3p,1tf1Q14Q15O1O4f1Q1LO3S1Tg00GBS1Ug00HXS1Vg00I5S1WQ1TO1Q14Q15O1O2O1O2S1XQ1UQ1Vg00JUS1YQ1XO1g00L8p,1tf1O2S1ZO2O1O2Q1Xn0100000020100p,1tf0O4i281xi294nodei2:8max_coden200112800012112912:Q1?Q1:Q12Q1If2O4S1[n0100000020100Q1[O3i2;1dpB012;Q1BQ12f5Q12Q18Q1;Q1GQ1;Q1Hf0Q16O2Q19Q12Q12Q1;Q1MQ1<f;Q1GQ1:Q1Np,1tO1Q1OQ1PQ1QQ1RQ1SQ1=p,2dsp,1tf:p,2DLf9Q1Kp,2HMf7p,2BCf6f5p,2MCO<S1\Q1DQ1\O1f1O3p,1tf1Q14Q15O1O4f1Q1LO3S1]Q1UQ1VQ1WQ1]O1Q14Q15O1O2O1O2S1^Q1UQ1VQ1YQ1^O1Q1ZO2O1O2Q1^n0100000020101p,1tf0O4n200112800012112912:Q1[n0100000020100Q1[O3i2<1zpB012<Q1BQ12Q1Cf5Q14Q15O1O2S1_Q12Q18Q1;Q1GQ1;Q1Hf6Q16O2S1`Q19Q12Q12Q1;Q1MQ1<f;Q1GQ1:Q1Np,1tO1Q1OQ1PQ1QQ1RQ1SQ1=p,2dsp,1tf:p,2DLf9Q1Cf8Q14Q15O1O2p,2HMf7p,2BCf6f5p,2MCO<f2f1O3p,1tf1Q14Q15O1O4f1Q1LO3S1aQ1UQ1VQ1WQ1aO1Q14Q15O1O2O1O2S1bQ1UQ1VQ1YQ1bO1Q1ZO2O1O2Q1bn0100000020101p,1tf0O4n200112800012112912:Q1[n0100000020100Q1[O3pB012<g00MWQ1GQ1Hf5Q16O2S1cg00N3S1dQ12Q12g00NSQ18Q1GQ1Hf1f0O2Q1dO3Q13f1f2O2S1epB1000Q13f0f1O2Q18Q1GQ1Hf2f1O2Q1dO3pB1000S1fQ1eQ18Q1GQ1Hf3f2O2Q1dO3pB1000g00Nnf1f0O2f0n2001000000120000000i2=1ypB012=pB0128Q12Q12Q1fpB112=pB1128f0f6Q16Q12g00ONg00OnS1gO1g00PZQ1gO1g00Q:Q12f1O2g00QXQ12O1g00R6g00RZS1hQ12O1g00SES1ig00SdS1jQ1jg00TDS1kg00TdQ1hQ12O1Q1iQ1jQ1jQ1kg00UHQ12g00V3Q12Q16O2g00VVg00W=Q12Q15O2O4g00W`O7S1lg00X@Q1jO1Q1lO8g00XbQ1hQ12O1Q1kO2g00YDf0f2Q1AQ1Gg00Z6S1mO2Q18Q1Gg00ZVf0f2O2Q1mO3dg00[BQ12Q1Lf1O3O4i2>4__ffpB212>i2?8__varmappB212?i2@5__witpB212@i2A4__x1pB012AQ12Q13Q16f0O2Q13Q16f1O2pB1000pB112Af0f7f2O2i2B7__arithpB212BO3i2C1HpB212CO4Q18Q1GQ1dQ1cO3g00[aQ1GQ1dQ1GQ18Q1;Q1GQ1;f0Q19Q12Q12Q1;Q1GQ1JQ1Hf3Q16O2Q1?Q12Q12Q1Cf3Q14Q15O1O2S1nQ1nO4Q1?Q12Q12Q1Lf3O4n0100000020000Q1<f<Q1GQ1:Q1Np,1tO1Q1OQ1PQ1QQ1RQ1SQ1=p,2dsp,1tf;p,2DLf:Q1Cf9Q14Q15O1O2S1op,2HMf8p,2BCf7f6p,2MCO<Q1of1O3p,1tf1Q14Q15O1O4f1Q1LO3S1pQ1UQ1VQ1WQ1pO1Q14Q15O1O2O1O2S1qQ1UQ1VQ1YQ1qO1Q1ZO2O1O2Q1qn0100000020101p,1tf0O4n200112800012112912:Q1?Q1:Q12Q1=p,2dsp,1tf9p,2DLf8f7p,2HMf6p,2BCf5f4p,2MCO<f3O4S1rn0100000020100Q1rO3i2D1bpB012DQ1AQ1;Q1[O2Q1`f0O6pB212CQ1DQ1=p,2dsp,1tf7p,2DLf6Q1_p,2HMf4p,2BCf3f2p,2MCO<O1g00\=S1sp,2dsp,1tf7p,2DLf6Q1_p,2HMf4p,2BCf3f2p,2MCO<O6Q1EQ1sp,2dsp,1tf7p,2DLf6f5p,2HMf4p,2BCf3f2p,2MCO<O6g00]`Q1>Q1FO2g00_Bp,2dsp,1tf7p,2DLf6f5p,2HMf4p,2BCf3f2p,2MCQ1FO=O6Q18Q1;Q1<g00`if8O1Q1>p,1tf1O4Q1@O3epB0127pB0120pB0121pB0122pB0123pB0124pB0125pB0126i2E1fpB012Ef0O1i2F1nn0112F0102001112Fi2G2f0pB012Go").
Qed.

Lemma L2_step : forall f FC HP HL DP OL SL mc, HL < 2 ->
  build_tree_loop2 (Datatypes.S f) (W FC HP HL DP OL SL) t mc =
    (let '(node, mc') := l2node mc in
     build_tree_loop2 f
       (W (arr_set FC node (wrap16 1)) (arr_set HP (HL + 1) node) (HL + 1) (arr_set DP node (wrap8 0)) (wrap64 (OL - 1))
          (if stree_has t then wrap64 (SL - stree_Len t node) else SL)) t mc').
Proof.
  intros f FC HP HL DP OL SL mc Hhl. cbn [build_tree_loop2]. autorewrite with btupd.
  replace (HL <? 2) with true by (symmetry; apply Z.ltb_lt; lia). unfold l2node.
  destruct (mc <? 2); autorewrite with btupd; destruct (stree_has t); autorewrite with btupd; reflexivity.
Qed.

Lemma stree_pb : forall n, 0 <= n < slen -> pb stree_dl n = arr_get stree_dl n.
Proof. intros n Hn. unfold pb. apply Z.mod_small. pose proof (stree_dl_bound n Hn). lia. Qed.

Lemma STP_rod : STP t <> 0 -> 191376 <= STP t /\ STP t + 2 + 4 * slen <= 194092.
Proof. unfold slen. destruct t; cbn; unfold A_static_ltree, A_static_dtree; intros; lia. Qed.

Local Ltac ceq :=
  first [ reflexivity
        | rewrite ?arr_set_set_same; reflexivity
        | nf; rewrite ?stree_pb by lia; rewrite ?wrap64_sub_l; first [reflexivity | f_equal; lia] ].
End PhaseC.

End Walk.
