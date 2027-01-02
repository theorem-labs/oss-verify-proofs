(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBuildTree1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 10 of its 103 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require BuildTreeRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefBuildTreeLib.


From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BuildTreeRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTreeLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefBuildTree1 () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8sd_elemsC46Stdlib9micromega;ZifyClasses;rew_iff_revI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses5mkappC56Stdlib6ZArith4Znat5Nat2Z8inj_succC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr04K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic6eq_indI47Corelib4Init9Datatypes4prod00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees@build_tree_loop1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel6bt_updC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5wrap8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C47Corelib4Init5Logic6eq_symC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState4FreqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees9depth_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees8heap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7set_LenK47Corelib4Init9Datatypes4prod01C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel<bt_depth_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel;bt_heap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel;bt_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel7bt_FreqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel?bt_set_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel:bt_set_LenC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefBuildTree14Walk5Loop12L1".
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






Lemma tsize_elems : tsize t = 2 * E + 1.
Proof. destruct t; reflexivity. Qed.
Lemma elems_range : 19 <= E <= 286.
Proof. destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; lia. Qed.
Lemma dsc_off_val : 2904 <= dsc_off t <= 2952.
Proof. destruct t; cbn; lia. Qed.
Lemma SDA_range : 192320 <= SDA t <= 192384.
Proof. destruct t; cbn; unfold A_static_l_desc, A_static_d_desc, A_static_bl_desc; lia. Qed.
Lemma STP_range : 0 <= STP t < 2 ^ 32.
Proof. destruct t; cbn; unfold A_static_ltree, A_static_dtree; lia. Qed.









Definition stree_dl : arr := match t with TL => static_ltree_dl | TD => static_dtree_dl | TB => arr_make 1 0 end.

Definition stF (FC DL HP DP BC : arr) (f : nat) (x : Z) : Z :=
  match f with
  | 0%nat => pb FC x | 1%nat => pb DL x | 2%nat => hv HP x | 3%nat => wb DP x | 4%nat => pb BC x
  | 5%nat => arr_get (sd_extra_bits t) x mod 2 ^ 32 | _ => pb stree_dl x
  end.

Definition FB : list (nat * Z) :=
  [(0%nat, 65536); (1%nat, 65536); (2%nat, 573); (3%nat, 256); (4%nat, 65536); (5%nat, 2 ^ 32); (6%nat, 65536)].

Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300);
   (36%nat, 600); (37%nat, 600); (38%nat, 600); (39%nat, 600); (40%nat, 600); (41%nat, 600);
   (42%nat, 65536); (43%nat, 65536); (44%nat, 65536); (45%nat, 65536);
   (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 63); (49%nat, 2 ^ 63); (50%nat, 2 ^ 63); (51%nat, 3000)].

Local Ltac nf := cbn [stF].


Definition X0 : deflate_state :=
  U (tree_fc ds t) (tree_dl ds t) (ds_heap ds) 0 573 (ds_depth ds) (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t).





Section Loop1.

Variable FC : arr.
Variable BC : arr.
Variable HM : Z.
Variable OL : Z.
Variable SL : Z.
Variable MC : Z.
Local Notation V DL HP HL DP := (U FC DL HP HL HM DP BC OL SL MC).


Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.

Definition L1 (X : deflate_state) (n mc : Z) : deflate_state * Z :=
  build_tree_loop1 (Z.to_nat (E - n)) X t E n mc.

Lemma L1_step : forall DL HP HL DP n mc, 0 <= n < E ->
  L1 (V DL HP HL DP) n mc =
    if negb (arr_get FC n =? 0)
    then L1 (V DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0))) (n + 1) n
    else L1 (V (arr_set DL n (wrap16 0)) HP HL DP) (n + 1) mc.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefBuildTree1 ()) [] "p%1p%2p'2g0000S10Q10g001BS11Q10Q11Q11g001`S12g002;S13g002WS14f1O2g0035S15f1g003QS16p,1tO1O2O2g004ng005YS17g0063S18g006RS19g0071S1:g007QS1;Q16p,1tO1g007nS1<f2g008KS1=g008iS1>O1O2S1?O2S1@O1S1AO1S1BQ1:Q1;Q16p,1tO1f2O2S1CO1S1DO3S1EQ17Q11Q1<g009NS1FQ14Q1@O2S1GQ1=Q1>O1O2S1HQ1FQ14Q1CO2S1IO3g009kQ18Q11Q17Q18O1g00:PS1JQ17Q11O1Q18Q18g00;0Q17Q11Q1Jf1O1Q1Jf0O1O3Q17Q18f1f0O3g00;Mf1f0O2O3i201ypB0120i211xpB0121Q1BQ1Hg00<0S1KQ18Q18Q11Q11Q19Q1JQ1JQ11Q1<f0Q1=Q1>O1O2S1LpB0121g00<UQ1AQ1GQ1KQ11Q18Q11Q11Q1:Q11f0pB0121Q1JQ11Q1FQ14f0O2pB0121S1Mg00=9S1NQ1@Q1@g00=fS1OQ11Q1@O2O<O<Q1DQ1IQ1KQ11Q18Q11Q11Q1:Q11f0pB0121Q1JQ1MQ1NQ1CQ1CQ1OQ11Q1CO2O<O<g00>@S1PQ14Q1CO2g00>bS1QQ12Q15Q14Q1CO2Q17Q11Q1IQ1CO3O2Q12Q13Q1CQ14O2Q17Q11Q1IQ14O3O2O2Q1FQ14Q1;Q16p,1tO1f3O2S1RO2Q11Q1PQ14Q1;Q16p,1tO1Q1<f4Q1=Q1>O1O2S1SO2S1TO2Q1QQ12Q15Q14Q1TO2Q17Q11Q1FQ14Q1TO2S1UQ1TO3O2Q12Q13Q1TQ14O2Q17Q11Q1UQ14O3O2O2Q1FQ14Q1;Q16p,1tO1Q1<f5Q1=Q1>O1O2S1VO2S1WO2Q11p-0p-0p-0Q11Q11Q11Q11g00?<S1Xg00?\S1Yg00@HS1Zg00A4S1[Q11g00A]S1\Q11Q19Q19Q19Q19Q19g00BFS1]O1O1S1^O1O1S1_O1O2Q1[Q11g00BeS1`Q11g00CNQ11g00CoQ1>O1O2S1aQ1\Q11Q1_O2S1bO3Q1[Q11Q1\Q11Q1^O2S1cQ1\Q11Q1]O2S1dO3O3S1eO3g00DMS1fO2Q1XQ1YQ1ZQ1[Q11Q1bQ1[Q11Q1\Q11Q19Q1]O1O2Q1[Q11Q1`Q11Q1aQ1cO3Q1dO3S1gO3O3Q1fO2Q1XQ1YQ1ZQ1[Q11Q1bQ1gO3Q1fO2Q1XQ1YQ1ZQ1eQ1fO2g00E9S1hQ1YO1O3O3O3O3g00EYS1iQ1YO1g00F9S1jQ11Q1jQ11g00FWS1kQ11O1f2g00G5S1lQ11f4O2O4f1Q1jQ11Q1lQ11f3O2f4Q1kQ11O1O4O4g00GSS1mQ11O1g00H1S1ng00HUS1oQ11O1g00I@S1pg00I_S1qQ1qg00J?S1rg00J_S1sQ1oQ11O1Q1pQ1qQ1qQ1rg00KCS1tQ1oQ11O1Q1pQ1qQ1qQ1rg00KgS1uQ1oQ11O1Q1pQ1qQ1qQ1rf6O6g00LKS1vQ1oQ11O1Q1pQ1qQ1qQ1rg00LoS1wQ11g00MZS1xQ11Q1>O2S1yg00N=S1zg00NdS1{Q11Q1xQ11g00OGS1|g00OlS1}Q1>O1O1O2S1~g00PQS20Q11Q1xQ11Q1}Q1|Q1>O1O1O2S21g00Q4S22Q11Q1=Q1>O1O2S23O3O3S24O4g00QWS25O7O7Q1tQ1oQ11O1Q1pQ1qQ1qQ1rQ1vQ1oQ11O1Q1pQ1qQ1qQ1rQ1wQ11Q24g00R7S26Q22Q11Q14O2S27O4Q25O7Q1vQ1oQ11O1Q1pQ1qQ1qQ1rQ1wQ11Q1yQ1zQ27O4Q25O7O7O7g00R^S28Q1qO1Q1nQ1oQ11O1Q1pQ1qQ1qQ1rQ1sQ1oQ11O1Q1pQ1qQ1qQ1rQ1tQ1oQ11O1Q1pQ1qQ1qQ1rQ1vQ1oQ11O1Q1pQ1qQ1qQ1rQ1wQ11Q27g00S@S29Q1{Q11Q1~Q21O3S2:O4Q25O7Q1vQ1oQ11O1Q1pQ1qQ1qQ1rQ1wQ11Q1xQ11Q1|Q1>O1O2S2;Q1zQ2:O4Q25O7O7Q1tQ1oQ11O1Q1pQ1qQ1qQ1rQ1vQ1oQ11O1Q1pQ1qQ1qQ1rQ1wQ11Q2:Q26Q27O4Q25O7Q1uQ1oQ11O1Q1pQ1qQ1qQ1rf7O6O7O7Q28Q1qO1Q1nQ1oQ11O1Q1pQ1qQ1qQ1rQ1tQ1oQ11O1Q1pQ1qQ1qQ1rQ1uQ1oQ11O1Q1pQ1qQ1qQ1rf8O6Q1vQ1oQ11O1Q1pQ1qQ1qQ1rQ1wQ11Q21Q29Q1~O4Q25O7O7Q28Q1qO1Q1vQ1oQ11O1Q1pQ1qQ1qQ1rQ1wQ11Q20Q11Q1yQ23O3Q1zQ2;O4Q25O7O8O8O8g00SgQ1oQ11O1Q1rO2S2<g00TIf0f2Q1Og00U;S2=g00U[S2>O2Q17Q2=g00V;f0f2O2Q2>O3dg00VgQ11Q14f1O3O4S2?i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__x2pB0126i274__x3pB0127i284__x4pB0128i294__p1pB0129i2:4__p2pB012:i2;4__p3pB012;p-0p-0p-0Q11Q11Q11Q11Q1QQ12f4Q17Q11f0Q1;f3Q1?O2S2@O3O2Q12Q13Q2@Q14O2Q17Q11f0Q14O3O2O2Q1QQ12Q15Q14Q1;f4f3O2S2AO2Q17Q11f2Q2AO3O2Q12Q13Q2AQ14O2f6O2O2Q12f8Q15f4f5O2O2Q17Q11Q1<f3Q1=Q1>O1O2S2Bf4O3pB1000pB1000pB1000pB1125pB1126pB1127pB1128pB1129pB112:pB112;f0Q13Q14f7O2Q17Q11f3Q14O3Q15Q14Q1;Q16p,1tO1Q1<f7Q1=Q1>O1O2S2CO2O2Q16p,1tO1f7f3f1f2f4f5O:i2<7__arithpB212<i2=2z1pB212=i2>2H1pB212>i2?2z0pB212?i2@2H0pB212@O4Q1Eg00WFS2DQ18Q19Q1:Q1;Q16p,1tO1Q2BO2O1S2EO1S2FQ18Q17g00Wbg00XBS2GQ11O2S2Hg00YfS2If0g00[DS2Jp,2dsp,1tp,2FCf8f7f6p,2HMf5p,2BCp,2OLp,2SLp,2MCO<S2Kp,1tQ16p,1tO1f4f3O6Q2=Q2Hg00\aS2Lg00]?S2Mg00]\S2NQ11p,2FCf4O3S2OQ14O2O1Q2IQ1:Q1TO1S2PQ2Jp,2dsp,1tp,2FCf8g00_2S2QQ11f7Q1<f6Q1=Q1>O1O2S2Rf4O4S2SQ2Rp,2HMQ2QQ11f5f4g00`HS2TQ14O1O4p,2BCp,2OLp,2SLp,2MCO<S2Up,1tQ16p,1tO1Q1Sf4O6Q2IQ2PQ2Jp,2dsp,1tp,2FCQ2QQ11f8f4g00a\S2VQ14O1O4f7f6p,2HMf5p,2BCp,2OLp,2SLp,2MCO<S2Wp,1tQ16p,1tO1Q1Sf3O6n0100000020000S2XO3i2A1npB012Ag00c1Q2=g00cMS2Yf3Q16p,1tO1O2S2ZQ2>Q11Q11Q12Q17Q2=Q2Yf1f0O2Q2>O3Q15f2f1O2S2[pB1000Q15f1f0O2Q17Q2=Q2Yf2f1O2Q2>O3pB1000S2\Q2[Q17Q2=Q2Yf3f2O2Q2>O3pB1000g00cjf1f0O2f0n2001000000120000000i2B1mpB012BpB012AQ11Q11Q2\pB112BpB112Af0f4Q16p,1tO1p-0Q11Q11Q1hQ1YO1Q1iQ1YO1Q1jQ11Q1lQ11f2O2f1Q1kQ11O1O4Q1mQ11O1Q1nQ1oQ11O1Q1pQ1qQ1qQ1rQ1tQ1oQ11O1Q1pQ1qQ1qQ1rQ1uQ1oQ11O1Q1pQ1qQ1qQ1rf4O6Q1vQ1oQ11O1Q1pQ1qQ1qQ1rQ1wQ11Q1yQ29Q2;O4Q25O7S2]O7Q28Q1qO1Q2]O8Q2<Q2?pB2122pB2123pB2124pB0125pB0126pB0129p-0Q11Q11Q12f2Q15f0f1O2O2Q15f1f2O2pB1000pB1125pB1126pB1129f0Q13Q14f5O2Q16p,1tO1f5f3O4pB212<O3i2C1HpB212CO4Q17Q2=Q2>Q2ZO3Q2DQ2=Q2>Q2=Q17Q2HQ2=Q2Hf0Q2=Q2HQ2LQ2Mg00dJS2^Q2Jp,2dsp,1tp,2FCf9f8f7p,2HMf6p,2BCp,2OLp,2SLp,2MCO<S2_p,1tf5O3Q14O2O1S2`Q2IQ1:Q1WO1S2ag00ecS2bg00g:S2cg00hPS2dQ2_Q1<g00j1S2eQ2_O1Q1=Q1>O1O2S2fO2S2gQ2eQ2gO1f5O3f5Q14O3p,1tQ16p,1tO1Q1Vf5O6S2hQ2IQ2ag00kQS2iQ2_p,1tf5Q14O4p,1tQ16p,1tO1Q1Vf4O6n0100000020100g00lmQ2GQ11Q2_f4O4n0100000020100Q2=Q2HQ2LQ2MQ2NQ11p,2FCf5O3Q14O2O1S2jQ2IQ2aQ2Jp,2dsp,1tp,2FCf9Q2QQ11f8Q2Cf5O4Q2Cp,2HMQ2QQ11f6f5Q2TQ14O1O4p,2BCp,2OLp,2SLp,2MCO<p,1tQ16p,1tO1Q1Vf5O6Q2IQ2aQ2Jp,2dsp,1tp,2FCQ2QQ11f9f5Q2VQ14O1O4f8f7p,2HMf6p,2BCp,2OLp,2SLp,2MCO<p,1tQ16p,1tO1Q1Vf4O6S2kn0100000020000S2lO3i2D1bpB012Dg00mMS2mQ2GQ2WQ2GQ17Q2HQ2=Q2HQ2`Q2hQ2IQ2af0p,1tQ16p,1tO1Q1Vf4O6n0100000020100Q2lO3i2E1dpB012EQ2mQ2GQ2Jp,2dsp,1tp,2FCf8f7Q1<Q2eQ2KO1S2nQ1=Q1>O1O2S2op,2HMf5p,2BCp,2OLp,2SLp,2MCO<Q2GQ17Q2HQ2=Q2HQ2`Q2IQ2aQ2bQ2cf0Q2ef0O1f5O3f5Q14O3p,1tQ16p,1tO1Q1Vf5O6Q2kn0100000020000Q2lO3pB012EQ2mQ11Q2OQ11Q17Q2HQ2=Q2HQ2LQ2Mf0Q14O2O1Q2IQ2aQ2bQ2cQ2Jp,2dsp,1tp,2FCf9f8Q2fp,2HMf6p,2BCp,2OLp,2SLp,2MCO<S2pQ2eQ2pO1f5O3f5Q14O3p,1tQ16p,1tO1Q1Vf5O6Q2kn0100000020100Q2lO3i2F1zpB012FQ2mQ11f6Q11Q17Q2HQ2=Q2HQ2jQ2IQ2aQ2bQ2cQ2Jp,2dsp,1tp,2FCf9f8Q1Lp,2HMf6p,2BCp,2OLp,2SLp,2MCO<S2qQ2eQ2qO1f5O3f5Q14O3p,1tQ16p,1tO1Q1Vf5O6Q2kn0100000020100Q2lO3pB012FQ2mQ11Q2RQ11Q17Q2HQ2=Q2HQ2jQ2IQ2aQ2bQ2cQ2Jp,2dsp,1tp,2FCf9f8Q2Cp,2HMf6p,2BCp,2OLp,2SLp,2MCO<f0f5O3f5Q14O3p,1tQ16p,1tO1Q1Vf5O6Q2kn0100000020000Q2lO3pB012FQ2mQ2GQ2Jp,2dsp,1tp,2FCf8Q2SQ2Rp,2HMf5p,2BCp,2OLp,2SLp,2MCO<S2rQ2GQ17Q2HQ2=Q2HQ2jQ2IQ2aQ2bf0f5Q14O3p,1tQ16p,1tO1Q1Vf5O6Q2kn0100000020000Q2lO3pB012EQ2mQ2GQ2UQ2GQ17Q2HQ2=Q2HQ2jQ2IQ2af0p,1tQ16p,1tO1Q1Vf5O6Q2kn0100000020000Q2lO3pB012EQ1OQ2HQ2XO2Q2bQ2rf4Q14O3g00mkp,2dsp,1tp,2FCf8Q2SQ2Rp,2HMf5p,2BCp,2OLp,2SLp,2MCf4Q14O>O6Q2cQ2Jp,2dsp,1tp,2FCf8f7Q2Rp,2HMf5p,2BCp,2OLp,2SLp,2MCO<S2sQ2Rf4O3g00oNp,2dsp,1tp,2FCf8f7Q2Rp,2HMf5p,2BCp,2OLp,2SLp,2MCQ2Rf4O>O6Q2eQ2sO1g0110S2tp,2dsp,1tp,2FCf8f7Q2Rp,2HMf5p,2BCp,2OLp,2SLp,2MCO<O6Q2nQ2tp,2dsp,1tp,2FCf8f7f6p,2HMf5p,2BCp,2OLp,2SLp,2MCO<O6Q2^Q2Kp,1tf4O3g012Rp,2dsp,1tp,2FCf8f7f6p,2HMf5p,2BCp,2OLp,2SLp,2MCf4O=O6Q2dQ2KQ2oO2g0140p,2dsp,1tp,2FCf8f7f6p,2HMf5p,2BCp,2OLp,2SLp,2MCQ2oO=O6Q2iQ2Kp,1tf4Q14O4g015Vp,2dsp,1tp,2FCf8f7f6p,2HMf5p,2BCp,2OLp,2SLp,2MCf4Q14O>O6Q2Yf4Q16p,1tO1O2f0O6pB212CQ17Q2HQ2IQ2FQ2Jp,2dsp,1tp,2FCf7f6f5p,2HMf4p,2BCp,2OLp,2SLp,2MCO<p,1tQ16p,1tO1f3f2O6Q2=Q2HQ2LQ2MQ2NQ11p,2FCf3O3Q14O2O1Q2IQ2EQ2Jp,2dsp,1tp,2FCf7Q2QQ11f6Q1Vf3O4Q1Vp,2HMQ2QQ11f4f3Q2TQ14O1O4p,2BCp,2OLp,2SLp,2MCO<p,1tQ16p,1tO1Q2Bf3O6Q2IQ2EQ2Jp,2dsp,1tp,2FCQ2QQ11f7f3Q2VQ14O1O4f6f5p,2HMf4p,2BCp,2OLp,2SLp,2MCO<p,1tQ16p,1tO1Q2Bf2O6n0100000020000O3eQ1:Q1RO1f0O6pB212CQ17Q2Hg0177S2uQ2Jp,2dsp,1tp,2FCf6f5f4p,2HMf3p,2BCp,2OLp,2SLp,2MCO<f2f1O3Q2=Q2HQ2LQ2MQ2NQ11p,2FCf2O3Q14O2O1Q2uQ2Jp,2dsp,1tp,2FCf6Q2QQ11f5Q1Sf2O4Q1Sp,2HMQ2QQ11f3f2Q2TQ14O1O4p,2BCp,2OLp,2SLp,2MCO<Q1?f2O3Q2uQ2Jp,2dsp,1tp,2FCQ2QQ11f6f2Q2VQ14O1O4f5f4p,2HMf3p,2BCp,2OLp,2SLp,2MCO<Q1?f1O3n0100000020000O3ei2G2HnpB012Gi2H2mcpB012HpB012Ai2I2DPpB012Ii2J2HLpB012Ji2K2HPpB012Ki2L2DLpB012Lo").
Qed.

Lemma L1_end : forall X mc, L1 X E mc = (X, mc).
Proof. intros. unfold L1. replace (Z.to_nat (E - E)) with 0%nat by lia. reflexivity. Qed.
End Loop1.

End Walk.
