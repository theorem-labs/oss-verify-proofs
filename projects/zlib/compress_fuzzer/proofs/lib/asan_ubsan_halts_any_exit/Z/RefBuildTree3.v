(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBuildTree3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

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
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require  GenCodesModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBitsLib.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBuildTreeLib.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefPqdown_run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefGenCodes_run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBuildTree1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBuildTree2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefBuildTree3 () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState4FreqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel6bt_updC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9depth_getK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel7bt_FreqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel<bt_depth_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees7smallerC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefBuildTree34Walk6PhaseD4smalI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init9Datatypes4prod00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees8heap_getC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees?pqdownheap_loopC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees8heap_setC56Stdlib6ZArith6BinInt1Z6shiftlC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefBuildTree34Walk6PhaseD4sel3C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC56Stdlib6ZArith6BinInt1Z3mulK47Corelib7Numbers7BinNums8positive02C47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z6leb_leK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib7Numbers7BinNums1Z01C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2K46Stdlib9micromega7EnvRing5PExpr01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefBuildTree34Walk6PhaseD9smaller_WC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel;bt_heap_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel;bt_heap_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel;bt_heap_lenK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9TreeModelApqdownheap_loop_S".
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
Local Notation L2 := (RefBuildTree2.L2 t).
Local Notation slen := (RefBuildTree2.slen t).

Local Ltac nf := cbn [RefBuildTree1.stF].

Definition pqF3 (FC HP DP : arr) (f : nat) (x : Z) : Z :=
  match f with 0%nat => pb FC x | 1%nat => hv HP x | _ => wb DP x end.

Definition VB3 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 573); (36%nat, 600); (37%nat, 600); (38%nat, 600);
   (39%nat, 600); (40%nat, 2 ^ 63); (41%nat, 600); (42%nat, 3000); (43%nat, 300)].

Section PhaseD.
Variable FC : arr.
Variable DL : arr.
Variable HL : Z.
Variable HM : Z.
Variable DP : arr.
Variable BC : arr.
Variable OL : Z.
Variable SL : Z.
Variable MC : Z.
Local Notation W h := (U FC DL h HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256.
Hypothesis Hhl : 2 <= HL <= 572.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LDP : arr_len DP = 573.

Definition smal (n m : Z) : bool :=
  (arr_get FC n <? arr_get FC m) || ((arr_get FC n =? arr_get FC m) && (arr_get DP n <=? arr_get DP m)).

Lemma smaller_W : forall h n m, smaller (W h) t n m = smal n m.
Proof. ltac2:(KReplay.run1 (kr_t_RefBuildTree3 ()) [] "p%1p'2g0000g001CS10Q10g001aS11Q10g002?S12Q10p,2DPf1O3S13Q10g003VS14g0040S15g004PS16g004mS17g005JS18g006dS19p,2dsp,1tp,2FCp,2DLf3p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S1:p,1tf2O3S1;Q18Q1:p,1tf1O3S1<O2S1=g008BS1>g008`S1?Q1;Q1<O2S1@g009=S1Af0g009ZS1BQ1:f1O2O2O2O2Q16Q17Q12Q10p,2FCf2O3S1CQ12Q10p,2FCf1O3S1DO2Q1>Q1?Q1CQ1DO2Q1AQ12Q10p,2DPf2O3S1EQ13O2S1FO2O2S1GO3i201zpB0120Q11Q10Q12Q10p,2DPf0O3S1HQ10Q14Q15Q16Q1=Q1>Q1@Q1AQ1Ef0O2O2O2Q1GO3pB0120Q11Q10Q1DQ10Q14Q15Q16Q17f0Q1<O2Q1>Q1?f0Q1<O2Q1FO2O2Q1GO3pB0120Q11Q10Q12Q10p,2FCf0O3S1IQ10Q14Q15Q16Q17Q1Cf0O2Q1>Q1?Q1Cf0O2Q1FO2O2Q1GO3pB0120g00;2Q15Q16Q17Q1DQ1IO2Q1>Q1?Q1DQ1IO2Q1AQ13Q1HO2O2O2O2Q18Q19p,2dsp,1tp,2FCp,2DLf2p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S1Jp,1tf0O3g00;LS1Kp,2dsp,1tp,2FCp,2DLf2p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCf0O=O6Q18Q1Jp,1tf1O3Q1Kp,2dsp,1tp,2FCp,2DLf2p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCf1O=O6Q1BQ1Jf0O2g00<kS1Lp,2dsp,1tp,2FCp,2DLf2p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCf0O=O6Q1BQ1Jf1O2Q1Lp,2dsp,1tp,2FCp,2DLf2p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCf1O=O6Q14Q15g00>OQ1Jp,1tf1f0O4g00?ef1f0O2O3ei211mpB0121i221npB0122i231hpB0123o").
Qed.

Definition sel3 (h : arr) (j : Z) : Z :=
  if (j <? HL) && smal (arr_get h (j + 1)) (arr_get h j) then j + 1 else j.

Lemma sel3_range : forall h j, 1 <= j <= HL -> j <= sel3 h j <= HL /\ sel3 h j <= j + 1.
Proof.
  intros h j Hj. unfold sel3. destruct (Z.ltb_spec j HL); cbn [andb]; [destruct (smal _ _)|]; lia.
Qed.

Definition PQ (h : arr) : Prop := forall i, 1 <= i <= HL -> 0 <= arr_get h i < tsize t.

Local Ltac node h i V R PF PD :=
  assert (R : 0 <= arr_get h i < tsize t) by (match goal with Hr : PQ h |- _ => apply Hr; lia end);
  assert (V : hv h i = arr_get h i) by (apply hv_get; lia);
  assert (PF : pb FC (arr_get h i) = arr_get FC (arr_get h i)) by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]);
  assert (PD : wb DP (arr_get h i) = arr_get DP (arr_get h i)) by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).

Local Ltac nf3 :=
  cbn [pqF3];
  repeat match goal with H : hv ?hh ?e = arr_get ?hh ?e |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H end;
  repeat match goal with H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H end.

Local Ltac open_h3 H :=
  let H' := fresh "HR'" in pose proof H as H';
  destruct H' as ((P21 & P22 & P2 & P12 & P11 & P16 & P17 & P28 & P10 & P8) & P31 & P6 & P15 & P29 & P30).
Local Ltac open_m3 H :=
  let H' := fresh "MR'" in pose proof H as H';
  destruct H' as (((P21 & P22 & P2 & P12 & P11 & P16 & P17 & P28 & P10 & P8) & P31 & P6 & P15 & P29 & P30) & P13 & P5 & P14).

Lemma loop3_S_sel : forall f h v k j, j <= HL ->
  pqdownheap_loop (Datatypes.S f) (W h) t v k j =
    if smal v (arr_get h (sel3 h j)) then (W h, k)
    else pqdownheap_loop f (W (arr_set h k (arr_get h (sel3 h j)))) t v (sel3 h j) (sel3 h j * 2).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefBuildTree3 ()) [] "p%1p%2p'2g00ALg0000g001CS10Q10Q10g00AkS11f0p,2HLO2g001aS12g00BGg00BgS13Q10O2S14g0040S15Q14g009=S16f1g00DLS17g006dS18p,2dsp,1tp,2FCp,2DLf4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S19O1S1:O2Q15Q10g008BS1;g004mS1<f1Q1:O2g00>OS1=Q19p,1tg00EmS1>Q19g00GDS1?f1g00GaS1@g00H?S1AO1O2S1BO2S1CQ1>Q19f1O2S1DO4O2Q1Bf1n0100000020000Q10Q15Q14Q1=Q18p,2dsp,1tp,2FCp,2DLf5p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S1Ep,1tf4Q1>Q1Ef0O2S1FO4g00HdS1GQ13Q10Q1Ef3O4S1Hg00IDS1If6g00JbS1JQ1Ef3Q1FO3p,1tf4f0g00L9S1Kf0Q1@Q1AO1O2S1LO6n0100000020000i202j'pB2120Q1GQ13Q10Q19f2O4n0100000020100Q14g003VS1MQ14f0Q15Q14g00?eS1Nf4g002?S1OQ10f5g00LYS1Pf5f2O2S1QO3S1RO2Q1HQ1If6Q18p,2dsp,1tp,2FCp,2DLg00N@S1SQ10f5f3Q1RO4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tf4Q1Qg00OWS1TQ1QQ1@g00P4S1UQ1AO1O1S1VO2O6n0100000020000S1WO3i211ppB0121Q12Q10Q1OQ10f4Q1BO3Q10Q1MQ14Q15Q14Q16f2Q17Q1EO1S1XO2S1YQ15Q10Q1;Q1<f2Q1XO2S1ZQ1=Q1Ep,1tf0Q1>Q1Ef2O2O4O2Q1?f2Q1@Q1AO1O2S1[f2n0100000020000Q10Q15Q14Q1=Q18p,2dsp,1tp,2FCp,2DLf6p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S1\p,1tf5Q1>Q1\f0O2S1]O4Q1GQ13Q10Q1\f4O4S1^Q1If7Q1JQ1\f4Q1]O3p,1tf5f0Q1LO6n0100000020000S1_pB2120Q1Hn0100000020100Q1WO3i221zpB0122Q12Q10Q1OQ10f4f1O3Q10Q1MQ14Q15Q14Q1YQ15Q10Q1;Q1ZQ1=Q1Ep,1tQ1OQ10f5Q1[O3S1`f0O4O2Q1[f2n0100000020000Q10Q1_pB2120Q1Hn0100000020100Q1WO3pB0122Q12Q10p,2HLQ10Q1MQ14Q15Q14Q16f2f0O2Q15Q10Q1;Q1<f2f0O2Q1=Q1Ep,1tQ1`Q1OQ10f5f2O3S1aO4S1bO2Q1[f2n0100000020000Q10Q1_pB2120Q1Hn0100000020100Q1WO3pB0122g00PYQ15Q16f1p,2HLO2S1cg00Q5S1dQ10Q10g00QUQ1MQ15Q16f1f0O2Q1dO3Q11f2f1O2S1epB1000Q11f1f0O2Q1MQ15Q16f2f1O2Q1dO3pB1000S1fQ1eQ1MQ15Q16f3f2O2Q1dO3pB1000g00R0f1f0O2f0n2001000000120000000i231mpB0123i241npB0124Q10Q10Q1fpB1123pB1124f0f2p,2HLQ10Q10g00RPS1gg00S0S1hO1g00S\S1iQ1hO1g00T<Q10g00TZQ10f2O2f1g00U8S1jQ10O1O4g00UVS1kQ10O1g00V4g00VXS1lQ10O1g00WCS1mg00WbS1nQ1ng00XBS1og00XbS1pQ1lQ10O1Q1mQ1nQ1nQ1og00YFS1qQ10g00Z1S1rQ10Q1AO2g00ZTS1sQ1rQ10Q1UQ1AO1O2O4g00[;S1tO7S1ug00[[Q1nO1Q1uO8g00\=Q1lQ10O1Q1oO2S1vg00\_f0f2g00;2S1wQ15Q1dO2Q1MQ15g00]Qf0f2O2Q1dO3dg00^=Q10g00^\S1xf1O3O4S1yi254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128i294__x2pB0129Q10Q10Q11f0f1O2Q11f1f2O2pB1000pB1128pB1129f0p,2HLf3f2O3i2:7__arithpB212:O3i2;1HpB212;O4Q1MQ15Q1dQ1cO3g00_:Q15Q1dQ15Q1MQ14Q15Q14f0Q15Q10Q1;Q1<f3p,2HLO2S1zQ1=Q1\p,1tQ1OQ10f6Q1?f3Q1@Q1AO1O2S1{O3S1|Q1OQ10f6f3O3S1}O4O2Q1{f3n0100000020000S1~Q10Q15Q14Q1=Q18p,2dsp,1tp,2FCp,2DLf7p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S20p,1tf6Q1>Q20f0O2S21O4Q1GQ13Q10Q20f5O4S22Q1If8Q1JQ20f5Q21O3p,1tf6f0Q1LO6n0100000020000pB2120Q1^n0100000020100Q15Q14Q1Nf5Q1OQ10f6Q1Pf6f3O2S23O3S24O2Q1^Q1If7Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f6f4Q24O4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tf5Q23Q1TQ23Q1VO2O6n0100000020000S25O3i2<1bpB012<Q12Q13Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f5f3Q1>Q1EQ15Q10Q1;Q1<f2p,2HLO2S26Q1bO2Q1[f2n0100000020000S27O2S28O4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<Q13Q1MQ14Q15Q14Q1=Q1\p,1tf5Q1>Q1\Q1~O2O4Q1^Q1If7f0p,1tf5Q1~Q1KQ1~Q1@Q1AO1O2S29O6n0100000020001Q25O3i2=1dpB012=Q12Q10Q1OQ10f5Q27O3S2:Q10Q1MQ14Q15Q14Q1=Q1\p,1tf5f0O4Q1^Q1If7Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f6f4f0O4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tf5Q1~Q29O6n0100000020001Q25O3pB0122Q12Q15Q1Nf4Q2:O2Q15Q1MQ14Q15Q14f0Q1^Q1If7Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f6f4Q1OQ10f6Q1~O3O4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tf5Q1~Q29O6n0100000020001Q25O3pB012<Q12Q15Q1NQ1`Q1aO2S2;Q15Q1MQ14Q15Q14Q1Nf5Q1OQ10f6Q15Q10Q1;Q1zf0O2Q1{f3n0100000020000S2<O3S2=O2Q1^Q1If7Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f6f4Q2=O4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tf5Q2<Q1KQ2<Q1@Q1AO1O2O6n0100000020001Q25O3pB012<Q1;Q26Q2;O2S2>Q15Q15Q1MQ14Q15Q14Q1Nf6Q1OQ10f7Q15Q10f0Q1?f4Q1@Q1AO1O2S2?f4n0100000020000S2@O3S2AO2S2BQ22Q1If8Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f7f5Q2AO4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S2Cp,1tf6Q2@Q1KQ2@Q1@Q1AO1O2O6n0100000020001Q15Q14Q2BQ22Q1If8Q2Cp,1tf6Q2@Q1TQ2@Q1VO2O6n0100000020001O3f0Q1Nf5Q1|O2Q15Q15Q1MQ14Q15Q14f0Q1GQ13Q10Q18p,2dsp,1tp,2FCp,2DLf8p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<f6O4S2DQ1If9Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f8f6Q1OQ10f8Q1?f5Q1@Q1AO1O2S2EO3O4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S2Fp,1tf7Q2EQ1KQ2EQ1@Q1AO1O2O6n0100000020000Q15Q14f0Q2DQ1If9Q2Fp,1tf7Q2EQ1TQ2EQ1VO2O6S2Gn0100000020000O3f0Q1wQ14Q22O2S2HQ12Q10Q1TQ2?g00_VQ1VQ1@Q1AO1O2S2IO2Q10Q1MQ14Q1If9Q2Fp,1tf7Q2Ef0O6Q2GO3pB0122Q1wQ14Q1If8Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f7f5Q1OQ10f7Q2?O3O4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tf6Q2?Q1TQ2?Q1VO2O6O2Q1KQ2?Q1@Q1AO1O2g00`3S2JQ2?Q1@Q1AO1Q1gQ1hO1Q1iQ1hO1Q1jQ10O1Q1kQ10O1Q1pQ1lQ10O1Q1mQ1nQ1nQ1oQ1qQ10g00`\S2KQ10Q1xO2Q1sQ2KQ10Q1@Q1AO1O2O4Q1tO7Q1vQ1ypB2125pB2126pB2127Q11Q1xQ1@Q1AO1O2f0pB212:S2LO3O6n0112<01020001pB212<Q1Nf5Q1}O2Q15Q15Q1MQ14Q15Q14f0Q2DQ1If9Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f8f6Q1OQ10f8f5O3O4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S2Mp,1tf7f5Q1Kf5Q1@Q1AO1O2O6n0100000020000Q15Q14f0Q2DQ1If9Q2Mp,1tf7f5Q1Tf5Q1VO2O6S2Nn0100000020000O3f0Q2HQ12Q10Q1Tf4Q2IO2Q10Q1MQ14Q1If9Q2Mp,1tf7f5f0O6Q2NO3pB0122Q1wQ14Q1If8Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f7f5Q1OQ10f7f4O3O4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tf6f4Q1Tf4Q1VO2O6O2Q1Kf4Q1@Q1AO1O2Q2Jf4Q1@Q1AO1Q2LO3O6n0112<01020001pB212<n0112<01020101pB212<Q1MQ14Q15Q14Q1Nf4Q1OQ10f5Q15Q10Q2>Q1[f2n0100000020000S2OO3S2PO2Q1HQ1If6Q18p,2dsp,1tp,2FCp,2DLQ1SQ10f5f3Q2PO4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tf4Q2OQ1KQ2OQ1@Q1AO1O2O6n0100000020001Q1WO3eQ1bg00a?S2Qf5Q1`Q1aO3O6Q1=Q1Ep,1tf4Q2:O4Q2Qf5f4Q2:O3O6Q28g00bkS2Rp,2dsp,1tp,2FCp,2DLf5p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCQ27O=O6Q1JQ1Ef3Q28O3g00dNp,2dsp,1tp,2FCp,2DLf5p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCf3Q28O>O6Q1MQ14Q27Q10Q1_pB2120Q1WO3eQ16f2p,2HLO2f0O6pB212;Q1:g00f1p,2dsp,1tp,2FCp,2DLf4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<O6Q1DQ2Rp,2dsp,1tp,2FCp,2DLf4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCf1O=O6Q1CQ2Rp,2dsp,1tp,2FCp,2DLf4p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCQ1BO=O6Q1Ig00gTf5O1Q19p,1tf3f2f1O6g00h3f5Q19p,1tf3f2f1O6O6i2>2HjpB012>i2?1jpB012?i2@1kpB012@i2A1vpB012Ai2B1hpB012Bi2C1fpB012Co").
Qed.

Definition L3 (h : arr) (n : Z) : deflate_state := build_tree_loop3 (Z.to_nat n) (W h) t n.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
End PhaseD.

End Walk.
