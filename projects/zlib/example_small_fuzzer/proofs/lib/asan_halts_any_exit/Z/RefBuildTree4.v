(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBuildTree4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 8 of its 164 lines of code are new or changed and 629 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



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

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require BuildTreeRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefBuildTree4 () := "I47Corelib4Init9Datatypes3nat00C47Corelib4Init5Logic8eq_ind_rI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel6bt_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees8heap_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_heap_lenI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3lebK47Corelib7Numbers7BinNums8positive02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees:pqdownheapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees8heap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7set_DadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees9depth_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_FreqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_heap_maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_heap_lenC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_heap_maxC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState4FreqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees9depth_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees@build_tree_loop4C<9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefBuildTree44Walk6PhaseE4Trip4tripC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5wrap8C;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefBuildTree44Walk6PhaseE4dmaxK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib7Numbers7BinNums1Z01C47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel;bt_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModelCpqdownheap_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel;bt_heap_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7set_LenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel:bt_set_LenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel<bt_depth_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel7bt_FreqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel<bt_depth_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel;bt_set_FreqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel;bt_heap_maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel?bt_set_heap_maxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel;bt_heap_getC;9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=RefBuildTree44Walk6PhaseE7pq_flatC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel?bt_set_heap_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8SMALLESTK47Corelib4Init9Datatypes3nat02".
Module BuildTreeRod := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BuildTreeRod.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.BuildTreeRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require  GenCodesModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefBuildTreeLib.
Module RefBuildTreeLib := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTreeLib.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTreeLib.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefPqdown_run.
Module RefPqdown_run := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefPqdown_run.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefPqdown_run.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefGenCodes_run.
Module RefGenCodes_run := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefGenCodes_run.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefGenCodes_run.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefBuildTree1.
Module RefBuildTree1 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTree1.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTree1.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefBuildTree2.
Module RefBuildTree2 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTree2.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTree2.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefBuildTree3.
Module RefBuildTree3 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTree3.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefBuildTree3.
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

Definition VB4 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300); (36%nat, 600); (37%nat, 600);
   (38%nat, 600); (39%nat, 573); (40%nat, 573)].

Section PhaseE.
Variable BC : arr.
Variable OL : Z.
Variable SL : Z.
Variable MC : Z.
Local Notation W6 FC DL HP HL HM DP := (U FC DL HP HL HM DP BC OL SL MC).


Definition RNG (FC DP : arr) : Prop :=
  (forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256)
  /\ arr_len FC = tsize t /\ arr_len DP = 573.

Definition PQ4 (HP : arr) (HL : Z) : Prop := (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < tsize t) /\ arr_len HP = 573.

Local Ltac nf3 :=
  cbn [pqF3];
  repeat match goal with H : hv ?hh ?e = arr_get ?hh ?e |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H end;
  repeat match goal with H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H end.


Local Ltac nodef FC DP x R PF PD :=
  assert (PF : pb FC x = arr_get FC x)
    by (apply (pb_get FC); [intros q Hq; match goal with Hr : RNG FC DP |- _ => apply (proj1 Hr); rewrite <- (proj1 (proj2 (proj2 Hr))); exact Hq end
                         | match goal with Hr : RNG FC DP |- _ => rewrite (proj1 (proj2 (proj2 Hr))); lia end]);
  assert (PD : wb DP x = arr_get DP x)
    by (apply (wb_get DP); [intros q Hq; match goal with Hr : RNG FC DP |- _ => apply (proj1 (proj2 Hr)); rewrite <- (proj2 (proj2 (proj2 Hr))); exact Hq end
                         | match goal with Hr : RNG FC DP |- _ => rewrite (proj2 (proj2 (proj2 Hr))); lia end]).






Lemma pq_flat : forall FC DL HP HL HM DP,
  pqdownheap (W6 FC DL HP HL HM DP) t 1 = W6 FC DL (ds_heap (pqdownheap (W6 FC DL HP HL HM DP) t 1)) HL HM DP.
Proof.
  intros. rewrite (pqdownheap_shape (W6 FC DL HP HL HM DP) t 1) at 1. rewrite bt_set_heap. reflexivity.
Qed.

Lemma pq_ok_flat : forall FC DL HP HL HM DP,
  PQ4 HP HL -> 1 <= HL <= 572 -> pq_ok (tsize t) (W6 FC DL HP HL HM DP).
Proof.
  intros FC DL HP HL HM DP [HPQ LHP] Hhl i Hi. unfold heap_get. rewrite bt_heap. rewrite bt_heap_len in Hi. apply HPQ. exact Hi.
Qed.

Lemma heap_get_def : forall s i, heap_get s i = arr_get (ds_heap s) i.
Proof. reflexivity. Qed.


Lemma PQ4_after : forall FC DL HP HL HM DP,
  PQ4 HP HL -> 1 <= HL <= 572 -> PQ4 (ds_heap (pqdownheap (W6 FC DL HP HL HM DP) t 1)) HL.
Proof.
  intros FC DL HP HL HM DP HPQ Hhl. pose proof HPQ as [HPQ1 LHP]. split.
  - intros i Hi. rewrite <- heap_get_def.
    pose proof (pq_ok_pqdownheap (tsize t) (W6 FC DL HP HL HM DP) t 1 (pq_ok_flat FC DL HP HL HM DP HPQ Hhl)) as Q.
    rewrite bt_heap_len, bt_heap, LHP in Q. apply (Q ltac:(lia) ltac:(lia) i).
    rewrite pqdownheap_heap_len, bt_heap_len. exact Hi.
  - rewrite pqdownheap_len, bt_heap. exact LHP.
Qed.

Definition dmax (DP : arr) (n m : Z) : Z := if arr_get DP m <=? arr_get DP n then arr_get DP n else arr_get DP m.

Section Trip.
Variable FC : arr.
Variable DL : arr.
Variable HP : arr.
Variable HL : Z.
Variable HM : Z.
Variable DP : arr.
Variable node : Z.
Let n := arr_get HP 1.
Let HP1 := arr_set HP 1 (arr_get HP HL).
Let HP2 := ds_heap (pqdownheap (W6 FC DL HP1 (HL - 1) HM DP) t 1).
Let m_ := arr_get HP2 1.
Let FC' := arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)).
Let DL' := arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node).
Let HP3 := arr_set (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node.
Let DP' := arr_set DP node (wrap8 (dmax DP n m_ + 1)).
Definition trip : deflate_state := pqdownheap (W6 FC' DL' HP3 (HL - 1) (HM - 2) DP') t 1.

Lemma trip_flat : trip = W6 FC' DL' (ds_heap trip) (HL - 1) (HM - 2) DP'.
Proof. unfold trip. apply pq_flat. Qed.

Lemma L4_step : forall f,
  build_tree_loop4 (Datatypes.S f) (W6 FC DL HP HL HM DP) t node =
    if 2 <=? HL - 1 then build_tree_loop4 f trip t (node + 1) else trip.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefBuildTree4 ()) [] "p%1p%2p%3p%4p'2g0000g000OS10g000mS11g002QS12p,2dsp,1tp,2FCp,2DLg003nS13g005DS14p,2HPg005bS15g006@S16O1g006eS17Q12p,2dsp,1tp,2FCp,2DLp,2HPp,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S18g008;S19Q18O1S1:O2S1;O4S1<p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S1=Q11g009[S1>Q11g00:5S1?Q11g00:US1@Q15g00;2Q16O1O1S1AQ19g00;WS1Bg00<oS1Cg00>ES1DQ1Dg00?aS1Eg00A8S1FQ1Cg00BUS1GQ1CQ1GQ1Bg00D6S1Hf0g00EWS1IQ19f0O1Q15Q16O1O2O2p,1tQ15Q16O1O3S1JQ1Ig00F4S1KQ1JO1Q15Q16O1O2O2S1LQ1KQ1LO1Q17Q18Q15Q16O1O2S1MO3S1NQ1IQ1KQ1NO1Q15Q16O1O2O2S1OQ1KQ1OO1Q17Q1JQ15Q16O1O2S1PO3S1Qp,1tp,4nodeg00GTS1Rg00H1S1SQ1Qp,1tQ1MO3Q1SQ1Qp,1tQ1PO3O2O4S1Tp,4nodeQ1RQ1?Q14Q1@g00IJS1UQ1TQ1PO2S1VQ1UQ1TQ1MO2S1WO2Q1WQ1Vn0100000020101Q15Q16O1O2O3p,1tQ1Pp,4nodeO4p,1tQ1Mp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S1XO1O2g00JaS1Yf1Q1Xp,1tQ1Rp,4nodeQ15Q16O1O2S1ZO4Q1Xn0100000020101Q1?Q11Q1@Q1AQ1Ip,2HLQ15Q16O1O2S1[O2S1\Q1Yf1g00L?S1]p,1tQ1ZO4Q1]n0100000020000S1^O3i201dpB0120Q10Q11Q12p,2dsp,1tp,2FCp,2DLQ1<Q1IQ19Q1=O1Q15Q16O1O2S1_p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<Q11Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ1GQ1Bf0p,1tQ15Q16O1O3S1`Q1IQ1KQ1`O1Q15Q16O1O2O2S1aQ1KQ1aO1Q1MO3S1bQ1IQ1KQ1bO1Q15Q16O1O2O2S1cQ1KQ1cO1Q17Q1`Q15Q16O1O2S1dO3S1ep,1tp,4nodeQ1RQ1SQ1ep,1tQ1MO3Q1SQ1ep,1tQ1dO3O2O4S1fp,4nodeQ1RQ1?Q14Q1@Q1UQ1fQ1dO2S1gQ1UQ1fQ1MO2S1hO2Q1hQ1gn0100000020101Q15Q16O1O2O3p,1tQ1dp,4nodeO4p,1tQ1Mp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S1iO1O2Q1Yf1Q1ip,1tQ1ZO4Q1in0100000020101Q1^O3pB0120Q10Q14g00MjS1jQ14p,2HPQ1:O3S1kQ14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ1GQ1BQ12p,2dsp,1tp,2FCp,2DLQ13Q14p,2HPQ15Q16O1f0O4S1lQ1IQ19Q12p,2dsp,1tp,2FCp,2DLQ1lp,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<O1Q15Q16O1O2p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tQ15Q16O1O3S1mQ1IQ1KQ1mO1Q15Q16O1O2O2S1nQ1KQ1nO1Q1MO3S1oQ1IQ1KQ1oO1Q15Q16O1O2O2S1pQ1KQ1pO1Q17Q1mQ15Q16O1O2S1qO3S1rp,1tp,4nodeQ1RQ1SQ1rp,1tQ1MO3Q1SQ1rp,1tQ1qO3O2O4S1sp,4nodeQ1RQ1?Q14Q1@Q1UQ1sQ1qO2S1tQ1UQ1sQ1MO2S1uO2Q1uQ1tn0100000020101Q15Q16O1O2O3p,1tQ1qp,4nodeO4p,1tQ1Mp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S1vO1O2Q1Yf1Q1vp,1tQ1ZO4Q1vn0100000020101Q1^O3i211zpB0121Q10Q14Q1jQ14p,2HPQ15Q16O1O3S1wQ14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ1GQ1BQ12p,2dsp,1tp,2FCp,2DLQ13Q14p,2HPQ15Q16O1Q1kO4S1xQ1IQ19Q12p,2dsp,1tp,2FCp,2DLQ1xp,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<O1Q15Q16O1O2p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tQ15Q16O1O3S1yQ1IQ1KQ1yO1Q15Q16O1O2O2S1zQ1KQ1zO1f0O3S1{Q1IQ1KQ1{O1Q15Q16O1O2O2S1|Q1KQ1|O1Q17Q1yQ15Q16O1O2S1}O3S1~p,1tp,4nodeQ1RQ1SQ1~p,1tf0O3Q1SQ1~p,1tQ1}O3O2O4S20p,4nodeQ1RQ1?Q14Q1@Q1UQ20Q1}O2S21Q1UQ20f0O2S22O2Q22Q21n0100000020101Q15Q16O1O2O3p,1tQ1}p,4nodeO4p,1tf0p,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S23O1O2Q1Yf1Q23p,1tQ1ZO4Q23n0100000020101Q1^O3pB0121Q10Q14p,2HLQ14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ1GQ1BQ12p,2dsp,1tp,2FCp,2DLQ13Q14p,2HPQ15Q16O1Q1jQ14p,2HPf0O3O4S24Q1IQ19Q12p,2dsp,1tp,2FCp,2DLQ24p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<O1Q15Q16O1O2p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tQ15Q16O1O3S25Q1IQ1KQ25O1Q15Q16O1O2O2S26Q1KQ26O1Q1wO3S27Q1IQ1KQ27O1Q15Q16O1O2O2S28Q1KQ28O1Q17Q25Q15Q16O1O2S29O3S2:p,1tp,4nodeQ1RQ1SQ2:p,1tQ1wO3Q1SQ2:p,1tQ29O3O2O4S2;p,4nodeQ1RQ1?Q14Q1@Q1UQ2;Q29O2S2<Q1UQ2;Q1wO2S2=O2Q2=Q2<n0100000020101Q15Q16O1O2O3p,1tQ29p,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S2>O1O2Q1Yf1Q2>p,1tQ1ZO4Q2>n0100000020101Q1^O3pB0121Q10Q14p,2HLQ14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ1GQ1BQ12p,2dsp,1tp,2FCp,2DLQ13Q14p,2HPQ15Q16O1Q1jQ14p,2HPp,2HLO3O4S2?Q1If0Q15Q16O1O2S2@p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tQ15Q16O1O3S2AQ1IQ1KQ2AO1Q15Q16O1O2O2S2BQ1KQ2BO1Q1wO3S2CQ1IQ1KQ2CO1Q15Q16O1O2O2S2DQ1KQ2DO1Q17Q2AQ15Q16O1O2S2EO3S2Fp,1tp,4nodeQ1RQ1SQ2Fp,1tQ1wO3Q1SQ2Fp,1tQ2EO3O2O4S2Gp,4nodeQ1RQ1?Q14Q1@Q1UQ2GQ2EO2S2HQ1UQ2GQ1wO2S2IO2Q2IQ2Hn0100000020101Q15Q16O1O2O3p,1tQ2Ep,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S2JO1O2Q1Yf1Q2Jp,1tQ1ZO4Q2Jn0100000020101Q1^O3pB0121Q10Q11Q12p,2dsp,1tp,2FCp,2DLg00O@S2KQ1BQ12p,2dsp,1tp,2FCp,2DLQ2?Q1[p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tQ15Q16O1O3S2LO1Q1[p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S2MQ11Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ1Gf0Q1IQ1Kf0O1Q15Q16O1O2O2S2NQ1KQ2NO1S2OQ1wO3S2PQ1IQ1KQ2PO1Q15Q16O1O2O2S2QQ1KQ2QO1Q17f0Q15Q16O1O2S2RO3S2Sp,1tp,4nodeQ1RQ1SQ2Sp,1tQ1wO3Q1SQ2Sp,1tQ2RO3O2O4S2Tp,4nodeQ1RQ1?Q14Q1@Q1UQ2TQ2RO2S2UQ1UQ2TQ1wO2S2VO2Q2VQ2Un0100000020101Q15Q16O1O2O3p,1tQ2Rp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S2WO1O2Q1Yf1Q2Wp,1tQ1ZO4Q2Wn0100000020101Q1^O3pB0120Q10Q11Q12p,2dsp,1tp,2FCp,2DLp,3HP2Q1[Q1IQ1KQ12p,2dsp,1tp,2FCp,2DLp,3HP2Q1[p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S2XO1S2YQ15Q16O1O2S2Zp,2DPp,2BCp,2OLp,2SLp,2MCO<S2[Q11Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1Cf0Q1Kf0O1Q1wO3S2\Q1IQ1KQ2\O1Q15Q16O1O2O2S2]Q1KQ2]O1Q17Q2XQ15Q16O1O2S2^O3S2_p,1tp,4nodeQ1RQ1SQ2_p,1tQ1wO3Q1SQ2_p,1tQ2^O3O2O4S2`p,4nodeQ1RQ1?Q14Q1@Q1UQ2`Q2^O2S2aQ1UQ2`Q1wO2S2bO2Q2bQ2an0100000020101Q15Q16O1O2O3p,1tQ2^p,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S2cO1O2Q1Yf1Q2cp,1tQ1ZO4Q2cn0100000020101Q1^O3pB0120Q10Q14Q1jQ14p,3HP2Q15Q16O1O3S2dQ14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ2[Q1KQ2[O1Q1wO3S2eQ1IQ1KQ2eO1Q15Q16O1O2O2S2fQ1KQ2fO1f0O3S2gp,1tp,4nodeQ1RQ1SQ2gp,1tQ1wO3Q1SQ2gp,1tf0O3O2O4S2hp,4nodeQ1RQ1?Q14Q1@Q1UQ2hf0O2S2iQ1UQ2hQ1wO2S2jO2Q2jQ2in0100000020101Q15Q16O1O2O3p,1tf0p,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S2kO1O2Q1Yf1Q2kp,1tQ1ZO4Q2kn0100000020101Q1^O3pB0121Q10Q14p,2HMQ14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ12p,2dsp,1tp,2FCp,2DLp,3HP2Q1[Q2@p,2DPp,2BCp,2OLp,2SLp,2MCO<S2lQ1KQ2lO1Q1wO3S2mQ1IQ1KQ2mO1Q15Q16O1O2O2S2nQ1KQ2nO1Q2dO3S2op,1tp,4nodeQ1RQ1SQ2op,1tQ1wO3Q1SQ2op,1tQ2dO3O2O4S2pp,4nodeQ1RQ1?Q14Q1@Q1UQ2pQ2dO2S2qQ1UQ2pQ1wO2S2rO2Q2rQ2qn0100000020101Q15Q16O1O2O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S2sO1O2Q1Yf1Q2sp,1tQ1ZO4Q2sn0100000020101Q1^O3pB0121Q10Q14Q1Ip,2HMQ15Q16O1O2S2tQ14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ12p,2dsp,1tp,2FCp,2DLp,3HP2Q1[Q2tp,2DPp,2BCp,2OLp,2SLp,2MCO<S2uf0Q1wO3S2vQ1IQ1KQ2vO1Q15Q16O1O2O2S2wQ1KQ2wO1Q2dO3S2xp,1tp,4nodeQ1RQ1SQ2xp,1tQ1wO3Q1SQ2xp,1tQ2dO3O2O4S2yp,4nodeQ1RQ1?Q14Q1@Q1UQ2yQ2dO2S2zQ1UQ2yQ1wO2S2{O2Q2{Q2zn0100000020101Q15Q16O1O2O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S2|O1O2Q1Yf1Q2|p,1tQ1ZO4Q2|n0100000020101Q1^O3pB0121Q10Q11Q12p,2dsp,1tp,2FCp,2DLQ13Q14p,3HP2Q2tQ1wO4S2}Q1[Q2tp,2DPp,2BCp,2OLp,2SLp,2MCO<S2~Q11Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ2NQ2OQ2dO3S30p,1tp,4nodeQ1RQ1SQ30p,1tQ1wO3Q1SQ30p,1tQ2dO3O2O4S31p,4nodeQ1RQ1?Q14Q1@Q1UQ31Q2dO2S32Q1UQ31Q1wO2S33O2Q33Q32n0100000020101Q15Q16O1O2O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S34O1O2Q1Yf1Q34p,1tQ1ZO4Q34n0100000020101Q1^O3pB0120Q10Q11Q12p,2dsp,1tp,2FCp,2DLQ2}Q1[Q1IQ1KQ2~O1S35Q15Q16O1O2S36p,2DPp,2BCp,2OLp,2SLp,2MCO<Q11Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1Cf0Q1Kf0O1Q2dO3S37p,1tp,4nodeQ1RQ1SQ37p,1tQ1wO3Q1SQ37p,1tQ2dO3O2O4S38p,4nodeQ1RQ1?Q14Q1@Q1UQ38Q2dO2S39Q1UQ38Q1wO2S3:O2Q3:Q39n0100000020101Q15Q16O1O2O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3;O1O2Q1Yf1Q3;p,1tQ1ZO4Q3;n0100000020101Q1^O3pB0120Q10Q14Q2tQ14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ12p,2dsp,1tp,2FCp,2DLQ2}Q1[Q2@p,2DPp,2BCp,2OLp,2SLp,2MCO<S3<Q1KQ3<O1Q2dO3S3=p,1tp,4nodeQ1RQ1SQ3=p,1tQ1wO3Q1SQ3=p,1tQ2dO3O2O4S3>p,4nodeQ1RQ1?Q14Q1@Q1UQ3>Q2dO2S3?Q1UQ3>Q1wO2S3@O2Q3@Q3?n0100000020101Q15Q16O1O2O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3AO1O2Q1Yf1Q3Ap,1tQ1ZO4Q3An0100000020101Q1^O3pB0121Q10Q14Q1IQ2tQ15Q16O1O2S3BQ14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ12p,2dsp,1tp,2FCp,2DLQ2}Q1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCO<S3Cf0Q2dO3S3Dp,1tp,4nodeQ1RQ1SQ3Dp,1tQ1wO3Q1SQ3Dp,1tQ2dO3O2O4S3Ep,4nodeQ1RQ1?Q14Q1@Q1UQ3EQ2dO2S3FQ1UQ3EQ1wO2S3GO2Q3GQ3Fn0100000020101Q15Q16O1O2O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3HO1O2Q1Yf1Q3Hp,1tQ1ZO4Q3Hn0100000020101Q1^O3pB0121Q10Q11Q12p,2dsp,1tp,2FCp,2DLQ13Q14Q2}Q3BQ2dO4S3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCO<S3JQ11Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1Ff0p,1tp,4nodeQ1RQ1Sf0p,1tQ1wO3Q1Sf0p,1tQ2dO3O2O4S3Kp,4nodeQ1RQ1?Q14Q1@Q1UQ3KQ2dO2S3LQ1UQ3KQ1wO2S3MO2Q3MQ3Ln0100000020000Q15Q16O1O2O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3NO1O2Q1Yf1Q3Np,1tQ1ZO4Q3Nn0100000020101Q1^O3pB0120Q10Q11Q12p,2dsp,1tQ13Q14p,2FCp,4nodeg00P\S3OQ1RQ1SQ3Jp,1tQ1wO3S3PQ1SQ3Jp,1tQ2dO3S3QO2S3RO1O4S3Sp,2DLQ3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCO<S3TQ11Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1Ef0p,4nodeQ1RQ1?Q14Q1@Q1Uf0Q2dO2S3UQ1Uf0Q1wO2S3VO2Q3VQ3Un0100000020000Q15Q16O1O2O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3WO1O2Q1Yf1Q3Wp,1tQ1ZO4Q3Wn0100000020101Q1^O3pB0120Q10Q14Q1jQ14p,2DPQ2dO3S3XQ14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ3Tp,4nodeQ1RQ1?Q14Q1@f0Q1UQ3TQ1wO2S3YO2Q3Yf0n0100000020100Q15Q16O1O2O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3ZO1O2Q1Yf1Q3Zp,1tQ1ZO4Q3Zn0100000020101Q1^O3pB0121Q10Q14Q1jQ14p,2DPQ1wO3S3[Q14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ3Tp,4nodeQ1RQ1?Q14Q1@Q3Xf0O2f0Q3Xn0100000020000Q15Q16O1O2O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3\O1O2Q1Yf1Q3\p,1tQ1ZO4Q3\n0100000020101Q1^O3pB0121Q10Q14Q1jQ14p,2FCQ1wO3S3]Q14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ12p,2dsp,1tQ13Q14p,2FCp,4nodeQ3OQ1Rf0Q3QO2O1O4p,2DLQ3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCO<p,4nodeQ1RQ1?Q14Q1@Q3XQ3[O2Q3[Q3Xn0100000020000Q15Q16O1O2S3^O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3_O1O2Q1Yf1Q3_p,1tQ1ZO4Q3_n0100000020101Q1^O3pB0121Q10Q14Q1jQ14p,2FCQ2dO3S3`Q14Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ12p,2dsp,1tQ13Q14p,2FCp,4nodeQ3OQ1RQ3]f0O2O1O4p,2DLQ3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCO<p,4nodeQ3^O3p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3aO1O2Q1Yf1Q3ap,1tQ1ZO4Q3an0100000020101Q1^O3pB0121Q10Q11Q12p,2dsp,1tQ13Q14p,2FCp,4nodeQ3OQ1RQ3]Q3`O2O1O4S3bp,2DLQ3IQ1[Q3BQ13Q14p,2DPp,4nodeg00R1S3cQ3^O1O4S3dp,2BCp,2OLp,2SLp,2MCO<S3eQ11Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1Df0p,1tQ2dp,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3fO1O2Q1Yf1Q3fp,1tQ1ZO4Q3fn0100000020000Q1^O3pB0120Q10Q11Q12p,2dsp,1tQ3bQ13Q14p,2DLQ2dQ3Op,4nodeO1O4S3gQ3IQ1[Q3BQ3dp,2BCp,2OLp,2SLp,2MCO<S3hQ11Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1Df0p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3iO1O2Q1Yf1Q3ip,1tQ1ZO4Q3in0100000020000Q1^O3pB0120Q10Q11Q12p,2dsp,1tQ3bQ13Q14Q3gQ1wQ3Op,4nodeO1O4S3jQ3IQ1[Q3BQ3dp,2BCp,2OLp,2SLp,2MCO<S3kQ11Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1Cf0Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S3lO1O2Q1Yf1Q3lp,1tQ1ZO4Q3ln0100000020000Q1^O3pB0120Q10Q11Q12p,2dsp,1tQ3bQ3jQ13Q14Q3IQ15Q16O1p,4nodeO4S3mQ1[Q3BQ3dp,2BCp,2OLp,2SLp,2MCO<S3nQ11Q1>Q11Q1?Q11Q1@Q1AQ19Q1`O1O2Q1Yf1Q1`p,1tQ1ZO4Q1`n0100000020000Q1^O3pB0120Q10Q14Q19Q3nO1S3oQ14Q1>Q11Q1?Q11Q1@Q1Af0O2Q1Yf1Q1BQ3np,1tQ15Q16O1O3S3pp,1tQ1ZO4Q3pn0100000020101Q1?Q11Q1\Q1Yf1Q1BQ12p,2dsp,1tQ3bQ3jQ13Q14Q13Q14Q2}Q1Ip,2HMQ1AO2S3qQ2dO4Q15Q16O1p,4nodeO4S3rQ1[Q3qQ13Q14p,2DPp,4nodeQ3cQ1Rg00SEp,2DPQ1wQ2dO3Q15Q16O1O2O1O4p,2BCp,2OLp,2SLp,2MCO<p,1tQ15Q16O1O3S3sp,1tQ1ZO4Q3sn0100000020101O3pB0121S3tQ10Q14Q1[Q3tQ14g00Tkg00UKS3uO1g00V7Q3uO1g00VWQ14f1O2g00W5Q14O1g00WSg00X7S3vQ14O1g00Xbg00YAS3wQ3wg00YaS3xg00ZAQ14g00ZlS3yQ14g00[OQ14Q16O2S3zg00\2S3{Q14Q1AO2O3g00\UQ3yQ14Q3yQ14Q3zQ3{Q14Q15Q16O1O2S3|O3Q3|O3O4g00]<O7g00]\Q3vQ14O1Q3xO2g00^>f0f2g00_0S3}Q1?g00_JS3~O2Q1>Q1?g00_jf0f2O2Q3~O3dg00`VQ14g00a5f1O3O4i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125Q14Q1>Q14Q1If0Q1AO2Q1IQ2@Q15Q16O1O2O3pB1125f0p,2HMO1i267__arithpB2126Q1>Q14Q3qQ3BO3g00aSQ14Q3qQ14Q1>Q11Q1?Q11Q1\Q1Yf2Q1BQ12p,2dsp,1tQ3bQ3jQ13Q14Q13Q14Q2}f0Q2dO4Q15Q16O1p,4nodeO4Q1[f0Q3dp,2BCp,2OLp,2SLp,2MCO<p,1tQ15Q16O1O3S40p,1tQ1ZO4Q40n0100000020101Q1?Q11Q1\Q1Yf2Q1BQ12p,2dsp,1tQ3bQ3jQ3rQ1[Q3qQ3dp,2BCp,2OLp,2SLp,2MCO<p,1tQ15Q16O1O3S41p,1tQ1ZO4Q41n0100000020101O3pB0121Q3}Q11Q1?Q11Q1\Q1Yf1Q41p,1tQ1ZO4Q41n0100000020101O2Q3Bf0O6i271HpB2127Q1>Q11Q1?Q11Q1\Q1Yf0Q3pp,1tQ1ZO4S42Q3pn0100000020101Q1?Q11Q1\Q1Yf0Q3sp,1tQ1ZO4Q3sn0100000020101S43O3eQ3og00aoS44p,2dsp,1tQ3bQ3jQ3mQ1[Q3BQ3dp,2BCp,2OLp,2SLp,2MCO<O6Q19Q3pO1S45g00cQQ3np,1tQ15Q16O1O3O6Q1>Q11Q1?Q11Q1@Q1AQ45O2Q42Q3pn0100000020101S46Q43O3S47eQ47eQ1>Q11Q46Q1?Q11Q1\Q1Yf0Q1]p,1tQ1ZO4Q1]n0100000020000S48O3eQ1CQ3kQ15Q16O1p,4nodeO3g00e;S49p,2dsp,1tQ3bQ3jQ3IQ1[Q3BQ3dp,2BCp,2OLp,2SLp,2MCQ15Q16O1p,4nodeO>O6g00f]S4:Q3hp,1tQ1wp,4nodeO4g00h9S4;p,2dsp,1tQ3bQ3gQ3IQ1[Q3BQ3dp,2BCp,2OLp,2SLp,2MCQ1wp,4nodeO>O6Q4:Q3ep,1tQ2dp,4nodeO4Q4;p,2dsp,1tQ3bp,2DLQ3IQ1[Q3BQ3dp,2BCp,2OLp,2SLp,2MCQ2dp,4nodeO>O6Q1EQ12p,2dsp,1tQ3bp,2DLQ3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCO<p,4nodeQ3^O3g00iZp,2dsp,1tQ3bp,2DLQ3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCp,4nodeQ3^O>O6Q3Qg00k=S4<p,2dsp,1tp,2FCp,2DLQ3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCQ2dO=O6Q3PQ4<p,2dsp,1tp,2FCp,2DLQ3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCQ1wO=O6Q3Yg00l[S4=p,2dsp,1tQ3Sp,2DLQ3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCQ1wO=O6Q1UQ3TQ2dO2Q4=p,2dsp,1tQ3Sp,2DLQ3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCQ2dO=O6Q1FQ3Jp,1tp,4nodeQ3RO4g00n>p,2dsp,1tp,2FCp,2DLQ3IQ1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCp,4nodeQ3RO>O6Q1CQ3CQ3BQ2dO3Q49p,2dsp,1tp,2FCp,2DLQ2}Q1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCQ3BQ2dO>O6Q1KQ3CO1g00o`S4>p,2dsp,1tp,2FCp,2DLQ2}Q1[Q3Bp,2DPp,2BCp,2OLp,2SLp,2MCO<O6Q35Q4>p,2dsp,1tp,2FCp,2DLQ2}Q1[Q2tp,2DPp,2BCp,2OLp,2SLp,2MCO<O6Q1GQ2~Q36O2g011BS4?p,2dsp,1tp,2FCp,2DLQ2}Q1[Q2tp,2DPp,2BCp,2OLp,2SLp,2MCQ36O=O6Q1CQ2uQ2tQ1wO3Q49p,2dsp,1tp,2FCp,2DLp,3HP2Q1[Q2tp,2DPp,2BCp,2OLp,2SLp,2MCQ2tQ1wO>O6Q1KQ2uO1Q4>p,2dsp,1tp,2FCp,2DLp,3HP2Q1[Q2tp,2DPp,2BCp,2OLp,2SLp,2MCO<O6Q2YQ4>p,2dsp,1tp,2FCp,2DLp,3HP2Q1[p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<O6Q2^g012hS4@p,2dsp,1tp,2FCp,2DLp,3HP2Q1[p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCQ15Q16O1O=O6Q1GQ2XQ2ZO2Q4?p,2dsp,1tp,2FCp,2DLp,3HP2Q1[p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCQ2ZO=O6Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ1GQ12p,2dsp,1tp,2FCp,2DLQ2KQ1BQ12p,2dsp,1tp,2FCp,2DLp,3HP1Q1[p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<p,1tQ15Q16O1O3O1Q1[p,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<S4AQ1IQ1KQ4AO1Q15Q16O1O2O2S4BQ1KQ4BO1Q1wO3S4CQ1IQ1KQ4CO1Q15Q16O1O2O2S4DQ1KQ4DO1Q17Q4AQ15Q16O1O2S4EO3S4Fp,1tp,4nodeQ1RQ1SQ4Fp,1tQ1wO3Q1SQ4Fp,1tQ4EO3O2O4S4Gp,4nodeQ1RQ1?Q14Q1@Q1UQ4GQ4EO2S4HQ1UQ4GQ1wO2S4IO2Q4IQ4Hn0100000020101Q15Q16O1O2O3p,1tQ4Ep,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S4JO1O2Q1Yf0Q4Jp,1tQ1ZO4Q4Jn0100000020101Q48O3eQ1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ1GQ2MQ1IQ1KQ2MO1Q15Q16O1O2O2S4KQ1KQ4KO1Q1wO3S4LQ1IQ1KQ4LO1Q15Q16O1O2O2S4MQ1KQ4MO1Q17Q2MQ15Q16O1O2S4NO3S4Op,1tp,4nodeQ1RQ1SQ4Op,1tQ1wO3Q1SQ4Op,1tQ4NO3O2O4S4Pp,4nodeQ1RQ1?Q14Q1@Q1UQ4PQ4NO2S4QQ1UQ4PQ1wO2S4RO2Q4RQ4Qn0100000020101Q15Q16O1O2O3p,1tQ4Np,4nodeO4p,1tQ1wp,4nodeO4Q15Q16O1p,4nodeO3p,1tQ15Q16O1O3S4SO1O2Q1Yf0Q4Sp,1tQ1ZO4Q4Sn0100000020101Q48O3eQ2Lg014Jp,2FCp,2DLQ2?Q1[p,2HMp,2DPO6O6Q19Q12p,2dsp,1tp,2FCp,2DLQ2?p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<O1Q44p,2dsp,1tp,2FCp,2DLQ2?p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<O6Q1:Q44p,2dsp,1tp,2FCp,2DLp,2HPp,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCO<O6Q1MQ4@p,2dsp,1tp,2FCp,2DLp,2HPp,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCQ15Q16O1O=O6Q1;Q4@p,2dsp,1tp,2FCp,2DLp,2HPp,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCQ1:O=O6Q1HQ1=Q1_O2g0163p,2dsp,1tp,2FCp,2DLQ1<p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCQ1_O=O6Q1CQ18Q15Q16O1Q1;O3Q49p,2dsp,1tp,2FCp,2DLp,2HPp,2HLp,2HMp,2DPp,2BCp,2OLp,2SLp,2MCQ15Q16O1Q1;O>O6Q1>Q11Q1?Q11Q1@Q1AQ19Q1BQ1CQ1DQ1DQ1EQ1FQ1CQ1GQ1CQ1GQ1BQ1HQ1CQ18g017YS4TQ1;O3S4UQ1IQ19Q4UO1Q15Q16O1O2O2p,1tQ4TO3S4VQ1IQ1KQ4VO1Q15Q16O1O2O2S4WQ1KQ4WO1Q17Q18Q4TO2S4XO3S4YQ1IQ1KQ4YO1Q15Q16O1O2O2S4ZQ1KQ4ZO1Q17Q4VQ4TO2S4[O3S4\p,1tp,4nodeQ1RQ1SQ4\p,1tQ4XO3Q1SQ4\p,1tQ4[O3O2O4S4]p,4nodeQ1RQ1?Q14Q1@Q1UQ4]Q4[O2S4^Q1UQ4]Q4XO2S4_O2Q4_Q4^n0100000020101Q15Q16O1O2O3p,1tQ4[p,4nodeO4p,1tQ4Xp,4nodeO4Q4Tp,4nodeO3p,1tQ4TO3S4`O1O2Q1Yf0Q4`p,1tQ1ZO4Q4`n0100000020101Q48O3eQ1>Q11Q1Yg0196f0O1Q18p,1tp,4nodeO4Q48O3ei281fpB0128o").
Qed.
End Trip.
End PhaseE.

End Walk.
