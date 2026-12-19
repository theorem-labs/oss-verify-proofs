(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrBlTree — pair D30 (build half): [build_bl_tree], S5 vs RT.

    [build_bl_tree] is two [scan_tree]s ([BrScanTree]), a [build_tree] on
    the bit-length tree ([BrBuildTree]), the scan for the last non-zero
    bit-length code in [bl_order], and an [opt_len] update; both models
    run the same steps.  The extra facts this composition needs are S5
    frames: a [scan_tree] keeps every tree array's length ([scan_tree_lens]),
    and the other trees' lengths and max codes, which [trel] carries. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState Trees TreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DTreeDefs BrScanTree BrBuildTree BrTally.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BrBlTree () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit9DEmitDefs2TM9tree_lensC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_depthI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS>set_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_setC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap16K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bl_countC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface;arr_len_setC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>set_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_dyn_ltree_fc__set_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_dyn_ltree_dl__set_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_dyn_dtree_fc__set_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_dyn_dtree_dl__set_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsMds_bl_tree_fc__set_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsMds_bl_tree_dl__set_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_bl_count__set_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_heap__set_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_depth__set_bl_tree_fcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS;set_tree_fcK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS7tree_id03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS7tree_fcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS8set_FreqI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id00C56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState3LenK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit9DEmitDefs2DT>scan_tree_loopC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7set_LenK47Corelib7Numbers7BinNums1Z03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit8BrBlTree>scan_loop_lensC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;set_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState@set_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsQds_dyn_ltree_fc__set_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsQds_dyn_ltree_dl__set_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsQds_dyn_dtree_fc__set_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsQds_dyn_dtree_dl__set_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_bl_tree_fc__set_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_bl_tree_dl__set_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsMds_bl_count__set_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_heap__set_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsJds_depth__set_dyn_ltree_dlK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState@set_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsQds_dyn_ltree_fc__set_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsQds_dyn_ltree_dl__set_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsQds_dyn_dtree_fc__set_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsQds_dyn_dtree_dl__set_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_bl_tree_fc__set_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_bl_tree_dl__set_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsMds_bl_count__set_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_heap__set_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsJds_depth__set_dyn_dtree_dlK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>set_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_dyn_ltree_fc__set_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_dyn_ltree_dl__set_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_dyn_dtree_fc__set_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_dyn_dtree_dl__set_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsMds_bl_tree_fc__set_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsMds_bl_tree_dl__set_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_bl_count__set_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_heap__set_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_depth__set_bl_tree_dlK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id03C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit9DEmitDefs2DT9scan_tree".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  S5 frames for [scan_tree]                                             *)
(* ------------------------------------------------------------------------- *)

Ltac split_ifs := repeat match goal with |- context [if ?c then _ else _] => destruct c end.

Lemma set_Freq_TB_lens : forall s n v, TM.tree_lens s -> TM.tree_lens (DS.set_Freq s DS.TB n v).
Proof.
  ltac2:(KReplay.run1 (kr_t_BrBlTree ()) [] "p%1p'2g0000g001US10Q10g0023S11f2O1g003]S12g004;S13g005NS14f3O1Q13g006lS15g007GS16Q10g007aS17Q10g0098S18g00:]S19f4g00<ES1:Q10g00=\S1;f4O1f3g00?CS1<f2O1O4S1=O2S1>O1O2g00@YS1?g00A7S1@g00A\S1AQ1@Q1@Q1@Q1@Q1AQ1AQ1Ag00BAS1BO1O1S1CO1S1DO1O1O1O1O1O1O1S1EO3S1FQ15Q16Q10Q17Q10g00BfS1GQ1>O1O2Q1EO3S1HQ15Q16Q10Q17Q10g00DKS1IQ1>O1O2Q1?Q1@Q1AQ1@Q1@Q1@Q1BO1O1O1O1O1O1S1JO3S1KQ15Q16Q10Q17Q10g00F0S1LQ1>O1O2Q1JO3S1MQ15Q16Q10Q17Q10g00GUS1NQ1>O1O2Q1?Q1@Q1@Q1@Q1CO1O1O1O1S1OO3S1PQ15Q16Q10Q17Q10g00I8S1QQ1>O1O2Q1OO3S1RQ15Q16Q10Q17Q10g00J[S1SQ1>O1O2Q1?Q1AQ1DO1O1S1TO3S1UQ15Q16Q10Q17Q10g00L<S1VQ1>O1O2Q1EO3Q16Q10Q17Q10f0O2S1WQ1EO3S1XO2O2O2O2O2O2O2O2i201apB0120Q12Q13Q1Vf3O1Q13Q15Q1FQ15Q1HQ15Q1KQ15Q1MQ15Q1PQ15Q1RQ15Q1UQ15Q1XQ16Q10Q17Q10Q14f4O1O2Q1EO3S1YO2O2O2O2O2O2O2O2pB0120Q12Q13Q1Sf3O1Q13Q15Q1FQ15Q1HQ15Q1KQ15Q1MQ15Q1PQ15Q1RQ15Q16Q10Q1WQ1TO3Q15Q16Q10Q17Q10Q1Vf4O1O2Q1EO3Q1YO2S1ZO2O2O2O2O2O2O2pB0120Q12Q13Q1Qf3O1Q13Q15Q1FQ15Q1HQ15Q1KQ15Q1MQ15Q1PQ15Q16Q10Q1WQ1OO3S1[Q15Q16Q10Q17Q10Q1Sf4O1O2Q1TO3Q1ZO2S1\O2O2O2O2O2O2pB0120Q12Q13Q1:Q10Q1;f3O1f2Q1<f1O1O4S1]Q13Q15Q1FQ15Q1HQ15Q1KQ15Q1MQ15Q1[Q15Q16Q10Q17Q10Q1Qf4O1O2Q1OO3Q1\O2S1^O2O2O2O2O2pB0120Q12Q13Q1Lf3O1Q13Q15Q1FQ15Q1HQ15Q1KQ15Q16Q10Q1WQ1JO3S1_Q15Q16Q10Q17Q10Q1=O2Q1OO3Q1^O2S1`O2O2O2O2pB0120Q12Q13Q1If3O1Q13Q15Q1FQ15Q1HQ15Q1_Q15Q16Q10Q17Q10Q1Lf4O1O2Q1JO3S1aQ1`O2S1bO2O2O2pB0120Q12Q13Q1Gf3O1Q13Q15Q1FQ15Q1XQ15Q16Q10Q17Q10Q1If4O1O2Q1JO3S1cQ1bO2S1dO2O2pB0120Q12Q13Q18f3O1Q13Q15Q1XQ15Q16Q10Q17Q10Q1Gf4O1O2Q1EO3S1eQ1dO2O2pB0120Q12Q10Q17Q10Q1;f3O1O2Q10Q15Q16Q10Q17Q10Q18f4O1O2Q1EO3Q15Q1eQ15Q1cQ15Q1aQ15Q16Q10f0Q1OO3Q1^O2O2O2O2O2i211zpB0121f0Q17Q10Q1]O2g00MYQ10Q1;f3O1f2Q1<f1O1O4O6Q18g00O4f3Q1]O2S1fO1g00PXf3Q1]O2O6Q1GQ1fO1g00RNf3Q1]O2O6Q1IQ1fO1g00TDf3Q1]O2O6Q1LQ1fO1g00V:f3Q1]O2O6Q1NQ1fO1g00X0f3Q1]O2O6Q1QQ1fO1g00Ydf3Q1]O2O6Q1SQ1fO1g00[Xf3Q1]O2O6Q1VQ1fO1g00]Jf3Q1]O2O6Q14Q1fO1g00_8f3Q1]O2O6Q11Q19f3Q1]O2O1eQ11g00`gf3g00bLS1gQ1:Q10g00cof3Q1gO2f2Q1<f1O1O4O3O1eQ11g00ePf3Q1gf2f1O4O1ei221HpB0122i231vpB0123i241npB0124i251spB0125o").
Qed.

Lemma scan_loop_lens : forall f s t mc n p q c mx mn,
  TM.tree_lens s -> TM.tree_lens (DT.scan_tree_loop f s t mc n p q c mx mn).
Proof.
  induction f as [|f IH]; intros s t mc n p q c mx mn H; cbn [DT.scan_tree_loop]; [exact H|].
  destruct (n <=? mc); [|exact H]. cbv zeta.
  destruct (_ && _); [apply IH; exact H|].
  destruct (DT.tree_counts _ _) as [mx' mn']. apply IH.
  split_ifs; repeat apply set_Freq_TB_lens; exact H.
Qed.

Lemma scan_tree_lens : forall s t mc, TM.tree_lens s -> TM.tree_lens (DT.scan_tree s t mc).
Proof.
  ltac2:(KReplay.run1 (kr_t_BrBlTree ()) [] "p%1p%2p'2g0000S10g00g2S11g001US12g0023S13f2O1g00hQg00hnS14f3f2g00jGS15O3Q15O2S16g00jeS17Q17Q13g00kES18Q12Q12Q10Q17Q18Q12Q12O2S19f0g00keS1:Q12Q12g00@YS1;g00A\S1<g00A7S1=Q1<Q1=Q1<Q1<Q1<g00BAS1>O1O1S1?O1S1@O1S1AO1O1O1O1S1BQ1;Q1=Q1>O1O1S1CO4S1DQ1:Q12Q12Q1;Q1=Q1=Q1>O1O1S1EO1S1FQ1;Q1?O1S1GO4S1Hn0100000020000g00lES1Ig00n4S1Jg00nTS1Kf5Q1;Q1>O1O2S1LO1g00o1S1Mf7f6Q1LQ1;Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1=Q1EO1S1NO1O1O1O1O1O1O1O1O1O1O1O1O1S1OO4f6f5Q15g010NS1PQ1>O1Q14f7f6Q15O3Q15f1f0O:i201xi219max_counti229min_countn2001120000121121122O1f0g010lS1QQ1JQ1Kf2Q1;Q1>O1O2S1RO1S1SQ1Mf4f3Q1RQ1OO4S1Tf3f2Q15Q1PQ1>O1Q14f4f3Q15O3S1UQ15Q1BQ1CQ11Q13g012WS1Vf5f0g00<ES1WQ12g0148S1Xf5f0O2Q1Kf3Q1;Q1>O1O2S1Yg00?CQ1OO1S1ZO4O3O1f3g003]S1[g004;S1\g005NS1]f4O1Q1\g006lS1^g007GS1_Q12g007aS1`Q12g0098S1ag015US1bf5Q1WQ12g00BfS1cf5O1Q1YQ1ZO4S1dO2S1eO1O2Q1;Q1=Q1<Q1=Q1=Q1=Q1AO1O1O1O1O1O1S1fO3S1gQ1^Q1_Q12Q1`Q12Q1cQ1eO1O2Q1fO3S1hQ1^Q1_Q12Q1`Q12g00DKS1iQ1eO1O2Q1;Q1=Q1<Q1NO1O1O1S1jO3S1kQ1^Q1_Q12Q1`Q12g00F0S1lQ1eO1O2Q1jO3S1mQ1^Q1_Q12Q1`Q12g00GUS1nQ1eO1O2Q1;Q1=Q1=Q1=Q1?O1O1O1O1S1oO3S1pQ1^Q1_Q12Q1`Q12g00I8S1qQ1eO1O2Q1oO3S1rQ1^Q1_Q12Q1`Q12g00J[S1sQ1eO1O2Q1;Q1<Q1@O1O1S1tO3S1uQ1^Q1_Q12Q1`Q12g00L<S1vQ1eO1O2Q1fO3Q1_Q12Q1`Q12f0O2S1wQ1fO3S1xO2O2O2O2O2O2O2O2i231apB0123Q1[Q1\Q1vf4O1Q1\Q1^Q1gQ1^Q1hQ1^Q1kQ1^Q1mQ1^Q1pQ1^Q1rQ1^Q1uQ1^Q1xQ1_Q12Q1`Q12Q1]f5O1O2Q1fO3S1yO2S1zO2O2O2O2O2O2O2pB0123Q1[Q1\Q1sf4O1Q1\Q1^Q1gQ1^Q1hQ1^Q1kQ1^Q1mQ1^Q1pQ1^Q1rQ1^Q1_Q12Q1wQ1tO3Q1^Q1_Q12Q1`Q12Q1vf5O1O2Q1fO3Q1yO2S1{O2S1|O2O2O2O2O2O2pB0123Q1[Q1\Q1qf4O1Q1\Q1^Q1gQ1^Q1hQ1^Q1kQ1^Q1mQ1^Q1pQ1^Q1_Q12Q1wQ1oO3S1}Q1^Q1_Q12Q1`Q12Q1sf5O1O2Q1tO3Q1{O2S1~O2S20O2O2O2O2O2pB0123Q1[Q1\Q1nf4O1Q1\Q1^Q1gQ1^Q1hQ1^Q1kQ1^Q1mQ1^Q1}Q1^Q1_Q12Q1`Q12Q1qf5O1O2Q1oO3Q1~O2S21O2S22O2O2O2O2pB0123Q1[Q1\Q1lf4O1Q1\Q1^Q1gQ1^Q1hQ1^Q1kQ1^Q1_Q12Q1wQ1jO3S23Q1^Q1_Q12Q1`Q12Q1nf5O1O2Q1oO3S24Q21O2S25O2S26O2O2O2pB0123Q1[Q1\Q1if4O1Q1\Q1^Q1gQ1^Q1hQ1^Q23Q1^Q1_Q12Q1`Q12Q1lf5O1O2Q1jO3S27Q25O2S28O2O2O2pB0123Q1[Q1\Q1WQ12Q1cf4O1Q1RQ1ZO4S29Q1\Q1^Q1gQ1^Q1xQ1^Q1_Q12Q1`Q12Q1if5O1O2Q1jO3S2:Q28O2S2;O2O2pB0123Q1[Q1\Q1af4O1Q1\Q1^Q1xQ1^Q1_Q12Q1`Q12Q1dO2Q1fO3Q2;O2O2pB0123Q1[Q12Q1`Q12Q1cf4O1O2Q12Q1^Q1_Q12Q1`Q12Q1af5O1O2Q1fO3S2<Q1^Q1_Q12f0Q1fO3Q2;O2O2i241zpB0124f1Q1`Q12Q29O2g00MYS2=Q12Q1cf4O1Q1RQ1ZO4O6Q1aQ1bf4Q29O2S2>O1g017;f4Q29O2O6Q1cQ2>O1g0193f4Q29O2O6Q1iQ2>O1g01:kf4Q29O2O6Q1lQ2>O1g01<cf4Q29O2O6Q1nQ2>O1g01>[f4Q29O2O6Q1qQ2>O1g01@Qf4Q29O2O6Q1sQ2>O1g01BGf4Q29O2O6Q1vQ2>O1g01D;f4Q29O2O6Q1]Q2>O1g01Ekf4Q29O2O6Q13Q2>O1eQ13Q1Vf4g01G\S2?Q1WQ12Q1Xf4Q2?O2Q1RQ1ZO4O3O1eQ1[Q1\Q1]f4O1Q1\Q1^Q1_Q12Q1`Q12Q1ag01I;S2@f5Q1WQ12Q1lf5O1Q1YQ1ZO4S2AO2S2BO1O2Q1fO3S2CQ1^Q1_Q12Q1`Q12Q1cQ2BO1O2Q1fO3S2DQ1^Q1_Q12Q1`Q12Q1iQ2BO1O2Q1jO3S2EQ1^Q1_Q12Q1`Q12Q1lQ2BO1O2Q1jO3S2FQ1^Q1_Q12Q1`Q12Q1nQ2BO1O2Q1oO3S2GQ1^Q1_Q12Q1`Q12Q1qQ2BO1O2Q1oO3S2HQ1^Q1_Q12Q1`Q12Q1sQ2BO1O2Q1tO3S2IQ1^Q1_Q12Q1`Q12Q1vQ2BO1O2Q1fO3Q1xO2O2O2O2O2O2O2O2pB0123Q1[Q1\Q1vf4O1Q1\Q1^Q2CQ1^Q2DQ1^Q2EQ1^Q2FQ1^Q2GQ1^Q2HQ1^Q2IQ1zO2O2O2O2O2O2O2pB0123Q1[Q1\Q1sf4O1Q1\Q1^Q2CQ1^Q2DQ1^Q2EQ1^Q2FQ1^Q2GQ1^Q2HQ1|O2O2O2O2O2O2pB0123Q1[Q1\Q1qf4O1Q1\Q1^Q2CQ1^Q2DQ1^Q2EQ1^Q2FQ1^Q2GQ20O2O2O2O2O2pB0123Q1[Q1\Q1nf4O1Q1\Q1^Q2CQ1^Q2DQ1^Q2EQ1^Q2FQ22O2O2O2O2pB0123Q1[Q1\Q1WQ12Q1lf4O1Q1RQ1ZO4S2JQ1\Q1^Q2CQ1^Q2DQ1^Q2EQ26O2O2O2pB0123Q1[Q1\Q1if4O1Q1\Q1^Q2CQ1^Q2DQ1^Q23Q1^Q1_Q12Q1`Q12Q2AO2Q1jO3Q25O2S2KO2O2O2pB0123Q1[Q1\Q1cf4O1Q1\Q1^Q2CQ1^Q1xQ1^Q2:Q2KO2S2LO2O2pB0123Q1[Q1\Q1af4O1Q1\Q1^Q1xQ1^Q1_Q12Q1`Q12Q1cf5O1O2Q1fO3S2MQ2LO2O2pB0123Q1[Q12Q1`Q12Q1lf4O1O2Q12Q1^Q2<Q1^Q2MQ1^Q2:Q1^Q1_Q12f0Q1jO3Q25O2O2O2O2pB0124f1Q1`Q12Q2JO2Q2=Q12Q1lf4O1Q1RQ1ZO4O6Q1aQ2@f4Q2JO2S2NO1g01Jaf4Q2JO2O6Q1cQ2NO1g01LYf4Q2JO2O6Q1iQ2NO1g01NQf4Q2JO2O6Q1lQ2NO1g01PIf4Q2JO2O6Q1nQ2NO1g01RAf4Q2JO2O6Q1qQ2NO1g01T7f4Q2JO2O6Q1sQ2NO1g01Umf4Q2JO2O6Q1vQ2NO1g01Waf4Q2JO2O6Q1]Q2NO1g01YQf4Q2JO2O6Q13Q2NO1eQ13Q1Vf4g01[BS2OQ1WQ12Q1Xf4Q2OO2Q1RQ1ZO4O3O1eQ1[Q1\Q1]f4O1Q1\Q1^Q1_Q12Q1`Q12Q1ag01\aS2Pf5Q1WQ12Q1qf5O1Q1YQ1ZO4S2QO2S2RO1O2Q1fO3S2SQ1^Q1_Q12Q1`Q12Q1cQ2RO1O2Q1fO3S2TQ1^Q1_Q12Q1`Q12Q1iQ2RO1O2Q1jO3S2UQ1^Q1_Q12Q1`Q12Q1lQ2RO1O2Q1jO3S2VQ1^Q1_Q12Q1`Q12Q1nQ2RO1O2Q1oO3S2WQ1^Q1_Q12Q1`Q12Q1qQ2RO1O2Q1oO3S2XQ1^Q1_Q12Q1`Q12Q1sQ2RO1O2Q1tO3S2YQ1^Q1_Q12Q1`Q12Q1vQ2RO1O2Q1fO3Q1xO2O2O2O2O2O2O2O2pB0123Q1[Q1\Q1vf4O1Q1\Q1^Q2SQ1^Q2TQ1^Q2UQ1^Q2VQ1^Q2WQ1^Q2XQ1^Q2YQ1zO2O2O2O2O2O2O2pB0123Q1[Q1\Q1sf4O1Q1\Q1^Q2SQ1^Q2TQ1^Q2UQ1^Q2VQ1^Q2WQ1^Q2XQ1|O2O2O2O2O2O2pB0123Q1[Q1\Q1WQ12Q1qf4O1Q1RQ1ZO4S2ZQ1\Q1^Q2SQ1^Q2TQ1^Q2UQ1^Q2VQ1^Q2WQ20O2O2O2O2O2pB0123Q1[Q1\Q1nf4O1Q1\Q1^Q2SQ1^Q2TQ1^Q2UQ1^Q2VQ1^Q1}Q1^Q1_Q12Q1`Q12Q2QO2Q1oO3Q1~O2S2[O2O2O2O2O2pB0123Q1[Q1\Q1lf4O1Q1\Q1^Q2SQ1^Q2TQ1^Q2UQ1^Q23Q1^Q24Q2[O2S2\O2O2O2O2pB0123Q1[Q1\Q1if4O1Q1\Q1^Q2SQ1^Q2TQ1^Q23Q1^Q27Q2\O2S2]O2O2O2pB0123Q1[Q1\Q1cf4O1Q1\Q1^Q2SQ1^Q1xQ1^Q2:Q2]O2S2^O2O2pB0123Q1[Q1\Q1af4O1Q1\Q1^Q1xQ1^Q2MQ2^O2O2pB0123Q1[Q12Q1`Q12Q1qf4O1O2Q12Q1^Q2<Q1^Q2MQ1^Q2:Q1^Q27Q1^Q24Q1^Q1_Q12f0Q1oO3Q1~O2O2O2O2O2O2pB0124f1Q1`Q12Q2ZO2Q2=Q12Q1qf4O1Q1RQ1ZO4O6Q1aQ2Pf4Q2ZO2S2_O1g01^Ef4Q2ZO2O6Q1cQ2_O1g01`;f4Q2ZO2O6Q1iQ2_O1g01b1f4Q2ZO2O6Q1lQ2_O1g01cgf4Q2ZO2O6Q1nQ2_O1g01e]f4Q2ZO2O6Q1qQ2_O1g01gQf4Q2ZO2O6Q1sQ2_O1g01iEf4Q2ZO2O6Q1vQ2_O1g01k7f4Q2ZO2O6Q1]Q2_O1g01lef4Q2ZO2O6Q13Q2_O1eQ13Q1Vf4g01nTS2`Q1WQ12Q1Xf4Q2`O2Q1RQ1ZO4O3O1ei251tn011250003010101Q13Q1TO1eS2aO;Q1QQ1SQ1Tf3f2Q15Q1PQ1>O1Q1UQ15Q1FQ1GQ2aO;i261bn0112601020101pB2126Q13Q18Q12Q12Q10Q17Q19Q16Q1DQ1Hn0100000020000Q1IQ1JQ1YO1Q1Mf5f4Q1YQ1OO4f4f3Q15Q1PQ1>O1Q14f5f4Q15O3Q15f1f0O:n2001120000121121122O1eQ13g0203f3f2f1O3O1ei271HpB0127i282mcpB0128pB0125i291spB0129o").
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The last non-zero bit-length code                                     *)
(* ------------------------------------------------------------------------- *)

Lemma bl_order_agree : forall i, 0 <= i -> arr_get DS.bl_order_a i = RT.bl_order i.
Proof. intros i Hi. unfold DS.bl_order_a, RT.bl_order. rewrite arr_of_list_zlist by exact Hi. reflexivity. Qed.

Lemma bl_order_range : forall i, 0 <= i < 19 -> 0 <= RT.bl_order i < 19.
Proof.
  intros i Hi. assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9
                           \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  assert (Hb : (0 <=? RT.bl_order i) && (RT.bl_order i <? 19) = true)
    by (repeat destruct E as [->|E]; try subst i; vm_compute; reflexivity).
  apply andb_prop in Hb. destruct Hb as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
Qed.

Lemma bbl_agree : forall f g s (B : RT.Tree) mb,
  (forall i, 0 <= i < 19 -> DS.Len s DS.TB i = RT.t_len B i) ->
  2 <= mb <= 18 -> (Z.to_nat (mb - 2) <= f)%nat -> (Z.to_nat (mb - 2) < g)%nat ->
  DT.build_bl_tree_loop f s mb = RT.bbl_scan g B mb.
Proof.
  induction f as [|f IH]; intros g s B mb HL Hmb Hf Hg.
  - destruct g as [|g]; [lia|]. cbn [DT.build_bl_tree_loop RT.bbl_scan].
    replace mb with 2 by lia. reflexivity.
  - destruct g as [|g]; [lia|]. cbn [DT.build_bl_tree_loop RT.bbl_scan].
    destruct (Z.leb_spec 3 mb) as [H3|H3].
    + replace (mb <? 3) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite bl_order_agree by lia. rewrite (HL (RT.bl_order mb)) by (apply bl_order_range; lia).
      destruct (negb (RT.t_len B (RT.bl_order mb) =? 0)); [reflexivity|].
      apply IH; [exact HL | lia | lia | lia].
    + replace (mb <? 3) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma s5_bbl_eq : forall s,
  DT.build_bl_tree s =
  (let s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s) in
   let s2 := DT.scan_tree s1 DS.TD (DS.ds_d_max_code s1) in
   let s3 := DT.build_tree s2 DS.TB in
   let mb := DT.build_bl_tree_loop 17 s3 (DS.BL_CODES - 1) in
   (DS.set_opt_len s3 (wrap64 (DS.ds_opt_len s3 + 3 * (mb + 1) + 5 + 5 + 4)), mb)).
Proof. reflexivity. Qed.

Lemma rt_bbl_eq : forall ts,
  RT.build_bl_tree ts =
  (let t1 := scan_ts RT.TK_L (RT.ts_maxcode ts RT.TK_L) ts in
   let t2 := scan_ts RT.TK_D (RT.ts_maxcode t1 RT.TK_D) t1 in
   let t3 := RT.build_tree RT.TK_BL t2 in
   let mbi := RT.bbl_scan (Z.to_nat RT.BL_CODES + 1) (RT.ts_trees t3 RT.TK_BL) (RT.BL_CODES - 1) in
   (mbi, RT.set_optlen (RT.u64 (RT.ts_optlen t3 + 3 * (mbi + 1) + 5 + 5 + 4)) t3)).
Proof. reflexivity. Qed.

Lemma scan_ts_trees : forall k mc ts j, j <> k -> j <> RT.TK_BL ->
  RT.ts_trees (scan_ts k mc ts) j = RT.ts_trees ts j.
Proof.
  intros k mc ts j H1 H2. unfold scan_ts. cbn [RT.set_tree RT.set_trees RT.ts_trees].
  replace (j =? RT.TK_BL) with false by (symmetry; apply Z.eqb_neq; exact H2).
  replace (j =? k) with false by (symmetry; apply Z.eqb_neq; exact H1). reflexivity.
Qed.

Lemma scan_ts_maxcode : forall k mc ts, RT.ts_maxcode (scan_ts k mc ts) = RT.ts_maxcode ts.
Proof. reflexivity. Qed.

Theorem br_build_bl_tree : forall s ts,
  trel s ts -> TM.tree_lens s ->
  scan_ok s DS.TL (DS.ds_l_max_code s) -> DS.ds_l_max_code s < DS.L_CODES ->
  scan_ok s DS.TD (DS.ds_d_max_code s) ->
  GBM.bt_safe (let s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s) in
               DT.scan_tree s1 DS.TD (DS.ds_d_max_code s1)) DS.TB ->
  snd (DT.build_bl_tree s) = fst (RT.build_bl_tree ts)
  /\ trel (fst (DT.build_bl_tree s)) (snd (RT.build_bl_tree ts))
  /\ TM.tree_lens (fst (DT.build_bl_tree s)).
Proof.
  intros s ts HT HL HsL HmcL HsD HS.
  rewrite s5_bbl_eq, rt_bbl_eq. cbv zeta in HS |- *.
  pose proof HT as HT'. unfold trel in HT'. cbv zeta in HT'.
  destruct HT' as (_ & _ & _ & HdD & _ & _ & _ & _ & _ & EL & ED & _).
  pose proof (br_scan_tree' s ts DS.TL (DS.ds_l_max_code s) HT HL HsL HmcL) as T1.
  cbn [tk_of] in T1. rewrite EL in T1 at 2.
  set (s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s)) in *.
  set (t1 := scan_ts RT.TK_L (RT.ts_maxcode ts RT.TK_L) ts) in *.
  assert (L1 : TM.tree_lens s1) by (apply scan_tree_lens; exact HL).
  pose proof T1 as T1'. unfold trel in T1'. cbv zeta in T1'.
  destruct T1' as (_ & _ & _ & HdD1 & _ & _ & _ & _ & _ & _ & ED1 & _).
  assert (ED1s : DS.ds_d_max_code s1 = DS.ds_d_max_code s).
  { rewrite ED1, ED. subst t1. rewrite scan_ts_maxcode. reflexivity. }
  assert (HsD1 : scan_ok s1 DS.TD (DS.ds_d_max_code s1)).
  { destruct HsD as (Hne & H0 & H1 & H15). rewrite ED1s.
    split; [exact Hne|]. split; [exact H0|]. split; [exact H1|].
    intros i Hi. cbn [TM.tsize] in H1. unfold DS.Len, DS.tree_dl in *.
    rewrite (HdD1 i) by (unfold DS.D_CODES; lia). subst t1.
    rewrite scan_ts_trees by (unfold RT.TK_D, RT.TK_L, RT.TK_BL; lia).
    rewrite <- (HdD i) by (unfold DS.D_CODES; lia). apply H15. exact Hi. }
  (* scan TD *)
  pose proof (br_scan_tree' s1 t1 DS.TD (DS.ds_d_max_code s1) T1 L1 HsD1
                ltac:(destruct HsD1 as (_ & _ & H1 & _); cbn [TM.tsize] in H1; unfold DS.L_CODES; lia)) as T2.
  cbn [tk_of] in T2. rewrite ED1 in T2 at 2.
  set (s2 := DT.scan_tree s1 DS.TD (DS.ds_d_max_code s1)) in *.
  set (t2 := scan_ts RT.TK_D (RT.ts_maxcode t1 RT.TK_D) t1) in *.
  assert (L2 : TM.tree_lens s2) by (apply scan_tree_lens; exact L1).
  (* build_tree TB *)
  pose proof (br_build_tree s2 t2 DS.TB T2 L2 HS) as T3. cbn [tk_of] in T3.
  pose proof (br_build_tree_lens s2 t2 DS.TB T2 L2 HS) as L3.
  set (s3 := DT.build_tree s2 DS.TB) in *.
  set (t3 := RT.build_tree RT.TK_BL t2) in *.
  pose proof T3 as T3'. unfold trel in T3'. cbv zeta in T3'.
  destruct T3' as (_ & _ & _ & _ & _ & HbD3 & _ & _ & _ & _ & _ & _ & _ & _ & EOL3 & _).
  assert (EMB : DT.build_bl_tree_loop 17 s3 (DS.BL_CODES - 1)
                = RT.bbl_scan (Z.to_nat RT.BL_CODES + 1) (RT.ts_trees t3 RT.TK_BL) (RT.BL_CODES - 1)).
  { apply bbl_agree.
    - intros i Hi. unfold DS.Len, DS.tree_dl. apply HbD3. unfold DS.BL_CODES. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. cbn. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. cbn. lia. }
  rewrite EMB. cbn [fst snd].
  split; [reflexivity|]. split.
  - unfold trel in *. cbv zeta in *. autorewrite with s5f_opt_len.
    cbn [RT.set_optlen RT.ts_trees RT.ts_blcount RT.ts_heap RT.ts_depth RT.ts_maxcode RT.ts_heaplen
         RT.ts_heapmax RT.ts_optlen RT.ts_statlen RT.ts_matches].
    destruct T3 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
    repeat (split; [assumption|]). split; [|split; assumption].
    rewrite A15, wrap64_mod. reflexivity.
  - unfold TM.tree_lens in *. autorewrite with s5f_opt_len. exact L3.
Qed.

(** The same pair with the distance tree's scan condition read after the
    literal tree's scan (the state S5's [tree_phase] describes). *)
Theorem br_build_bl_tree_x3 : forall s ts,
  trel s ts -> TM.tree_lens s ->
  scan_ok s DS.TL (DS.ds_l_max_code s) -> DS.ds_l_max_code s < DS.L_CODES ->
  (let s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s) in scan_ok s1 DS.TD (DS.ds_d_max_code s1)) ->
  GBM.bt_safe (let s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s) in
               DT.scan_tree s1 DS.TD (DS.ds_d_max_code s1)) DS.TB ->
  snd (DT.build_bl_tree s) = fst (RT.build_bl_tree ts)
  /\ trel (fst (DT.build_bl_tree s)) (snd (RT.build_bl_tree ts))
  /\ TM.tree_lens (fst (DT.build_bl_tree s)).
Proof.
  intros s ts HT HL HsL HmcL HsD1 HS.
  rewrite s5_bbl_eq, rt_bbl_eq. cbv zeta in HS, HsD1 |- *.
  pose proof HT as HT'. unfold trel in HT'. cbv zeta in HT'.
  destruct HT' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EL & _).
  pose proof (br_scan_tree' s ts DS.TL (DS.ds_l_max_code s) HT HL HsL HmcL) as T1.
  cbn [tk_of] in T1. rewrite EL in T1 at 2.
  set (s1 := DT.scan_tree s DS.TL (DS.ds_l_max_code s)) in *.
  set (t1 := scan_ts RT.TK_L (RT.ts_maxcode ts RT.TK_L) ts) in *.
  assert (L1 : TM.tree_lens s1) by (apply scan_tree_lens; exact HL).
  pose proof T1 as T1'. unfold trel in T1'. cbv zeta in T1'.
  destruct T1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ED1 & _).
  pose proof (br_scan_tree' s1 t1 DS.TD (DS.ds_d_max_code s1) T1 L1 HsD1
                ltac:(destruct HsD1 as (_ & _ & H1 & _); cbn [TM.tsize] in H1; unfold DS.L_CODES; lia)) as T2.
  cbn [tk_of] in T2. rewrite ED1 in T2 at 2.
  set (s2 := DT.scan_tree s1 DS.TD (DS.ds_d_max_code s1)) in *.
  set (t2 := scan_ts RT.TK_D (RT.ts_maxcode t1 RT.TK_D) t1) in *.
  assert (L2 : TM.tree_lens s2) by (apply scan_tree_lens; exact L1).
  pose proof (br_build_tree s2 t2 DS.TB T2 L2 HS) as T3. cbn [tk_of] in T3.
  pose proof (br_build_tree_lens s2 t2 DS.TB T2 L2 HS) as L3.
  set (s3 := DT.build_tree s2 DS.TB) in *.
  set (t3 := RT.build_tree RT.TK_BL t2) in *.
  pose proof T3 as T3'. unfold trel in T3'. cbv zeta in T3'.
  destruct T3' as (_ & _ & _ & _ & _ & HbD3 & _ & _ & _ & _ & _ & _ & _ & _ & EOL3 & _).
  assert (EMB : DT.build_bl_tree_loop 17 s3 (DS.BL_CODES - 1)
                = RT.bbl_scan (Z.to_nat RT.BL_CODES + 1) (RT.ts_trees t3 RT.TK_BL) (RT.BL_CODES - 1)).
  { apply bbl_agree.
    - intros i Hi. unfold DS.Len, DS.tree_dl. apply HbD3. unfold DS.BL_CODES. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. cbn. lia.
    - unfold DS.BL_CODES, RT.BL_CODES. cbn. lia. }
  rewrite EMB. cbn [fst snd].
  split; [reflexivity|]. split.
  - unfold trel in *. cbv zeta in *. autorewrite with s5f_opt_len.
    cbn [RT.set_optlen RT.ts_trees RT.ts_blcount RT.ts_heap RT.ts_depth RT.ts_maxcode RT.ts_heaplen
         RT.ts_heapmax RT.ts_optlen RT.ts_statlen RT.ts_matches].
    destruct T3 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
    repeat (split; [assumption|]). split; [|split; assumption].
    rewrite A15, wrap64_mod. reflexivity.
  - unfold TM.tree_lens in *. autorewrite with s5f_opt_len. exact L3.
Qed.

Print Assumptions br_build_bl_tree.
Print Assumptions br_build_bl_tree_x3.
