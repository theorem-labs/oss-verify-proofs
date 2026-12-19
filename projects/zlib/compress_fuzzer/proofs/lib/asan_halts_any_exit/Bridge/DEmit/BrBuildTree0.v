(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrBuildTree0 — kit for pair D26 ([build_tree]): the per-tree relation and [pqdownheap].

    S5's [build_tree] works on the whole [deflate_state]; S5's own
    [BuildTreeModel.bt_upd s0 t FC DL HP HL HM DP BC OL SL MC] writes the
    tree fields of tree [t] into a base state [s0], and its [btupd] rewrite
    database turns every step of the build into a [bt_upd] again.  RT's
    [build_tree] carries the same data as locals (a [Tree], a heap, a depth
    array, [bl_count], ...).  [brel] relates S5's five arrays to RT's on
    their live ranges (and records S5's array lengths, since a store past an
    S5 array's end is dropped).

    This file: [brel] and its update/read kit, [smaller] on both sides, and
    [pqdownheap] (S5 fuel 32, RT fuel 12: both run out only after the sift
    position passes [heap_len < 573], see [pq_down_rel]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Base Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Bridge Require Import IRelArr IRelDefl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Bridge Require BrBits.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DTreeDefs.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_BrBuildTree0 () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2DS7tree_id00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RT4Tree00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge5DEmit<BrBuildTree04brel00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge5DEmit9DEmitDefs2TM5tsizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge5DEmit<BrBuildTree08tsize_leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z<DeflateState4FreqC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel6bt_updC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z3lebC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge5DEmit9DEmitDefs2DT9depth_getC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RT5tr_fcK47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge5DEmit<BrBuildTree0;brel_dp_getK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge5DEmit<BrBuildTree0;brel_fc_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel7bt_FreqC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z5Trees9depth_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit1Z>BuildTreeModel<bt_depth_getC;9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge5DEmit9DEmitDefs2DT7smallerC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Bridge8IRelDefl2RT7smaller".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  The relation                                                          *)
(* ------------------------------------------------------------------------- *)

Record brel (t : DS.tree_id) (FC DL HP DP BC : arr) (T : RT.Tree) (hp dep blc : Base.zarr) : Prop := mkBrel {
  b_fc : arr_rel FC (RT.tr_fc T) 0 (TM.tsize t);
  b_dl : arr_rel DL (RT.tr_dl T) 0 (TM.tsize t);
  b_hp : arr_rel HP hp 0 573;
  b_dp : arr_rel DP dep 0 573;
  b_bc : arr_rel BC blc 0 16;
  b_lfc : arr_len FC = TM.tsize t;
  b_ldl : arr_len DL = TM.tsize t;
  b_lhp : arr_len HP = 573;
  b_ldp : arr_len DP = 573;
  b_lbc : arr_len BC = 16 }.

Lemma tsize_le : forall t, 39 <= TM.tsize t <= 573.
Proof. intros []; cbn; lia. Qed.

Lemma brel_fc_set : forall t FC DL HP DP BC T hp dep blc i v,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= i < TM.tsize t ->
  brel t (arr_set FC i (wrap16 v)) DL HP DP BC (RT.t_setfreq T i v) hp dep blc.
Proof.
  intros t FC DL HP DP BC T hp dep blc i v H Hi. destruct H.
  constructor; try assumption; rewrite ?arr_len_set; try assumption.
  unfold RT.t_setfreq. cbn [RT.tr_fc]. rewrite BrBits.wrap16_u16.
  apply arr_rel_set; [assumption | intros; lia].
Qed.

Lemma brel_dl_set : forall t FC DL HP DP BC T hp dep blc i v,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= i < TM.tsize t ->
  brel t FC (arr_set DL i (wrap16 v)) HP DP BC (RT.t_setlen T i v) hp dep blc.
Proof.
  intros t FC DL HP DP BC T hp dep blc i v H Hi. destruct H.
  constructor; try assumption; rewrite ?arr_len_set; try assumption.
  unfold RT.t_setlen. cbn [RT.tr_dl]. rewrite BrBits.wrap16_u16.
  apply arr_rel_set; [assumption | intros; lia].
Qed.

Lemma t_setdad_setlen : forall T i v, RT.t_setdad T i v = RT.t_setlen T i v.
Proof. reflexivity. Qed.
Lemma t_setcode_setfreq : forall T i v, RT.t_setcode T i v = RT.t_setfreq T i v.
Proof. reflexivity. Qed.

Lemma brel_hp_set : forall t FC DL HP DP BC T hp dep blc i v,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= i < 573 ->
  brel t FC DL (arr_set HP i v) DP BC T (Base.zset hp i v) dep blc.
Proof.
  intros t FC DL HP DP BC T hp dep blc i v H Hi. destruct H.
  constructor; try assumption; rewrite ?arr_len_set; try assumption.
  apply arr_rel_set; [assumption | intros; lia].
Qed.

Lemma brel_dp_set : forall t FC DL HP DP BC T hp dep blc i v,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= i < 573 ->
  brel t FC DL HP (arr_set DP i (wrap8 v)) BC T hp (Base.zset dep i (Base.u8 v)) blc.
Proof.
  intros t FC DL HP DP BC T hp dep blc i v H Hi. destruct H.
  constructor; try assumption; rewrite ?arr_len_set; try assumption.
  rewrite BrBits.wrap8_u8. apply arr_rel_set; [assumption | intros; lia].
Qed.

Lemma brel_bc_set : forall t FC DL HP DP BC T hp dep blc i v,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= i < 16 ->
  brel t FC DL HP DP (arr_set BC i (wrap16 v)) T hp dep (Base.zset blc i (Base.u16 v)).
Proof.
  intros t FC DL HP DP BC T hp dep blc i v H Hi. destruct H.
  constructor; try assumption; rewrite ?arr_len_set; try assumption.
  rewrite BrBits.wrap16_u16. apply arr_rel_set; [assumption | intros; lia].
Qed.

Lemma brel_fc_get : forall t FC DL HP DP BC T hp dep blc i,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= i < TM.tsize t -> arr_get FC i = RT.tr_fc T i.
Proof. intros. apply (b_fc _ _ _ _ _ _ _ _ _ _ H). exact H0. Qed.
Lemma brel_dl_get : forall t FC DL HP DP BC T hp dep blc i,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= i < TM.tsize t -> arr_get DL i = RT.tr_dl T i.
Proof. intros. apply (b_dl _ _ _ _ _ _ _ _ _ _ H). exact H0. Qed.
Lemma brel_hp_get : forall t FC DL HP DP BC T hp dep blc i,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= i < 573 -> arr_get HP i = hp i.
Proof. intros. apply (b_hp _ _ _ _ _ _ _ _ _ _ H). exact H0. Qed.
Lemma brel_dp_get : forall t FC DL HP DP BC T hp dep blc i,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= i < 573 -> arr_get DP i = dep i.
Proof. intros. apply (b_dp _ _ _ _ _ _ _ _ _ _ H). exact H0. Qed.
Lemma brel_bc_get : forall t FC DL HP DP BC T hp dep blc i,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= i < 16 -> arr_get BC i = blc i.
Proof. intros. apply (b_bc _ _ _ _ _ _ _ _ _ _ H). exact H0. Qed.

(** A changed RT tree whose fc half is unchanged. *)
Lemma brel_T_fc : forall t FC DL HP DP BC T T' hp dep blc,
  brel t FC DL HP DP BC T hp dep blc -> RT.tr_fc T' = RT.tr_fc T -> RT.tr_dl T' = RT.tr_dl T ->
  brel t FC DL HP DP BC T' hp dep blc.
Proof. intros t FC DL HP DP BC T T' hp dep blc H E1 E2. destruct H. constructor; rewrite ?E1, ?E2; assumption. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  [smaller]                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma smaller_rel : forall s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc n m,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= n < TM.tsize t -> 0 <= m < TM.tsize t ->
  DT.smaller (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t n m = RT.smaller T dep n m.
Proof.
  ltac2:(KReplay.run1 (kr_t_BrBuildTree0 ()) [] "p%1p%2p'2g0000g001Og002lS10Q10Q10g0049S11Q11Q10Q10Q11Q11Q11g004Wg0061S12Q12Q12Q11Q11g007If@f?f>f=f:f9f5f4f3f2O:g008jS13g009ES14g009aS15f2O2S16g00:?S17f2g00:[S18fAO1O2O2Q13Q16Q17f2Q18fBO1O2O2g00<;fCO1Q13Q14g00=^S19g00><S1:Q1:Q1:g00>aS1;Q1;g00?FS1<O1O1S1=O1O1O1O1S1>Q18fCO1O2Q14Q18fCO1Q19Q1:Q1;Q1:Q1:Q1:Q1:Q1;Q1=O1O1O1O1O1O1O1O1S1?O2O2g00?kS1@Q11g00@IS1AQ11f>f5O3S1BQ11g00AZS1Cg00B4S1Dg00BTS1Eg00C1S1Fg00CNS1Gg00DbS1HfFfEfDfCfBfAf@f?f>f=f<f;O<S1IfEf6O3S1JQ1GQ1IfEf5O3S1KO2S1Lg00F:S1Mg00FXS1NQ1JQ1KO2S1Og00G5S1Pf0g00GRQ1If5O2O2O2O2Q1EQ1Fg00I6S1Qf:f6O2S1RQ1Qf:f5O2S1SO2S1TQ1MQ1NQ1RQ1SO2S1UQ1Pf8f6O1f8f5O1O2O2O2S1VO3i201zpB0120Q1@Q11Q1AQ11f>f4O3S1WQ11Q1CQ1DQ1EQ1LQ1MQ1OQ1PQ1AQ11f?f6O3S1Xf0O2O2O2Q1VO3pB0120Q1@Q11Q1AQ11fCf5O3S1YQ11Q1CQ1DQ1EQ1Ff0Q1KO2Q1MQ1Nf0Q1KO2Q1PQ1XQ1AQ11f?f5O3S1ZO2S1[O2O2Q1VO3pB0120Q1@Q11Q1AQ11fCf4O3S1\Q11Q1CQ1DQ1EQ1FQ1AQ11fDf6O3S1]f0O2Q1MQ1NQ1]f0O2Q1[O2O2Q1VO3pB0120Q1@Q11Q1Qf9f5O2S1^Q11Q1CQ1DQ1EQ1Ff0Q1AQ11fDf5O3S1_O2Q1MQ1Nf0Q1_O2Q1[O2O2Q1VO3pB0120Q1@Q11Q1Qf9f4O2S1`Q11Q1CQ1DQ1EQ1FQ1Rf0O2Q1MQ1NQ1Rf0O2Q1[O2O2Q1VO3pB0120Q1@Q11f7f5O1Q11Q1CQ1DQ1EQ1TQ1MQ1UQ1Pf0Q1ZO2O2O2Q1VO3pB0120Q1@Q11f7f4O1Q11Q1CQ1DQ1EQ1TQ1MQ1UQ1Pf8f6O1f0O2O2O2Q1VO3pB0120g00JOS1aQ1DQ1EQ1FQ1^Q1`O2Q1MQ1NQ1^Q1`O2Q1Pf7f5O1f7f4O1O2O2O2O2Q1Wg00JiS1bfDfCfBfAf>f=f9f8f7f6f4f3Q13Q14Q15f4O2S1cQ17f4Q18fDO1O2S1dQ13Q14Q15f5O2S1eQ17f5Q1?O2O2f1Q14Q15f6O2S1fQ17f7Q18fGO1O2S1gQ13Q14Q15f9O2S1hQ17f9Q18fHO1O2S1iQ13Q1hQ17f9Q1?O2O2f6Q14Q15f;O2S1jQ17f<Q18fKO1O2S1kp-0Q11Q11g00LOg00LoS1lg00M[g00NGS1mQ11g00O0S1nQ11g00OYS1oQ1oQ1og00P8S1pO1O1S1qO1O2Q1mQ11Q1nQ11Q1qO2Q1nQ11Q1pO2O3O3g00PWO2g00QCS1rQ1lO1O3S1sg00QcS1tQ1lO1g00RCS1uQ11g00RaS1vQ11O1f1g00S?Q11f2O2S1wO4g00S]S1xQ11O1g00T;S1yg00T_S1zQ11O1g00UJS1{g00UiS1|Q1|g00VIS1}g00ViS1~Q1zQ11O1Q1{Q1|Q1|Q1}g00WMQ1zQ11O1Q1{Q1|Q1|Q1}f4O6S20g00X1S21Q1zQ11O1Q1{Q1|Q1|Q1}g00XUS22Q11g00Y@S23Q11Q1:Q1<O1O2S24g00YcS25g00ZJS26Q11Q1?O2S27O4g00ZmS28O7O7g00[MS29Q1|O1Q1yQ1zQ11O1Q1{Q1|Q1|Q1}Q21Q1zQ11O1Q1{Q1|Q1|Q1}Q22Q11Q23Q11Q1<O2S2:g00[oS2;Q24O4Q28O7Q29Q1|O1Q1yQ1zQ11O1Q1{Q1|Q1|Q1}Q21Q1zQ11O1Q1{Q1|Q1|Q1}Q22Q11Q26Q11Q15O2Q25Q2:O4Q28O7S2<Q29Q1|O1Q1~Q1zQ11O1Q1{Q1|Q1|Q1}Q2<Q21Q1zQ11O1Q1{Q1|Q1|Q1}Q22Q11Q2:Q2;Q27O4Q28O7O7O8S2=O8O8g00\VQ1zQ11O1Q1}O2S2>g00]8f0f2Q1aQ1Dg00]jS2?O2Q1CQ1Dg00^Jf0f2O2Q2?O3dg00_6Q11Q15f1O3O4S2@i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__p1pB0126p-0Q11Q11Q13f2Q14f1Q1?O2O2Q17f1f2O2Q16Q13Q14Q15f3O2Q17f3Q1?O2O2pB1000pB1000pB1000pB1124pB1125pB1126S2Af0Q14Q1>Q18fMO1O2S2BQ18fMO1f=f9f5f6O6i277__arithpB2127i282H4pB0128i292H3pB0129f1f0O2n2001000000121000000i2:2H2pB012:i2;2H1pB012;f1f0O2n2001000000121000000O=O6Q1BQ1bfDfCfBfAf>f=f9f8f7f6f5f3Q13Q1cQ1dQ13Q1fQ17f6Q1?O2O2f1Q1fQ1gQ13Q1hQ1iQ13Q14Q15f:O2S2CQ17f:Q1?O2O2f6Q1jQ1kp-0Q11Q11Q1sQ1tQ1lO1Q1uQ11Q1wf1Q1vQ11O1O4S2DQ1xQ11O1Q1yQ1zQ11O1Q1{Q1|Q1|Q1}Q1~Q1zQ11O1Q1{Q1|Q1|Q1}Q20Q21Q1zQ11O1Q1{Q1|Q1|Q1}Q22Q11Q23Q11Q1;Q1<O1O2S2EQ25Q27O4Q28O7O7Q29Q1|O1Q1yQ1zQ11O1Q1{Q1|Q1|Q1}Q21Q1zQ11O1Q1{Q1|Q1|Q1}Q22Q11Q2:Q2;Q2EO4Q28O7S2FQ29Q1|O1Q2=O8O8Q2>Q2@pB2121pB2122pB2123pB0124pB0125pB0126Q2Af0Q2BQ18fMO1f>f9f1f2O6pB2127pB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000O=O6Q1\g00_US2GfDfCfBfAf>f=f9f8f7f6f4f3Q13Q1cQ1dQ13Q1eQ17f5Q18fEO1O2O2f1Q1fQ1gQ13Q1hQ1iQ13Q1hQ17f9Q18fIO1O2O2f6Q1jQ1kQ11Q11Q1rQ1lO1Q1tQ1lO1Q2DQ1xQ11O1Q1yQ1zQ11O1Q1{Q1|Q1|Q1}Q2FQ29Q1|O1Q1yQ1zQ11O1Q1{Q1|Q1|Q1}Q2<Q29Q1|O1Q1~Q1zQ11O1Q1{Q1|Q1|Q1}Q2<Q2FO7O8O8Q2>Q2@pB2121pB2122pB2123pB0124pB0125S2HQ11Q11Q17f0f1O2Q14Q15f1O2Q13Q16Q17f2f3O2O2pB1000pB1000pB1124pB1125S2If0Q18fMO1f=f5f6O4pB2127pB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000O=O6Q1YQ2GfDfCfBfAf>f=f9f8f7f6f5f3Q13Q1cQ1dQ13Q1fQ17f6Q18fEO1O2O2f1Q1fQ1gQ13Q1hQ1iQ13Q2CQ17f:Q18fIO1O2O2f6Q1jQ1kQ2HQ2If0Q18fMO1f>f1f2O4pB2127pB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000O=O6Q1GQ1HfEfDfCfBfAf@f?f>f=f<f;f:O<S2JfDf4O3g00a;S2KfEfDfCfBfAf@f?f>f=f<f;f:f4O=O6Q1GQ2JfDf5O3Q2KfEfDfCfBfAf@f?f>f=f<f;f:f5O=O6g00bTS2LQ2Jf4O2g00cfS2MfEfDfCfBfAf@f?f>f=f<f;f:f4O=O6Q2LQ2Jf5O2Q2MfEfDfCfBfAf@f?f>f=f<f;f:f5O=O6Q1CQ1Dg00eDQ2JfDf5f4O4g00fff9f7f5f4O4O3ei2<2H0pB212<i2=2HmpB012=i2>2HnpB012>i2?1HpB012?i2@1mpB012@i2A1npB012Ai2B3blcpB012Bi2C3deppB012Ci2D2hppB012Di2E1TpB012Ei2F2MCpB012Fi2G2SLpB012Gi2H2OLpB012Hi2I2BCpB012Ii2J2DPpB012Ji2K2HMpB012Ki2L2HLpB012Li2M2HPpB012Mi2N2DLpB012Ni2O2FCpB012Oi2P1tpB012Pi2Q2s0pB012Qo").
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  [pqdownheap]                                                          *)
(* ------------------------------------------------------------------------- *)

Definition pqr (t : DS.tree_id) (HP : arr) (HL : Z) : Prop :=
  forall i, 1 <= i <= HL -> 0 <= arr_get HP i < TM.tsize t.

Lemma pqr_set : forall t HP HL k v, pqr t HP HL -> 0 <= v < TM.tsize t -> pqr t (arr_set HP k v) HL.
Proof.
  intros t HP HL k v H Hv i Hi. rewrite arr_get_set.
  destruct (_ && _); [exact Hv | apply H; exact Hi].
Qed.

Lemma pow2_S : forall f : nat, 2 ^ Z.of_nat (S f) = 2 * 2 ^ Z.of_nat f.
Proof. intros f. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. Qed.

Lemma pow2_pos : forall f : nat, 1 <= 2 ^ Z.of_nat f.
Proof. intros f. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat f) ltac:(lia) ltac:(lia)). lia. Qed.

Lemma pq_down_rel : forall f g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc v k,
  brel t FC DL HP DP BC T hp dep blc -> HL < 573 -> 1 <= k <= HL ->
  pqr t HP HL -> 0 <= v < TM.tsize t ->
  HL < k * 2 ^ Z.of_nat f -> HL < k * 2 ^ Z.of_nat g ->
  let r := DT.pqdownheap_loop f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t v k (Z.shiftl k 1) in
  exists HP', DT.heap_set (fst r) (snd r) v = bt_upd s0 t FC DL HP' HL HM DP BC OL SL MC
    /\ brel t FC DL HP' DP BC T (RT.pq_down g T dep hp HL v k) dep blc
    /\ pqr t HP' HL.
Proof.
  induction f as [|f IH]; intros g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc v k H HL573 Hk Hpq Hv Hf Hg r.
  - cbn [Z.of_nat] in Hf. rewrite Z.pow_0_r in Hf. lia.
  - destruct g as [|g]; [cbn [Z.of_nat] in Hg; rewrite Z.pow_0_r in Hg; lia|].
    pose proof (tsize_le t) as Ht.
    rewrite pow2_S in Hf, Hg.
    subst r. cbn [DT.pqdownheap_loop RT.pq_down]. autorewrite with btupd.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. replace (k * 2) with (2 * k) by lia.
    destruct (Z.leb_spec (2 * k) HL) as [Hj|Hj].
    + assert (Hj1 : 1 <= 2 * k <= HL) by lia.
      rewrite <- (brel_hp_get _ _ _ _ _ _ _ _ _ _ (2 * k) H) by lia.
      set (j' := if (2 * k <? HL) && DT.smaller (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t
                                       (arr_get HP (2 * k + 1)) (arr_get HP (2 * k))
                 then 2 * k + 1 else 2 * k).
      assert (Ej : (if (2 * k <? HL) && RT.smaller T dep (hp (2 * k + 1)) (arr_get HP (2 * k)) then 2 * k + 1 else 2 * k) = j').
      { subst j'. destruct (Z.ltb_spec (2 * k) HL); cbn [andb]; [|reflexivity].
        rewrite <- (brel_hp_get _ _ _ _ _ _ _ _ _ _ (2 * k + 1) H) by lia.
        rewrite (smaller_rel s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc) by (first [exact H | apply Hpq; lia | lia]).
        reflexivity. }
      rewrite Ej.
      assert (Hj' : 2 * k <= j' <= HL /\ j' <= 2 * k + 1).
      { subst j'. destruct (Z.ltb_spec (2 * k) HL); cbn [andb]; [destruct (DT.smaller _ _ _ _)|]; lia. }
      rewrite <- (brel_hp_get _ _ _ _ _ _ _ _ _ _ j' H) by lia.
      rewrite (smaller_rel s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc) by (first [exact H | apply Hpq; lia | lia]).
      destruct (RT.smaller T dep v (arr_get HP j')).
      * cbn [fst snd]. autorewrite with btupd. exists (arr_set HP k v). split; [reflexivity|].
        split; [apply brel_hp_set; [exact H | lia] | apply pqr_set; assumption].
      * autorewrite with btupd.
        destruct (IH g s0 t FC DL (arr_set HP k (arr_get HP j')) HL HM DP BC OL SL MC T
                     (Base.zset hp k (arr_get HP j')) dep blc v j') as (HP' & E1 & E2 & E3).
        { apply brel_hp_set; [exact H | lia]. }
        { exact HL573. } { lia. }
        { apply pqr_set; [exact Hpq | apply Hpq; lia]. }
        { exact Hv. }
        { pose proof (pow2_pos f). nia. }
        { pose proof (pow2_pos g). nia. }
        replace (Z.shiftl j' 1) with (j' * 2 ^ 1) by (rewrite Z.shiftl_mul_pow2; lia).
        exists HP'. split; [|split; [|exact E3]].
        -- rewrite Z.shiftl_mul_pow2 in E1 by lia. exact E1.
        -- rewrite (brel_hp_get _ _ _ _ _ _ _ _ _ _ j' H) in E2 by lia.
           rewrite (brel_hp_get _ _ _ _ _ _ _ _ _ _ j' H) by lia. exact E2.
    + cbn [fst snd]. autorewrite with btupd. exists (arr_set HP k v). split; [reflexivity|].
      split; [apply brel_hp_set; [exact H | lia] | apply pqr_set; assumption].
Qed.

Lemma pqdownheap_rel : forall s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc k,
  brel t FC DL HP DP BC T hp dep blc -> HL < 573 -> 1 <= k <= HL -> pqr t HP HL ->
  exists HP', DT.pqdownheap (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t k
              = bt_upd s0 t FC DL HP' HL HM DP BC OL SL MC
    /\ brel t FC DL HP' DP BC T (RT.pqdownheap T dep hp HL k) dep blc
    /\ pqr t HP' HL.
Proof.
  intros s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc k H HL573 Hk Hpq.
  unfold DT.pqdownheap, RT.pqdownheap. autorewrite with btupd.
  pose proof (pq_down_rel 32 12 s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc (arr_get HP k) k H HL573 Hk Hpq
                ltac:(apply Hpq; lia) ltac:(cbn; lia) ltac:(cbn; lia)) as (HP' & E1 & E2 & E3).
  cbv zeta in E1.
  destruct (DT.pqdownheap_loop 32 _ t (arr_get HP k) k (Z.shiftl k 1)) as [s1 k1].
  cbn [fst snd] in E1. exists HP'. split; [exact E1|]. split; [|exact E3].
  rewrite <- (brel_hp_get _ _ _ _ _ _ _ _ _ _ k H) by lia. exact E2.
Qed.
