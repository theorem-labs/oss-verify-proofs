(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintBT.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeB1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeB2.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintBT () := "I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface4parrI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>DeflateTaintBT2AGI47Corelib4Init5Logic2or00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8sd_elemsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9TreeModel5tsizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=RefDeflSafeB14liveC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>DeflateTaintBT6AG_lenK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>DeflateTaintBT2BT3HR201C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel6bt_updC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel<bt_tree_lensK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega7EnvRing5PExpr01C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel:bt_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel:bt_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_depthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel8bt_depthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel;bt_heap_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_maxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel;bt_heap_maxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees8heap_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel7bt_heapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel:bt_opt_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel=bt_static_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>DeflateTaintBT2BT4h_l1C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9TreeModel9tree_lensC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>DeflateTaintBT2BT4h_l2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9TreeModel<tree_lens_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9TreeModel<tree_lens_dlC47Corelib4Init5Logic6eq_indI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>DeflateTaintBT2BT3HR200C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bl_countK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id01K47Corelib4Init5Logic3and01C47Corelib4Init5Logic7and_indK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_statusC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateCds_pending_buf_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_wrapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_gzheadC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_gzindexC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_methodC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_last_flushC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_maskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_window_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_ins_hC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_maskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_hash_shiftC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_match_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_prev_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateBds_match_availableC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_prev_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateCds_max_chain_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateAds_max_lazy_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_good_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_nice_matchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_d_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_bl_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_high_waterC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_self_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_window_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_prev_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_head_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateStateBds_pending_buf_blkC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_l_max_codeK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7tree_id03".
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition AG (P : Z -> Prop) (a b : arr) : Prop :=
  arr_len a = arr_len b /\ forall i, P i -> arr_get a i = arr_get b i.

Lemma AG_len P a b : AG P a b -> arr_len a = arr_len b.
Proof. intros [L _]; exact L. Qed.
Lemma AG_get P a b i : AG P a b -> P i -> arr_get a i = arr_get b i.
Proof. intros [_ H]; apply H. Qed.
Lemma AG_mono (P Q : Z -> Prop) a b : AG P a b -> (forall i, Q i -> P i) -> AG Q a b.
Proof. intros [L H] PQ. split; [exact L|]. intros i Qi. apply H, PQ, Qi. Qed.

Lemma AG_set P a b i v : AG P a b -> AG P (arr_set a i v) (arr_set b i v).
Proof.
  intros [L H]. split; [rewrite !arr_len_set; exact L|].
  intros j Pj. rewrite !arr_get_set. unfold arr_inb. rewrite <- L.
  destruct ((i =? j) && _); [reflexivity | apply H; exact Pj].
Qed.

Lemma AG_set_ext P a b i v : AG P a b -> 0 <= i < arr_len a -> AG (fun j => P j \/ j = i) (arr_set a i v) (arr_set b i v).
Proof.
  intros [L H] Hi. split; [rewrite !arr_len_set; exact L|].
  intros j Pj. rewrite !arr_get_set. unfold arr_inb. rewrite <- L.
  destruct (Z.eqb_spec i j) as [<-|NE]; cbn [andb].
  - replace ((0 <=? i) && (i <? arr_len a)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). reflexivity.
  - apply H. destruct Pj as [Pj| ->]; [exact Pj | congruence].
Qed.

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section BT.
Variable t : tree_id.
Local Notation E := (sd_elems t).
Local Notation TS := (tsize t).

Lemma E_TS : 19 <= E <= 286 /\ TS = 2 * E + 1 /\ TS <= 573.
Proof. destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; lia. Qed.

Record HR2 (V D : Z -> Prop) (x1 x2 : deflate_state) : Prop := {
  h_l1 : tree_lens x1;
  h_l2 : tree_lens x2;
  h_fc : AG (fun i => 0 <= i < E \/ V i) (tree_fc x1 t) (tree_fc x2 t);
  h_dl : AG D (tree_dl x1 t) (tree_dl x2 t);
  h_dp : AG V (ds_depth x1) (ds_depth x2);
  h_hl : ds_heap_len x2 = ds_heap_len x1;
  h_hm : ds_heap_max x2 = ds_heap_max x1;
  h_hp : forall j, live (ds_heap_len x1) (ds_heap_max x1) j -> heap_get x2 j = heap_get x1 j /\ V (heap_get x1 j);
  h_V : forall u, V u -> 0 <= u < TS;
  h_ol : ds_opt_len x2 = ds_opt_len x1;
  h_sl : ds_static_len x2 = ds_static_len x1 }.

Section Facts.
  Variable V : Z -> Prop.
Variable D : Z -> Prop.
Variable x1 : deflate_state.
Variable x2 : deflate_state.
  Hypothesis R : HR2 V D x1 x2.

  Lemma hr_Freq u : (0 <= u < E \/ V u) -> Freq x2 t u = Freq x1 t u.
  Proof. intros Hu. unfold Freq. symmetry. exact (AG_get _ _ _ u (h_fc _ _ _ _ R) Hu). Qed.
  Lemma hr_depth u : V u -> depth_get x2 u = depth_get x1 u.
  Proof. intros Hu. unfold depth_get. symmetry. exact (AG_get _ _ _ u (h_dp _ _ _ _ R) Hu). Qed.

  Lemma hr_heap j : live (ds_heap_len x1) (ds_heap_max x1) j -> heap_get x2 j = heap_get x1 j.
  Proof. intros Hj. exact (proj1 (h_hp _ _ _ _ R j Hj)). Qed.
  Lemma hr_heapV j : live (ds_heap_len x1) (ds_heap_max x1) j -> V (heap_get x1 j).
  Proof. intros Hj. exact (proj2 (h_hp _ _ _ _ R j Hj)). Qed.
  Lemma hr_smaller n m : V n -> V m -> smaller x2 t n m = smaller x1 t n m.
  Proof. intros Hn Hm. unfold smaller. rewrite !hr_Freq, !hr_depth by (first [right; assumption | assumption]). reflexivity. Qed.
  Lemma hr_hpl : arr_len (ds_heap x1) = 573 /\ arr_len (ds_heap x2) = 573.
  Proof.
    pose proof (h_l1 _ _ _ _ R) as L1. pose proof (h_l2 _ _ _ _ R) as L2. unfold tree_lens in L1, L2.
    split; [apply L1 | apply L2].
  Qed.
End Facts.

Lemma hs_opt_len s i v : ds_opt_len (heap_set s i v) = ds_opt_len s. Proof. reflexivity. Qed.
Lemma hs_static_len s i v : ds_static_len (heap_set s i v) = ds_static_len s. Proof. reflexivity. Qed.
Lemma hs_heap_len s i v : ds_heap_len (heap_set s i v) = ds_heap_len s. Proof. reflexivity. Qed.
Lemma hs_heap_max s i v : ds_heap_max (heap_set s i v) = ds_heap_max s. Proof. reflexivity. Qed.
Lemma hs_tree_fc s i v : tree_fc (heap_set s i v) t = tree_fc s t. Proof. destruct t; reflexivity. Qed.
Lemma hs_tree_dl s i v : tree_dl (heap_set s i v) t = tree_dl s t. Proof. destruct t; reflexivity. Qed.
Lemma hs_depth s i v : ds_depth (heap_set s i v) = ds_depth s. Proof. reflexivity. Qed.

Lemma HR2_heap_set V D x1 x2 j w :
  HR2 V D x1 x2 -> 0 <= j < 573 -> V w -> HR2 V D (heap_set x1 j w) (heap_set x2 j w).
Proof.
  intros R Hj Hw. pose proof (hr_hpl _ _ _ _ R) as [L1 L2].
  destruct R as [T1 T2 F DL DP HL HM HP HV OL SL].
  constructor.
  - apply tree_lens_heap_set, T1.
  - apply tree_lens_heap_set, T2.
  - rewrite !hs_tree_fc. exact F.
  - rewrite !hs_tree_dl. exact DL.
  - rewrite !hs_depth. exact DP.
  - rewrite !hs_heap_len. exact HL.
  - rewrite !hs_heap_max. exact HM.
  - intros i Hi. rewrite !hs_heap_len, !hs_heap_max in Hi. rewrite !heap_get_heap_set by lia.
    destruct (Z.eqb_spec j i) as [<-|NE]; [split; [reflexivity | exact Hw] | exact (HP i Hi)].
  - exact HV.
  - rewrite !hs_opt_len. exact OL.
  - rewrite !hs_static_len. exact SL.
Qed.

Lemma pqdownheap_loop_rel : forall f V D x1 x2 v k j,
  HR2 V D x1 x2 -> V v -> 1 <= k -> j = 2 * k -> ds_heap_len x1 <= 572 ->
  snd (pqdownheap_loop f x2 t v k j) = snd (pqdownheap_loop f x1 t v k j)
  /\ HR2 V D (fst (pqdownheap_loop f x1 t v k j)) (fst (pqdownheap_loop f x2 t v k j))
  /\ 1 <= snd (pqdownheap_loop f x1 t v k j) <= Z.max k (ds_heap_len x1)
  /\ ds_heap_len (fst (pqdownheap_loop f x1 t v k j)) = ds_heap_len x1
  /\ ds_heap_max (fst (pqdownheap_loop f x1 t v k j)) = ds_heap_max x1.
Proof.
  induction f as [|f IH]; intros V D x1 x2 v k j R Hv Hk Hj Hhl.
  - cbn [pqdownheap_loop fst snd]. split; [reflexivity|]. split; [exact R|]. split; [lia|]. split; reflexivity.
  - rewrite !pqdownheap_loop_S. rewrite (h_hl _ _ _ _ R).
    destruct (Z.leb_spec j (ds_heap_len x1)) as [Cj|Cj].
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact R|]. split; [lia|]. split; reflexivity. }
    cbv zeta.
    assert (Lj : live (ds_heap_len x1) (ds_heap_max x1) j) by (unfold live; lia).
    assert (Lj1 : j < ds_heap_len x1 -> live (ds_heap_len x1) (ds_heap_max x1) (j + 1)) by (unfold live; lia).
    rewrite (hr_heap _ _ _ _ R j Lj).
    set (j1 := if (j <? ds_heap_len x1) && smaller x1 t (heap_get x1 (j + 1)) (heap_get x1 j) then j + 1 else j).
    set (j2 := if (j <? ds_heap_len x1) && smaller x2 t (heap_get x2 (j + 1)) (heap_get x1 j) then j + 1 else j).
    assert (Ej : j2 = j1).
    { subst j1 j2. destruct (Z.ltb_spec j (ds_heap_len x1)) as [C|C]; cbn [andb]; [|reflexivity].
      rewrite (hr_heap _ _ _ _ R (j + 1) (Lj1 C)).
      rewrite (hr_smaller _ _ _ _ R) by (apply (hr_heapV _ _ _ _ R); auto). reflexivity. }
    rewrite Ej. clear j2 Ej.
    assert (Hj1 : j <= j1 <= ds_heap_len x1 /\ j1 <= j + 1 /\ live (ds_heap_len x1) (ds_heap_max x1) j1).
    { subst j1. destruct (Z.ltb_spec j (ds_heap_len x1)); cbn [andb]; [destruct (smaller _ _ _ _)|]; unfold live; lia. }
    clearbody j1. destruct Hj1 as (Hj1 & Hj1' & Lj').
    rewrite (hr_heap _ _ _ _ R j1 Lj').
    rewrite (hr_smaller _ _ _ _ R) by (first [exact Hv | apply (hr_heapV _ _ _ _ R); exact Lj']).
    destruct (smaller x1 t v (heap_get x1 j1)).
    { cbn [fst snd]. split; [reflexivity|]. split; [exact R|]. split; [lia|]. split; reflexivity. }
    pose proof (HR2_heap_set V D x1 x2 k (heap_get x1 j1) R ltac:(lia) (hr_heapV _ _ _ _ R j1 Lj')) as R1.
    specialize (IH V D (heap_set x1 k (heap_get x1 j1)) (heap_set x2 k (heap_get x1 j1)) v j1 (Z.shiftl j1 1) R1 Hv
                   ltac:(lia) ltac:(rewrite Z.shiftl_mul_pow2 by lia; lia)).
    rewrite !hs_heap_len, !hs_heap_max in IH. specialize (IH Hhl).
    destruct IH as (I1 & I2 & I3 & I4 & I5).
    split; [exact I1|]. split; [exact I2|].
    split; [lia|]. split; [exact I4 | exact I5].
Qed.

Lemma pqdownheap_rel V D x1 x2 k :
  HR2 V D x1 x2 -> 1 <= k <= ds_heap_len x1 -> ds_heap_len x1 <= 572 ->
  HR2 V D (pqdownheap x1 t k) (pqdownheap x2 t k)
  /\ ds_heap_len (pqdownheap x1 t k) = ds_heap_len x1 /\ ds_heap_max (pqdownheap x1 t k) = ds_heap_max x1.
Proof.
  intros R Hk Hhl. unfold pqdownheap.
  assert (Lk : live (ds_heap_len x1) (ds_heap_max x1) k) by (unfold live; lia).
  rewrite (hr_heap _ _ _ _ R k Lk).
  pose proof (pqdownheap_loop_rel 32 V D x1 x2 (heap_get x1 k) k (Z.shiftl k 1) R (hr_heapV _ _ _ _ R k Lk)
                ltac:(lia) ltac:(rewrite Z.shiftl_mul_pow2 by lia; lia) Hhl) as (I1 & I2 & I3 & I4 & I5).
  destruct (pqdownheap_loop 32 x1 t (heap_get x1 k) k (Z.shiftl k 1)) as [y1 k1].
  destruct (pqdownheap_loop 32 x2 t (heap_get x1 k) k (Z.shiftl k 1)) as [y2 k2].
  cbn [fst snd] in I1, I2, I3, I4, I5. subst k2.
  split; [| unfold heap_set; dsred; split; [exact I4 | exact I5]].
  apply HR2_heap_set; [exact I2 | lia | exact (hr_heapV _ _ _ _ R k Lk)].
Qed.

Lemma pqdownheap_loop_out_cells : forall f x v k j,
  1 <= k -> j = 2 * k ->
  (forall i, ~ (1 <= i <= ds_heap_len x) -> heap_get (fst (pqdownheap_loop f x t v k j)) i = heap_get x i)
  /\ 1 <= snd (pqdownheap_loop f x t v k j) <= Z.max k (ds_heap_len x).
Proof.
  induction f as [|f IH]; intros x v k j Hk Hj; [cbn [pqdownheap_loop fst snd]; split; [intros; reflexivity | lia]|].
  rewrite pqdownheap_loop_S. destruct (Z.leb_spec j (ds_heap_len x)) as [Cj|Cj]; [| cbn [fst snd]; split; [intros; reflexivity | lia]]. cbv zeta.
  set (j1 := if _ && _ then j + 1 else j).
  assert (Hj1 : j <= j1 <= j + 1 /\ j1 <= ds_heap_len x) by (subst j1; destruct (Z.ltb_spec j (ds_heap_len x)); cbn [andb]; [destruct (smaller _ _ _ _)|]; lia). clearbody j1.
  destruct (smaller x t v (heap_get x j1)); [cbn [fst snd]; split; [intros; reflexivity | lia]|].
  destruct (IH (heap_set x k (heap_get x j1)) v j1 (Z.shiftl j1 1) ltac:(lia) ltac:(rewrite Z.shiftl_mul_pow2 by lia; lia)) as [O K].
  rewrite hs_heap_len in O, K. split; [| lia].
  intros i Hi. rewrite (O i Hi).
  unfold heap_get, heap_set. dsred. rewrite arr_get_set. destruct (Z.eqb_spec k i) as [<-|N]; [exfalso; lia|]. reflexivity.
Qed.
Lemma pqdownheap_out_cells : forall x k i,
  1 <= k <= ds_heap_len x -> ~ (1 <= i <= ds_heap_len x) -> arr_get (ds_heap (pqdownheap x t k)) i = arr_get (ds_heap x) i.
Proof.
  intros x k i Hk Hi. unfold pqdownheap.
  destruct (pqdownheap_loop_out_cells 32 x (heap_get x k) k (Z.shiftl k 1) ltac:(lia) ltac:(rewrite Z.shiftl_mul_pow2 by lia; lia)) as [O K].
  destruct (pqdownheap_loop 32 x t (heap_get x k) k (Z.shiftl k 1)) as [y k'] eqn:EL. cbn [fst snd] in O, K.
  unfold heap_get in O |- *. unfold heap_set. dsred. rewrite arr_get_set. destruct (Z.eqb_spec k' i) as [<-|N]; [exfalso; lia | exact (O i Hi)].
Qed.

Section Flat.
Variable s1 : deflate_state.
Variable s2 : deflate_state.
Hypothesis TL1 : tree_lens s1.
Hypothesis TL2 : tree_lens s2.
Local Notation U1 := (bt_upd s1 t).
Local Notation U2 := (bt_upd s2 t).

Lemma HR2_U V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 :
  arr_len HP1 = 573 -> arr_len HP2 = 573 -> arr_len DP1 = 573 -> arr_len BC1 = 16 -> arr_len BC2 = 16 ->
  AG (fun i => 0 <= i < E \/ V i) FC1 FC2 -> arr_len FC1 = TS -> AG D DL1 DL2 -> arr_len DL1 = TS -> AG V DP1 DP2 ->
  (forall j, live HL HM j -> arr_get HP2 j = arr_get HP1 j /\ V (arr_get HP1 j)) ->
  (forall u, V u -> 0 <= u < TS) ->
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2).
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateTaintBT ()) [] "p%1p%2p'2g0000S10p-0i201xpB1120Q10p-0pB1000g000NS11Q11g001aS12Q10O1Q12Q10O1Q12Q10O1Q11Q11Q12Q10O1Q11Q12Q10O1Q10Q10Q10Q10Q10Q10g0035S13Q10g003OS14Q10f=O2g004fS15g005DS16g005iS17Q16Q16Q16Q16Q17Q17Q17g006NS18O1O1S19O1S1:O1O1O1O1O1O1O1S1;O3Q13Q10Q14Q10f9O2Q1;O3Q13Q10Q14Q10f>O2S1<Q1;O3Q13Q10Q1<Q15Q17Q1:O1O1S1=O3Q13Q10Q14Q10f:O2Q1=O3g0073S1>Q10g008MS1?g008gS1@g009BS1Ag009^S1Bf0O2g00:<S1Cf0g00:Xp,1tO1O2O2S1DfGf0O1O2i211ipB0121fDf?O3Q13Q10Q14Q10fEO2S1Eg00<6S1Fp,1tO1O3Q1>fGfEf@O3Q13Q10Q14Q10fFO2S1GQ1Fp,1tO1O3Q1>fJfEf@O3Q10g00=NS1Hf@f?f0O3Q1@Q13Q10g00>iS1IQ10fDf1O3Q1IQ10fIf1O3S1JO3fMQ1JO1O2pB1000i221jpB1122Q10fMf0O1Q1@Q1AQ1Bf1O2Q1Cf1Q1Fp,1tO1O2O2pB1000i231upB1123g00@@S1KQ10Q1?Q1DfNf0O1O2pB0121fKfFf6O4Q13Q10Q14Q10fKO2Q1GO3S1LQ1KfMfKfFf5O4Q1LQ1KfOfJfEf4O4Q13Q10Q14Q10fJO2S1MQ1EO3g00A^fPfOg00C>S1Np,2s1p,1tfNfMfLfDfCfKfJfBfAf@O<S1OQ1Np,2s2p,1tfIfHfGfDfCfFfEfBfAf?O<S1Pg00D\S1Qp,2s1p,1tfNfMfLfDfCfKfJfBfAf@p,3TL1f8f6f>f<f;OBQ1Qp,2s2p,1tfIfHfGfDfCfFfEfBfAf?p,3TL2Q10Q10Q10g00F@S1Rg00F`S1Sg00GLS1Tg00H8S1UQ10g00HaS1VQ10g00IJS1WQ1Wg00IiS1XO1O1O2S1YQ1UQ10g00JHS1ZQ10g00K1Q10g00KRQ18O1O2S1[Q1VQ10Q1WQ1XO1O2S1\O3Q1VQ10Q1XO2S1]O3O3g00L0S1^O2Q1RQ1SQ1TQ1UQ10Q1ZQ10Q1[Q1YO3Q1UQ10Q1\Q1]O3O3Q1^O2g00L\Q1SO1O3O3S1_g00M<S1`Q1SO1g00M\S1aQ10Q1aQ10Q1aQ10g00N:S1bQ10f3O2f3g00NXS1cQ10O1O4S1df2Q1cQ10O1O4f1Q1cQ10O1O4g00O6S1eQ10O1g00OTS1fg00P8S1gQ10O1g00PcS1hg00QBS1iQ1ig00QbS1jg00RBS1kQ1gQ10O1Q1hQ1iQ1iQ1jg00RfS1lQ10g00SQS1mQ10Q1:O2S1ng00T4S1oQ1mQ10Q18O2S1pO4g00T[S1qO7g00U;S1rQ1iO1Q1fQ1gQ10O1Q1hQ1iQ1iQ1jQ1kQ1gQ10O1Q1hQ1iQ1iQ1jQ1lQ10Q1nQ1oQ1mQ10Q17Q18O1O2S1sO4Q1qO7Q1rQ1iO1Q1kQ1gQ10O1Q1hQ1iQ1iQ1jQ1lQ10Q1pQ1oQ1sO4Q1qO7S1tO8O8g00U]Q1gQ10O1Q1jO2S1ug00V?f0f2g00W1S1vg00WKS1wg00WkS1xO2Q13Q1wg00XKf0f2O2Q1xO3dg00Y7Q10Q1Bf1O3O4S1yi244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__x2pB0128i294__x3pB0129Q10Q10Q10Q13Q10f2f0O3Q13Q10f3f2O3Q13Q10f2f3O3pB1000pB1000pB1127pB1128pB1129S1zf0Q14Q10fOO2Q1Fp,1tO1Q1Mf3f9O5i2:7__arithpB212:Q10Q10Q10Q1_Q1`Q1SO1Q1aQ10Q1bQ10f2O2S1{f1Q1aQ10Q1df3Q1cQ10O1O4O4Q1eQ10O1Q1fQ1gQ10O1Q1hQ1iQ1iQ1jQ1kQ1gQ10O1Q1hQ1iQ1iQ1jQ1lQ10Q1mQ10Q16Q19O1O2S1|Q1oQ1pO4Q1qO7Q1rQ1iO1Q1fQ1gQ10O1Q1hQ1iQ1iQ1jQ1kQ1gQ10O1Q1hQ1iQ1iQ1jQ1lQ10Q1|Q1oQ1sO4Q1qO7Q1rQ1iO1Q1tO8O8Q1uQ1ypB2124pB2125pB2126pB0127pB0128pB0129Q1zf0Q14Q10fNO2Q1Fp,1tO1Q14Q10fIO2f2f7O5pB212:f=Q10Q10Q1_Q1`Q1SO1Q1aQ10Q1aQ10Q1{f2Q1cQ10O1O4f1Q1cQ10O1O4Q1eQ10O1Q1fQ1gQ10O1Q1hQ1iQ1iQ1jQ1kQ1gQ10O1Q1hQ1iQ1iQ1jQ1lQ10Q1mQ10Q19O2S1}Q1oQ1pO4Q1qO7Q1rQ1iO1Q1fQ1gQ10O1Q1hQ1iQ1iQ1jQ1kQ1gQ10O1Q1hQ1iQ1iQ1jQ1lQ10Q1}Q1og00YVQ10Q1;O2S1~O4Q1qO7Q1rQ1iO1Q1kQ1gQ10O1Q1hQ1iQ1iQ1jQ1lQ10Q1pQ1oQ1~O4Q1qO7O8O8Q1uQ1ypB2124pB2125pB2126pB0127pB0128Q10Q10Q13Q10f1f0O3Q13Q10f2Q1;O3S20Q20pB1000pB1000pB1127pB1128f0Q14Q10fLO2Q14Q10fGO2f1f=O4pB212:f:OBg00Z9S21Q11fNQ11Q1>Q10Q1?Q1DfRf0O1O2pB0121S22f0g00ZWS23Q1Np,2s2p,1tfJfIfHfEfDfGfFfCfBf@O<S24p,1tO2O3i2;1apB012;Q21Q11fIQ11Q1>Q22fOf0O3pB012;f9Q23Q1Pp,1tO2g00\4S25p,2s2p,1tfIfHfGfDfCfFfEfBfAf?O<O6Q23Q1Op,1tO2Q25p,2s1p,1tfNfMfLfDfCfKfJfBfAf@O<O6Q21Q11fMQ11Q1>fPf0g00]VS26Q24p,1tO2O3pB012;Q21Q11fHQ11Q1>fPfNf0O3pB012;f7Q26Q1Pp,1tO2g00_3S27p,2s2p,1tfIfHfGfDfCfFfEfBfAf?O<O6Q26Q1Op,1tO2Q27p,2s1p,1tfNfMfLfDfCfKfJfBfAf@O<O6Q21Q11fKQ11Q1>fQf0g00`US28Q24O1O3pB012;Q21Q11fFQ11Q1>fQfLf0O3pB012;f5Q28Q1PO1g00b3S29p,2s2p,1tfIfHfGfDfCfFfEfBfAf?O<O6Q28Q1OO1Q29p,2s1p,1tfNfMfLfDfCfKfJfBfAf@O<O6Q21Q10fDQ10Q13Q10f0g00cSS2:Q1Np,2s1p,1tfOfNfMfEfDfLfKfCfBfAO<S2;O1O3i2<1zpB012<Q21Q10fDQ10Q13Q10fEf0O3pB012<Q1vQ10fDO2Q2:Q1OO1S2<g00e4S2=p,2s1p,1tfNfMfLfDfCfKfJfBfAf@O<S2>O6Q2:Q1PO1Q2=p,2s2p,1tfIfHfGfDfCfFfEfBfAf?O<O6Q21Q10fCQ10Q13Q10f0g00fWS2?Q2;O1O3pB012<Q21Q10fCQ10Q13Q10fDf0O3pB012<Q1vQ10fCO2Q2?Q1OO1S2@g00h8S2Ap,2s1p,1tfNfMfLfDfCfKfJfBfAf@O<S2BO6Q2?Q1PO1Q2Ap,2s2p,1tfIfHfGfDfCfFfEfBfAf?O<O6Q21Q10fCQ10Q10Q1HQ2:Q1Np,2s1p,1tfPfOfNfFfEfMfLfDfCfBO<S2CO1f1f0O3Q1@Q13Q10g00i[S2DQ1Np,2s2p,1tfLfKfJfGfFfIfHfEfDfBO<f1O2Q2DQ1Np,2s1p,1tfQfPfOfGfFfNfMfEfDfCO<S2Ef1O2S2FO3fSQ2FO1O2S2GpB1000pB1122pB012<Q21Q10fDQ10Q10Q1Hf1fEf0O3Q2GpB1000pB1122pB012<Q10Q1HfEfDf0O3Q21Q11fIQ11Q1@Q13Q10Q1IQ10f0f2O3S2HQ1IQ10g00k2S2IQ2EO1f2O3S2JO3fSQ2JO1O2pB012;Q21Q11fNQ11Q1@Q13Q10Q1IQ10fJf2O3Q2HO3fSQ2HO1O2pB012;f6f1f0O2Q2IQ2CO1g00lOS2Kp,2s1p,1tfPfOfNfFfEfMfLfDfCfBO<O6Q2IQ1Np,2s2p,1tfKfJfIfFfEfHfGfDfCfAO<S2LO1Q2Kp,2s2p,1tfKfJfIfFfEfHfGfDfCfAO<O6Q1@Q13Q10Q2DQ2Lf1O2Q2DQ2Cf1O2S2MO3fRQ2MO1O2ei2=2HjpB012=pB0122Q2<Q2>O6Q2@Q2BO6f3Q21Q10fBQ10Q13Q10f0g00mnS2NQ2;O1O3pB012<Q21Q10fBQ10Q13Q10fCf0O3pB012<Q1vQ10fBO2Q2NQ1OO1g00oNS2Op,2s1p,1tfNfMfLfDfCfKfJfBfAf@O<O6Q2NQ1PO1Q2Op,2s2p,1tfIfHfGfDfCfFfEfBfAf?O<O6Q21Q10fAQ10Q13Q10f0g0110S2PQ2;O1O3pB012<Q21Q10fAQ10Q13Q10fBf0O3pB012<Q1vQ10fAO2Q2PQ1OO1g012SS2Qp,2s1p,1tfNfMfLfDfCfKfJfBfAf@O<O6Q2PQ1PO1Q2Qp,2s2p,1tfIfHfGfDfCfFfEfBfAf?O<O6O?i2>4LDP2pB212>i2?4LDL2pB212?i2@4LFC2pB212@i2A2HVpB012Ai2B2HHpB012Bi2C3ADPpB012Ci2D3LDLpB012Di2E3ADLpB012Ei2F3LFCpB012Fi2G3AFCpB012Gi2H4LBC2pB012Hi2I4LBC1pB012Ii2J4LDP1pB012Ji2K4LHP2pB012Ki2L4LHP1pB012Li2M3MC2pB012Mi2N3MC1pB012Ni2O2SLpB012Oi2P2OLpB012Pi2Q2HMpB012Qi2R2HLpB012Ri2S3BC2pB012Si2T3DP2pB012Ti2U3HP2pB012Ui2V3DL2pB012Vi2W3FC2pB012Wi2X3BC1pB012Xi2Y3DP1pB012Yi2Z3HP1pB012Zi2[3DL1pB012[i2\3FC1pB012\i2]1DpB012]i2^1VpB012^o").
Qed.

Lemma HR2_ext V V' D D' x1 x2 :
  HR2 V D x1 x2 -> (forall u, V u <-> V' u) -> (forall u, D u <-> D' u) -> HR2 V' D' x1 x2.
Proof.
  intros R HV HD. destruct R as [T1 T2 F DL DP HL HM HP RV OL SL]. constructor; try assumption.
  - eapply AG_mono; [exact F|]. intros i [Hi|Hi]; [left; exact Hi | right; apply HV; exact Hi].
  - eapply AG_mono; [exact DL|]. intros i Hi; apply HD; exact Hi.
  - eapply AG_mono; [exact DP|]. intros i Hi; apply HV; exact Hi.
  - intros j Hj. destruct (HP j Hj) as [A B]. split; [exact A | apply HV; exact B].
  - intros u Hu. apply RV. apply HV. exact Hu.
Qed.

Section UFacts.
  Variable V : Z -> Prop.
Variable D : Z -> Prop.
Variable FC1 : arr.
Variable DL1 : arr.
Variable HP1 : arr.
Variable DP1 : arr.
Variable BC1 : arr.
Variable FC2 : arr.
Variable DL2 : arr.
Variable HP2 : arr.
Variable DP2 : arr.
Variable BC2 : arr.
Variable HL : Z.
Variable HM : Z.
Variable OL : Z.
Variable SL : Z.
Variable MC1 : Z.
Variable MC2 : Z.
  Hypothesis R : HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2).
  Lemma hu_fc : AG (fun i => 0 <= i < E \/ V i) FC1 FC2.
  Proof. pose proof (h_fc _ _ _ _ R) as X. autorewrite with btupd in X. exact X. Qed.
  Lemma hu_dl : AG D DL1 DL2.
  Proof. pose proof (h_dl _ _ _ _ R) as X. autorewrite with btupd in X. exact X. Qed.
  Lemma hu_dp : AG V DP1 DP2.
  Proof. pose proof (h_dp _ _ _ _ R) as X. autorewrite with btupd in X. exact X. Qed.
  Lemma hu_hp : forall j, live HL HM j -> arr_get HP2 j = arr_get HP1 j /\ V (arr_get HP1 j).
  Proof. pose proof (h_hp _ _ _ _ R) as X. unfold heap_get in X. autorewrite with btupd in X. exact X. Qed.
  Lemma hu_V : forall u, V u -> 0 <= u < TS.
  Proof. exact (h_V _ _ _ _ R). Qed.
  Lemma hu_lens : arr_len FC1 = TS /\ arr_len FC2 = TS /\ arr_len DL1 = TS /\ arr_len DL2 = TS
                  /\ arr_len HP1 = 573 /\ arr_len HP2 = 573 /\ arr_len DP1 = 573 /\ arr_len DP2 = 573
                  /\ arr_len BC1 = 16 /\ arr_len BC2 = 16.
  Proof.
    ltac2:(KReplay.run1 (kr_t_DeflateTaintBT ()) [] "p%1p%2p%3p%4p'2g0148p,1Vp,1Dg00C>S10p,2s1p,1tp,3FC1p,3DL1p,3HP1p,2HLp,2HMp,3DP1p,3BC1p,2OLp,2SLp,3MC1O<S11Q10p,2s2p,1tp,3FC2p,3DL2p,3HP2p,2HLp,2HMp,3DP2p,3BC2p,2OLp,2SLp,3MC2O<S12p,1RO5g015WS13Q11O1g0173p,1Vp,1DQ11Q12p,1RO5Q13Q12O1g018RS14Q11p,1tf1O3g0035S15g0000S16g003OS17Q16g00ZWS18Q11p,1tO2S19O2g00<6S1:p,1tO1O3g01:1S1;Q11p,1tf2O3Q15Q16Q17Q16g00]VS1<Q11p,1tO2S1=O2Q1:p,1tO1O3Q14Q12p,1tf2O3Q15Q16Q17Q16Q18Q12p,1tO2S1>O2Q1:p,1tO1O3Q1;Q12p,1tf3O3Q15Q16Q17Q16Q1<Q12p,1tO2S1?O2Q1:p,1tO1O3g01;PS1@g000NS1AQ19Q1AQ15Q16Q17Q16f0O2Q1:p,1tO1O3i201apB0120S1Bf3p,3FC1g00\4S1Cp,2s1p,1tp,3FC1p,3DL1p,3HP1p,2HLp,2HMp,3DP1p,3BC1p,2OLp,2SLp,3MC1O<O6Q15Q16Q17Q16p,3FC1O2S1DQ1:p,1tO1O3Q1@Q1AQ1=Q1Bf3p,3DL1g00_3S1Ep,2s1p,1tp,3FC1p,3DL1p,3HP1p,2HLp,2HMp,3DP1p,3BC1p,2OLp,2SLp,3MC1O<O6Q15Q16Q17Q16p,3DL1O2S1FQ1:p,1tO1O3Q1@Q1AQ1>Q1Bf3p,3FC2Q1Cp,2s2p,1tp,3FC2p,3DL2p,3HP2p,2HLp,2HMp,3DP2p,3BC2p,2OLp,2SLp,3MC2O<O6Q15Q16Q17Q16p,3FC2O2S1GQ1:p,1tO1O3Q1@Q1AQ1?Q1Bf3p,3DL2Q1Ep,2s2p,1tp,3FC2p,3DL2p,3HP2p,2HLp,2HMp,3DP2p,3BC2p,2OLp,2SLp,3MC2O<O6Q15Q16Q17Q16p,3DL2O2S1HQ1:p,1tO1O3p,1tg01;lS1IQ1Ig01=KS1Jp,1Vp,1DQ10p,2s1f0p,3FC1p,3DL1p,3HP1p,2HLp,2HMp,3DP1p,3BC1p,2OLp,2SLp,3MC1O<Q10p,2s2f0p,3FC2p,3DL2p,3HP2p,2HLp,2HMp,3DP2p,3BC2p,2OLp,2SLp,3MC2O<O4g008gS1KQ15Q16Q17Q16g01>kS1LQ10p,2s1f1p,3FC1p,3DL1p,3HP1p,2HLp,2HMp,3DP1p,3BC1p,2OLp,2SLp,3MC1O<S1MO1O2g004fS1Ng005DS1Og005iS1PQ1OQ1OQ1OQ1OQ1PQ1PQ1Pg006NS1QO1O1S1RO1S1SO1O1O1O1O1O1O1S1TO3Q1KQ15Q16Q17Q16g01@PS1UQ1MO1O2Q1TO3Q1KQ15Q16Q17Q16g01B5S1VQ1MO1O2Q1NQ1OQ1PQ1OQ1OQ1OQ1QO1O1O1O1O1O1S1WO3Q1KQ15Q16Q17Q16g01CZS1XQ1MO1O2Q1WO3Q1KQ15Q16Q17Q16g01E?S1YQ1MO1O2Q1NQ1OQ1OQ1OQ1RO1O1O1O1S1ZO3Q1KQ15Q16Q17Q16g01FbS1[Q1MO1O2Q1ZO3Q1KQ15Q16Q17Q16g01HES1\Q1MO1O2Q1NQ1PQ1SO1O1S1]O3Q1KQ15Q16Q17Q16g00k2S1^Q1MO1O2Q1TO3Q15Q16Q17Q16g00`US1_Q1MO1O2Q1TO3O2O2O2O2O2O2O2O2Q1KQ15Q16Q17Q16Q1LQ10p,2s2f2p,3FC2p,3DL2p,3HP2p,2HLp,2HMp,3DP2p,3BC2p,2OLp,2SLp,3MC2O<S1`O1O2Q1TO3Q1KQ15Q16Q17Q16Q1UQ1`O1O2Q1TO3Q1KQ15Q16Q17Q16Q1VQ1`O1O2Q1WO3Q1KQ15Q16Q17Q16Q1XQ1`O1O2Q1WO3Q1KQ15Q16Q17Q16Q1YQ1`O1O2Q1ZO3Q1KQ15Q16Q17Q16Q1[Q1`O1O2Q1ZO3Q1KQ15Q16Q17Q16Q1\Q1`O1O2Q1]O3Q1KQ15Q16Q17Q16Q1^Q1`O1O2Q1TO3Q15Q16Q17Q16Q1_Q1`O1O2Q1TO3O2O2O2O2O2O2O2O2Q15Q16Q1DQ1:f3O1O3Q15Q16Q1FQ1:f4O1O3Q15Q16Q1GQ1:f5O1O3Q15Q16Q1HQ1:f6O1O3Q1KQ15Q16Q1DQ1:f7O1O3Q1KQ15Q16Q1GQ1:f7O1O3Q1KQ15Q16Q1FQ1:f7O1O3Q1KQ15Q16Q1HQ1:f7O1O3Q1KQ15Q16Q17Q16p,3HP1O2Q1TO3S1aQ1KQ15Q16Q17Q16p,3HP2O2Q1TO3S1bQ1KQ15Q16Q17Q16p,3DP1O2Q1TO3S1cQ1KQ15Q16Q17Q16p,3DP2O2Q1TO3S1dQ1KQ15Q16Q17Q16p,3BC1O2Q1]O3S1eQ15Q16Q17Q16p,3BC2O2Q1]O3S1fO2S1gO2S1hO2S1iO2S1jO2S1kO2O2O2O2i212B2pB1121i222B1pB1122i232A2pB1123i242A1pB1124i251BpB1125i261ApB1126i271RpB1127f0Q1Jp,1Vp,1DQ10p,2s1g01IfS1lp,3FC1p,3DL1p,3HP1p,2HLp,2HMp,3DP1p,3BC1p,2OLp,2SLp,3MC1O<S1mQ10p,2s2Q1lp,3FC2p,3DL2p,3HP2p,2HLp,2HMp,3DP2p,3BC2p,2OLp,2SLp,3MC2O<S1nO4Q1KQ15Q16Q17Q16Q1LQ1mO1O2Q1TO3Q1KQ15Q16Q17Q16Q1UQ1mO1O2Q1TO3Q1KQ15Q16Q17Q16Q1VQ1mO1O2Q1WO3Q1KQ15Q16Q17Q16Q1XQ1mO1O2Q1WO3Q1KQ15Q16Q17Q16Q1YQ1mO1O2Q1ZO3Q1KQ15Q16Q17Q16Q1[Q1mO1O2Q1ZO3Q1KQ15Q16Q17Q16Q1\Q1mO1O2Q1]O3Q1KQ15Q16Q17Q16Q1^Q1mO1O2Q1TO3Q15Q16Q17Q16Q1_Q1mO1O2Q1TO3O2O2O2O2O2O2O2O2Q1KQ15Q16Q17Q16Q1LQ1nO1O2Q1TO3Q1KQ15Q16Q17Q16Q1UQ1nO1O2Q1TO3Q1KQ15Q16Q17Q16Q1VQ1nO1O2Q1WO3Q1KQ15Q16Q17Q16Q1XQ1nO1O2Q1WO3Q1KQ15Q16Q17Q16Q1YQ1nO1O2Q1ZO3Q1KQ15Q16Q17Q16Q1[Q1nO1O2Q1ZO3Q1KQ15Q16Q17Q16Q1\Q1nO1O2Q1]O3Q1KQ15Q16Q17Q16Q1^Q1nO1O2Q1TO3Q15Q16Q17Q16Q1_Q1nO1O2Q1TO3O2O2O2O2O2O2O2O2Q15Q16Q1DQ1:Q1lO1O3S1oQ15Q16Q1FQ1:Q1lO1O3S1pQ15Q16Q1GQ1:Q1lO1O3S1qQ15Q16Q1HQ1:Q1lO1O3S1rg01KES1sQ1oQ1KQ1qQ1KQ1pQ1KQ1rQ1kO2S1tO2S1uO2S1vf3Q1sQ1qQ1uf1Q1sQ1pQ1tf2Q1sQ1rQ1kf0Q1sQ1aQ1jg01K`S1wQ15Q16Q17Q16Q1Lg01L=S1xg01MbS1yp,2s1O1g01OAS1zp,2s1O1g01PeS1{p,2s1O1g01RNS1|p,2s1O1g01T2S1}p,2s1O1g01URS1~p,2s1O1g01VoS20p,2s1O1g01XNS21p,2s1O1g01YnS22p,2s1O1g01[MS23p,2s1O1g01]0S24p,2s1O1g01^OS25p,2s1O1g01_nS26p,2s1O1g01aMS27p,2s1O1g01blS28p,2s1O1g01dPS29p,2s1O1g01emS2:p,2s1O1g01gJS2;p,2s1O1g01hhS2<p,2s1O1g01jJS2=p,2s1O1g01klS2>p,2s1O1g01mNS2?p,2s1O1g01o1S2@p,2s1O1g020US2Ap,2s1O1g022:S2Bp,2s1O1g023]S2Cp,2s1O1g025ES2Dp,2s1O1g026fS2Ep,2s1O1g028JS2Fp,2s1O1g029lS2Gp,2s1O1g02;PS2Hp,2s1O1g02=9S2Ip,2s1O1g02>`S2Jp,2s1O1g02@>S2Kp,2s1O1g02A_S2Lp,2s1O1g02CBS2Mp,2s1O1p,3FC1p,3DL1Q1Vp,2s1O1Q1Xp,2s1O1Q1Yp,2s1O1Q1[p,2s1O1p,3MC1g02DeS2Np,2s1O1g02FHS2Op,2s1O1p,3BC1p,3HP1p,2HLp,2HMp,3DP1g02GlS2Pp,2s1O1g02IPS2Qp,2s1O1g02K1S2Rp,2s1O1p,2OLp,2SLg02LQS2Sp,2s1O1g02N1S2Tp,2s1O1g02OPS2Up,2s1O1g02PoS2Vp,2s1O1g02RPS2Wp,2s1O1g02T3S2Xp,2s1O1g02UTS2Yp,2s1O1g02W7S2Zp,2s1O1g02XXS2[p,2s1O1g02Z9S2\p,2s1O1g02[aS2]p,2s1O1OrS2^O1O2Q1TO3S2_Q1KQ15Q16Q17Q16Q1UQ2^O1O2Q1TO3S2`Q1KQ15Q16Q17Q16Q1VQ2^O1O2Q1WO3S2aQ1KQ15Q16Q17Q16Q1XQ2^O1O2Q1WO3S2bQ1KQ15Q16Q17Q16Q1YQ2^O1O2Q1ZO3S2cQ1KQ15Q16Q17Q16Q1[Q2^O1O2Q1ZO3S2dQ1KQ15Q16Q17Q16Q1\Q2^O1O2Q1]O3S2eQ1KQ15Q16Q17Q16Q1^Q2^O1O2Q1TO3S2fQ15Q16Q17Q16Q1_Q2^O1O2Q1TO3S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nQ1aQ2_Q2nQ1wQ15Q16Q17Q16Q1LQ1xQ1yp,2s2O1Q1zp,2s2O1Q1{p,2s2O1Q1|p,2s2O1Q1}p,2s2O1Q1~p,2s2O1Q20p,2s2O1Q21p,2s2O1Q22p,2s2O1Q23p,2s2O1Q24p,2s2O1Q25p,2s2O1Q26p,2s2O1Q27p,2s2O1Q28p,2s2O1Q29p,2s2O1Q2:p,2s2O1Q2;p,2s2O1Q2<p,2s2O1Q2=p,2s2O1Q2>p,2s2O1Q2?p,2s2O1Q2@p,2s2O1Q2Ap,2s2O1Q2Bp,2s2O1Q2Cp,2s2O1Q2Dp,2s2O1Q2Ep,2s2O1Q2Fp,2s2O1Q2Gp,2s2O1Q2Hp,2s2O1Q2Ip,2s2O1Q2Jp,2s2O1Q2Kp,2s2O1Q2Lp,2s2O1Q2Mp,2s2O1p,3FC2p,3DL2Q1Vp,2s2O1Q1Xp,2s2O1Q1Yp,2s2O1Q1[p,2s2O1p,3MC2Q2Np,2s2O1Q2Op,2s2O1p,3BC2p,3HP2p,2HLp,2HMp,3DP2Q2Pp,2s2O1Q2Qp,2s2O1Q2Rp,2s2O1p,2OLp,2SLQ2Sp,2s2O1Q2Tp,2s2O1Q2Up,2s2O1Q2Vp,2s2O1Q2Wp,2s2O1Q2Xp,2s2O1Q2Yp,2s2O1Q2Zp,2s2O1Q2[p,2s2O1Q2\p,2s2O1Q2]p,2s2O1OrS2oO1O2Q1TO3S2pQ1KQ15Q16Q17Q16Q1UQ2oO1O2Q1TO3S2qQ1KQ15Q16Q17Q16Q1VQ2oO1O2Q1WO3S2rQ1KQ15Q16Q17Q16Q1XQ2oO1O2Q1WO3S2sQ1KQ15Q16Q17Q16Q1YQ2oO1O2Q1ZO3S2tQ1KQ15Q16Q17Q16Q1[Q2oO1O2Q1ZO3S2uQ1KQ15Q16Q17Q16Q1\Q2oO1O2Q1]O3S2vQ1KQ15Q16Q17Q16Q1^Q2oO1O2Q1TO3S2wQ15Q16Q17Q16Q1_Q2oO1O2Q1TO3S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30Q1aQ2pQ30Q1wQ2`Q2mQ1aQ2`Q2mQ1wQ2qQ2~Q1aQ2qQ2~Q1wQ2aQ2lQ1aQ2aQ2lQ1wQ2rQ2}Q1aQ2rQ2}Q1wQ2bQ2kQ1aQ2bQ2kQ1wQ2sQ2|Q1aQ2sQ2|Q1wQ2cQ2jQ1aQ2cQ2jQ1wQ2tQ2{Q1aQ2tQ2{Q1wQ2dQ2iQ1aQ2dQ2iQ1wQ2uQ2zQ1aQ2uQ2zQ1wQ2eQ2hQ1aQ2eQ2hQ1wQ2vQ2yQ1aQ2vQ2yQ1wQ2fQ2gQ1aQ2fQ2gQ1wQ2wQ2xQ1aQ2wQ2xf3i283H17pB0128i293H14pB0129f2O5i2:3H16pB012:i2;3H13pB012;f2O5i2<3H15pB012<i2=3H12pB012=f2O5pB0129i2>3H11pB012>f2O5pB012;i2?3H10pB012?f2O5pB012=i2@2H9pB012@f2O5pB012>i2A2H8pB012Af2O5pB012?i2B2H7pB012Bf2O5pB012@i2C2H6pB012Cf2O5pB012Ai2D2H5pB012Df2O5pB012Bi2E2H4pB012Ef2O5pB012Ci2F2H2pB012Ff2O5pB012Di2G2H0pB012Gf2O5pB012Ei2H2H3pB012Hf2O5pB012Fi2I2H1pB012If6O5pB012Gi2J1HpB012Jf5O5Q1sQ1bQ1iQ1wQ2_Q2nQ1bQ2_Q2nQ1wQ2pQ30Q1bQ2pQ30Q1wQ2`Q2mQ1bQ2`Q2mQ1wQ2qQ2~Q1bQ2qQ2~Q1wQ2aQ2lQ1bQ2aQ2lQ1wQ2rQ2}Q1bQ2rQ2}Q1wQ2bQ2kQ1bQ2bQ2kQ1wQ2sQ2|Q1bQ2sQ2|Q1wQ2cQ2jQ1bQ2cQ2jQ1wQ2tQ2{Q1bQ2tQ2{Q1wQ2dQ2iQ1bQ2dQ2iQ1wQ2uQ2zQ1bQ2uQ2zQ1wQ2eQ2hQ1bQ2eQ2hQ1wQ2vQ2yQ1bQ2vQ2yQ1wQ2fQ2gQ1bQ2fQ2gQ1wQ2wQ2xQ1bQ2wQ2xf1pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1cQ1hQ1wQ2_Q2nQ1cQ2_Q2nQ1wQ2pQ30Q1cQ2pQ30Q1wQ2`Q2mQ1cQ2`Q2mQ1wQ2qQ2~Q1cQ2qQ2~Q1wQ2aQ2lQ1cQ2aQ2lQ1wQ2rQ2}Q1cQ2rQ2}Q1wQ2bQ2kQ1cQ2bQ2kQ1wQ2sQ2|Q1cQ2sQ2|Q1wQ2cQ2jQ1cQ2cQ2jQ1wQ2tQ2{Q1cQ2tQ2{Q1wQ2dQ2iQ1cQ2dQ2iQ1wQ2uQ2zQ1cQ2uQ2zQ1wQ2eQ2hQ1cQ2eQ2hQ1wQ2vQ2yQ1cQ2vQ2yQ1wQ2fQ2gQ1cQ2fQ2gQ1wQ2wQ2xQ1cQ2wQ2xf2pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1dQ1gQ1wQ2_Q2nQ1dQ2_Q2nQ1wQ2pQ30Q1dQ2pQ30Q1wQ2`Q2mQ1dQ2`Q2mQ1wQ2qQ2~Q1dQ2qQ2~Q1wQ2aQ2lQ1dQ2aQ2lQ1wQ2rQ2}Q1dQ2rQ2}Q1wQ2bQ2kQ1dQ2bQ2kQ1wQ2sQ2|Q1dQ2sQ2|Q1wQ2cQ2jQ1dQ2cQ2jQ1wQ2tQ2{Q1dQ2tQ2{Q1wQ2dQ2iQ1dQ2dQ2iQ1wQ2uQ2zQ1dQ2uQ2zQ1wQ2eQ2hQ1dQ2eQ2hQ1wQ2vQ2yQ1dQ2vQ2yQ1wQ2fQ2gQ1dQ2fQ2gQ1wQ2wQ2xQ1dQ2wQ2xf0pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1eQ1fQ1wQ2_Q2nQ1eQ2_Q2nQ1wQ2pQ30Q1eQ2pQ30Q1wQ2`Q2mQ1eQ2`Q2mQ1wQ2qQ2~Q1eQ2qQ2~Q1wQ2aQ2lQ1eQ2aQ2lQ1wQ2rQ2}Q1eQ2rQ2}Q1wQ2bQ2kQ1eQ2bQ2kQ1wQ2sQ2|Q1eQ2sQ2|Q1wQ2cQ2jQ1eQ2cQ2jQ1wQ2tQ2{Q1eQ2tQ2{Q1wQ2dQ2iQ1eQ2dQ2iQ1wQ2uQ2zQ1eQ2uQ2zQ1wQ2eQ2hQ1eQ2eQ2hQ1wQ2vQ2yQ1eQ2vQ2yQ1wQ2fQ2gQ1eQ2fQ2gQ1wQ2wQ2xQ1eQ2wQ2xf7pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1wQ2_Q2nQ1fQ2_Q2nQ1wQ2pQ30Q1fQ2pQ30Q1wQ2`Q2mQ1fQ2`Q2mQ1wQ2qQ2~Q1fQ2qQ2~Q1wQ2aQ2lQ1fQ2aQ2lQ1wQ2rQ2}Q1fQ2rQ2}Q1wQ2bQ2kQ1fQ2bQ2kQ1wQ2sQ2|Q1fQ2sQ2|Q1wQ2cQ2jQ1fQ2cQ2jQ1wQ2tQ2{Q1fQ2tQ2{Q1wQ2dQ2iQ1fQ2dQ2iQ1wQ2uQ2zQ1fQ2uQ2zQ1wQ2eQ2hQ1fQ2eQ2hQ1wQ2vQ2yQ1fQ2vQ2yQ1wQ2fQ2gQ1fQ2fQ2gQ1wQ2wQ2xQ1fQ2wQ2xf5pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5O4O4O4O4O4O4O4O4O4Q1KQ1oQ1vO2epB0121pB0122pB0123pB0124pB0125pB0126pB0127Q1Jp,1Vp,1DQ10p,2s1g02]>S31p,3FC1p,3DL1p,3HP1p,2HLp,2HMp,3DP1p,3BC1p,2OLp,2SLp,3MC1O<S32Q10p,2s2Q31p,3FC2p,3DL2p,3HP2p,2HLp,2HMp,3DP2p,3BC2p,2OLp,2SLp,3MC2O<S33O4Q1KQ15Q16Q17Q16Q1LQ32O1O2Q1TO3Q1KQ15Q16Q17Q16Q1UQ32O1O2Q1TO3Q1KQ15Q16Q17Q16Q1VQ32O1O2Q1WO3Q1KQ15Q16Q17Q16Q1XQ32O1O2Q1WO3Q1KQ15Q16Q17Q16Q1YQ32O1O2Q1ZO3Q1KQ15Q16Q17Q16Q1[Q32O1O2Q1ZO3Q1KQ15Q16Q17Q16Q1\Q32O1O2Q1]O3Q1KQ15Q16Q17Q16Q1^Q32O1O2Q1TO3Q15Q16Q17Q16Q1_Q32O1O2Q1TO3O2O2O2O2O2O2O2O2Q1KQ15Q16Q17Q16Q1LQ33O1O2Q1TO3Q1KQ15Q16Q17Q16Q1UQ33O1O2Q1TO3Q1KQ15Q16Q17Q16Q1VQ33O1O2Q1WO3Q1KQ15Q16Q17Q16Q1XQ33O1O2Q1WO3Q1KQ15Q16Q17Q16Q1YQ33O1O2Q1ZO3Q1KQ15Q16Q17Q16Q1[Q33O1O2Q1ZO3Q1KQ15Q16Q17Q16Q1\Q33O1O2Q1]O3Q1KQ15Q16Q17Q16Q1^Q33O1O2Q1TO3Q15Q16Q17Q16Q1_Q33O1O2Q1TO3O2O2O2O2O2O2O2O2Q15Q16Q1DQ1:Q31O1O3S34Q15Q16Q1FQ1:Q31O1O3S35Q15Q16Q1GQ1:Q31O1O3S36Q15Q16Q1HQ1:Q31O1O3S37Q1sQ34Q1KQ36Q1KQ35Q1KQ37Q1kO2S38O2S39O2S3:f3Q1sQ36Q39f1Q1sQ35Q38f2Q1sQ37Q1kf0Q1sQ1aQ1jQ1wQ15Q16Q17Q16Q1LQ1xQ1yp,2s1O1Q1zp,2s1O1Q1{p,2s1O1Q1|p,2s1O1Q1}p,2s1O1Q1~p,2s1O1Q20p,2s1O1Q21p,2s1O1Q22p,2s1O1Q23p,2s1O1Q24p,2s1O1Q25p,2s1O1Q26p,2s1O1Q27p,2s1O1Q28p,2s1O1Q29p,2s1O1Q2:p,2s1O1Q2;p,2s1O1Q2<p,2s1O1Q2=p,2s1O1Q2>p,2s1O1Q2?p,2s1O1Q2@p,2s1O1Q2Ap,2s1O1Q2Bp,2s1O1Q2Cp,2s1O1Q2Dp,2s1O1Q2Ep,2s1O1Q2Fp,2s1O1Q2Gp,2s1O1Q2Hp,2s1O1Q2Ip,2s1O1Q2Jp,2s1O1Q2Kp,2s1O1Q2Lp,2s1O1Q2Mp,2s1O1Q1Lp,2s1O1Q1Up,2s1O1p,3FC1p,3DL1Q1Yp,2s1O1Q1[p,2s1O1g02^]S3;p,2s1O1p,3MC1Q2Op,2s1O1p,3BC1p,3HP1p,2HLp,2HMp,3DP1Q2Pp,2s1O1Q2Qp,2s1O1Q2Rp,2s1O1p,2OLp,2SLQ2Sp,2s1O1Q2Tp,2s1O1Q2Up,2s1O1Q2Vp,2s1O1Q2Wp,2s1O1Q2Xp,2s1O1Q2Yp,2s1O1Q2Zp,2s1O1Q2[p,2s1O1Q2\p,2s1O1Q2]p,2s1O1OrS3<O1O2Q1TO3S3=Q1KQ15Q16Q17Q16Q1UQ3<O1O2Q1TO3S3>Q1KQ15Q16Q17Q16Q1VQ3<O1O2Q1WO3S3?Q1KQ15Q16Q17Q16Q1XQ3<O1O2Q1WO3S3@Q1KQ15Q16Q17Q16Q1YQ3<O1O2Q1ZO3S3AQ1KQ15Q16Q17Q16Q1[Q3<O1O2Q1ZO3S3BQ1KQ15Q16Q17Q16Q1\Q3<O1O2Q1]O3S3CQ1KQ15Q16Q17Q16Q1^Q3<O1O2Q1TO3S3DQ15Q16Q17Q16Q1_Q3<O1O2Q1TO3S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LQ1aQ3=Q3LQ1wQ15Q16Q17Q16Q1LQ1xQ1yp,2s2O1Q1zp,2s2O1Q1{p,2s2O1Q1|p,2s2O1Q1}p,2s2O1Q1~p,2s2O1Q20p,2s2O1Q21p,2s2O1Q22p,2s2O1Q23p,2s2O1Q24p,2s2O1Q25p,2s2O1Q26p,2s2O1Q27p,2s2O1Q28p,2s2O1Q29p,2s2O1Q2:p,2s2O1Q2;p,2s2O1Q2<p,2s2O1Q2=p,2s2O1Q2>p,2s2O1Q2?p,2s2O1Q2@p,2s2O1Q2Ap,2s2O1Q2Bp,2s2O1Q2Cp,2s2O1Q2Dp,2s2O1Q2Ep,2s2O1Q2Fp,2s2O1Q2Gp,2s2O1Q2Hp,2s2O1Q2Ip,2s2O1Q2Jp,2s2O1Q2Kp,2s2O1Q2Lp,2s2O1Q2Mp,2s2O1Q1Lp,2s2O1Q1Up,2s2O1p,3FC2p,3DL2Q1Yp,2s2O1Q1[p,2s2O1Q3;p,2s2O1p,3MC2Q2Op,2s2O1p,3BC2p,3HP2p,2HLp,2HMp,3DP2Q2Pp,2s2O1Q2Qp,2s2O1Q2Rp,2s2O1p,2OLp,2SLQ2Sp,2s2O1Q2Tp,2s2O1Q2Up,2s2O1Q2Vp,2s2O1Q2Wp,2s2O1Q2Xp,2s2O1Q2Yp,2s2O1Q2Zp,2s2O1Q2[p,2s2O1Q2\p,2s2O1Q2]p,2s2O1OrS3MO1O2Q1TO3S3NQ1KQ15Q16Q17Q16Q1UQ3MO1O2Q1TO3S3OQ1KQ15Q16Q17Q16Q1VQ3MO1O2Q1WO3S3PQ1KQ15Q16Q17Q16Q1XQ3MO1O2Q1WO3S3QQ1KQ15Q16Q17Q16Q1YQ3MO1O2Q1ZO3S3RQ1KQ15Q16Q17Q16Q1[Q3MO1O2Q1ZO3S3SQ1KQ15Q16Q17Q16Q1\Q3MO1O2Q1]O3S3TQ1KQ15Q16Q17Q16Q1^Q3MO1O2Q1TO3S3UQ15Q16Q17Q16Q1_Q3MO1O2Q1TO3S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]Q1aQ3NQ3]Q1wQ3>Q3KQ1aQ3>Q3KQ1wQ3OQ3\Q1aQ3OQ3\Q1wQ3?Q3JQ1aQ3?Q3JQ1wQ3PQ3[Q1aQ3PQ3[Q1wQ3@Q3IQ1aQ3@Q3IQ1wQ3QQ3ZQ1aQ3QQ3ZQ1wQ3AQ3HQ1aQ3AQ3HQ1wQ3RQ3YQ1aQ3RQ3YQ1wQ3BQ3GQ1aQ3BQ3GQ1wQ3SQ3XQ1aQ3SQ3XQ1wQ3CQ3FQ1aQ3CQ3FQ1wQ3TQ3WQ1aQ3TQ3WQ1wQ3DQ3EQ1aQ3DQ3EQ1wQ3UQ3VQ1aQ3UQ3Vf3pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1bQ1iQ1wQ3=Q3LQ1bQ3=Q3LQ1wQ3NQ3]Q1bQ3NQ3]Q1wQ3>Q3KQ1bQ3>Q3KQ1wQ3OQ3\Q1bQ3OQ3\Q1wQ3?Q3JQ1bQ3?Q3JQ1wQ3PQ3[Q1bQ3PQ3[Q1wQ3@Q3IQ1bQ3@Q3IQ1wQ3QQ3ZQ1bQ3QQ3ZQ1wQ3AQ3HQ1bQ3AQ3HQ1wQ3RQ3YQ1bQ3RQ3YQ1wQ3BQ3GQ1bQ3BQ3GQ1wQ3SQ3XQ1bQ3SQ3XQ1wQ3CQ3FQ1bQ3CQ3FQ1wQ3TQ3WQ1bQ3TQ3WQ1wQ3DQ3EQ1bQ3DQ3EQ1wQ3UQ3VQ1bQ3UQ3Vf1pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1cQ1hQ1wQ3=Q3LQ1cQ3=Q3LQ1wQ3NQ3]Q1cQ3NQ3]Q1wQ3>Q3KQ1cQ3>Q3KQ1wQ3OQ3\Q1cQ3OQ3\Q1wQ3?Q3JQ1cQ3?Q3JQ1wQ3PQ3[Q1cQ3PQ3[Q1wQ3@Q3IQ1cQ3@Q3IQ1wQ3QQ3ZQ1cQ3QQ3ZQ1wQ3AQ3HQ1cQ3AQ3HQ1wQ3RQ3YQ1cQ3RQ3YQ1wQ3BQ3GQ1cQ3BQ3GQ1wQ3SQ3XQ1cQ3SQ3XQ1wQ3CQ3FQ1cQ3CQ3FQ1wQ3TQ3WQ1cQ3TQ3WQ1wQ3DQ3EQ1cQ3DQ3EQ1wQ3UQ3VQ1cQ3UQ3Vf2pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1dQ1gQ1wQ3=Q3LQ1dQ3=Q3LQ1wQ3NQ3]Q1dQ3NQ3]Q1wQ3>Q3KQ1dQ3>Q3KQ1wQ3OQ3\Q1dQ3OQ3\Q1wQ3?Q3JQ1dQ3?Q3JQ1wQ3PQ3[Q1dQ3PQ3[Q1wQ3@Q3IQ1dQ3@Q3IQ1wQ3QQ3ZQ1dQ3QQ3ZQ1wQ3AQ3HQ1dQ3AQ3HQ1wQ3RQ3YQ1dQ3RQ3YQ1wQ3BQ3GQ1dQ3BQ3GQ1wQ3SQ3XQ1dQ3SQ3XQ1wQ3CQ3FQ1dQ3CQ3FQ1wQ3TQ3WQ1dQ3TQ3WQ1wQ3DQ3EQ1dQ3DQ3EQ1wQ3UQ3VQ1dQ3UQ3Vf0pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1eQ1fQ1wQ3=Q3LQ1eQ3=Q3LQ1wQ3NQ3]Q1eQ3NQ3]Q1wQ3>Q3KQ1eQ3>Q3KQ1wQ3OQ3\Q1eQ3OQ3\Q1wQ3?Q3JQ1eQ3?Q3JQ1wQ3PQ3[Q1eQ3PQ3[Q1wQ3@Q3IQ1eQ3@Q3IQ1wQ3QQ3ZQ1eQ3QQ3ZQ1wQ3AQ3HQ1eQ3AQ3HQ1wQ3RQ3YQ1eQ3RQ3YQ1wQ3BQ3GQ1eQ3BQ3GQ1wQ3SQ3XQ1eQ3SQ3XQ1wQ3CQ3FQ1eQ3CQ3FQ1wQ3TQ3WQ1eQ3TQ3WQ1wQ3DQ3EQ1eQ3DQ3EQ1wQ3UQ3VQ1eQ3UQ3Vf7pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1wQ3=Q3LQ1fQ3=Q3LQ1wQ3NQ3]Q1fQ3NQ3]Q1wQ3>Q3KQ1fQ3>Q3KQ1wQ3OQ3\Q1fQ3OQ3\Q1wQ3?Q3JQ1fQ3?Q3JQ1wQ3PQ3[Q1fQ3PQ3[Q1wQ3@Q3IQ1fQ3@Q3IQ1wQ3QQ3ZQ1fQ3QQ3ZQ1wQ3AQ3HQ1fQ3AQ3HQ1wQ3RQ3YQ1fQ3RQ3YQ1wQ3BQ3GQ1fQ3BQ3GQ1wQ3SQ3XQ1fQ3SQ3XQ1wQ3CQ3FQ1fQ3CQ3FQ1wQ3TQ3WQ1fQ3TQ3WQ1wQ3DQ3EQ1fQ3DQ3EQ1wQ3UQ3VQ1fQ3UQ3Vf5pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5O4O4O4O4O4O4O4O4O4Q1KQ34Q3:O2epB0121pB0122pB0123pB0124pB0125pB0126pB0127Q1Jp,1Vp,1DQ10p,2s1g02`@S3^p,3FC1p,3DL1p,3HP1p,2HLp,2HMp,3DP1p,3BC1p,2OLp,2SLp,3MC1O<S3_Q10p,2s2Q3^p,3FC2p,3DL2p,3HP2p,2HLp,2HMp,3DP2p,3BC2p,2OLp,2SLp,3MC2O<S3`O4Q1KQ15Q16Q17Q16Q1LQ3_O1O2Q1TO3Q1KQ15Q16Q17Q16Q1UQ3_O1O2Q1TO3Q1KQ15Q16Q17Q16Q1VQ3_O1O2Q1WO3Q1KQ15Q16Q17Q16Q1XQ3_O1O2Q1WO3Q1KQ15Q16Q17Q16Q1YQ3_O1O2Q1ZO3Q1KQ15Q16Q17Q16Q1[Q3_O1O2Q1ZO3Q1KQ15Q16Q17Q16Q1\Q3_O1O2Q1]O3Q1KQ15Q16Q17Q16Q1^Q3_O1O2Q1TO3Q15Q16Q17Q16Q1_Q3_O1O2Q1TO3O2O2O2O2O2O2O2O2Q1KQ15Q16Q17Q16Q1LQ3`O1O2Q1TO3Q1KQ15Q16Q17Q16Q1UQ3`O1O2Q1TO3Q1KQ15Q16Q17Q16Q1VQ3`O1O2Q1WO3Q1KQ15Q16Q17Q16Q1XQ3`O1O2Q1WO3Q1KQ15Q16Q17Q16Q1YQ3`O1O2Q1ZO3Q1KQ15Q16Q17Q16Q1[Q3`O1O2Q1ZO3Q1KQ15Q16Q17Q16Q1\Q3`O1O2Q1]O3Q1KQ15Q16Q17Q16Q1^Q3`O1O2Q1TO3Q15Q16Q17Q16Q1_Q3`O1O2Q1TO3O2O2O2O2O2O2O2O2Q15Q16Q1DQ1:Q3^O1O3S3aQ15Q16Q1FQ1:Q3^O1O3S3bQ15Q16Q1GQ1:Q3^O1O3S3cQ15Q16Q1HQ1:Q3^O1O3S3dQ1sQ3aQ1KQ3cQ1KQ3bQ1KQ3dQ1kO2S3eO2S3fO2S3gf3Q1sQ3cQ3ff1Q1sQ3bQ3ef2Q1sQ3dQ1kf0Q1sQ1aQ1jQ1wQ15Q16Q17Q16Q1LQ1xQ1yp,2s1O1Q1zp,2s1O1Q1{p,2s1O1Q1|p,2s1O1Q1}p,2s1O1Q1~p,2s1O1Q20p,2s1O1Q21p,2s1O1Q22p,2s1O1Q23p,2s1O1Q24p,2s1O1Q25p,2s1O1Q26p,2s1O1Q27p,2s1O1Q28p,2s1O1Q29p,2s1O1Q2:p,2s1O1Q2;p,2s1O1Q2<p,2s1O1Q2=p,2s1O1Q2>p,2s1O1Q2?p,2s1O1Q2@p,2s1O1Q2Ap,2s1O1Q2Bp,2s1O1Q2Cp,2s1O1Q2Dp,2s1O1Q2Ep,2s1O1Q2Fp,2s1O1Q2Gp,2s1O1Q2Hp,2s1O1Q2Ip,2s1O1Q2Jp,2s1O1Q2Kp,2s1O1Q2Lp,2s1O1Q2Mp,2s1O1Q1Lp,2s1O1Q1Up,2s1O1Q1Vp,2s1O1Q1Xp,2s1O1p,3FC1p,3DL1Q3;p,2s1O1Q2Np,2s1O1p,3MC1p,3BC1p,3HP1p,2HLp,2HMp,3DP1Q2Pp,2s1O1Q2Qp,2s1O1Q2Rp,2s1O1p,2OLp,2SLQ2Sp,2s1O1Q2Tp,2s1O1Q2Up,2s1O1Q2Vp,2s1O1Q2Wp,2s1O1Q2Xp,2s1O1Q2Yp,2s1O1Q2Zp,2s1O1Q2[p,2s1O1Q2\p,2s1O1Q2]p,2s1O1OrS3hO1O2Q1TO3S3iQ1KQ15Q16Q17Q16Q1UQ3hO1O2Q1TO3S3jQ1KQ15Q16Q17Q16Q1VQ3hO1O2Q1WO3S3kQ1KQ15Q16Q17Q16Q1XQ3hO1O2Q1WO3S3lQ1KQ15Q16Q17Q16Q1YQ3hO1O2Q1ZO3S3mQ1KQ15Q16Q17Q16Q1[Q3hO1O2Q1ZO3S3nQ1KQ15Q16Q17Q16Q1\Q3hO1O2Q1]O3S3oQ1KQ15Q16Q17Q16Q1^Q3hO1O2Q1TO3S3pQ15Q16Q17Q16Q1_Q3hO1O2Q1TO3S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xQ1aQ3iQ3xQ1wQ15Q16Q17Q16Q1LQ1xQ1yp,2s2O1Q1zp,2s2O1Q1{p,2s2O1Q1|p,2s2O1Q1}p,2s2O1Q1~p,2s2O1Q20p,2s2O1Q21p,2s2O1Q22p,2s2O1Q23p,2s2O1Q24p,2s2O1Q25p,2s2O1Q26p,2s2O1Q27p,2s2O1Q28p,2s2O1Q29p,2s2O1Q2:p,2s2O1Q2;p,2s2O1Q2<p,2s2O1Q2=p,2s2O1Q2>p,2s2O1Q2?p,2s2O1Q2@p,2s2O1Q2Ap,2s2O1Q2Bp,2s2O1Q2Cp,2s2O1Q2Dp,2s2O1Q2Ep,2s2O1Q2Fp,2s2O1Q2Gp,2s2O1Q2Hp,2s2O1Q2Ip,2s2O1Q2Jp,2s2O1Q2Kp,2s2O1Q2Lp,2s2O1Q2Mp,2s2O1Q1Lp,2s2O1Q1Up,2s2O1Q1Vp,2s2O1Q1Xp,2s2O1p,3FC2p,3DL2Q3;p,2s2O1Q2Np,2s2O1p,3MC2p,3BC2p,3HP2p,2HLp,2HMp,3DP2Q2Pp,2s2O1Q2Qp,2s2O1Q2Rp,2s2O1p,2OLp,2SLQ2Sp,2s2O1Q2Tp,2s2O1Q2Up,2s2O1Q2Vp,2s2O1Q2Wp,2s2O1Q2Xp,2s2O1Q2Yp,2s2O1Q2Zp,2s2O1Q2[p,2s2O1Q2\p,2s2O1Q2]p,2s2O1OrS3yO1O2Q1TO3S3zQ1KQ15Q16Q17Q16Q1UQ3yO1O2Q1TO3S3{Q1KQ15Q16Q17Q16Q1VQ3yO1O2Q1WO3S3|Q1KQ15Q16Q17Q16Q1XQ3yO1O2Q1WO3S3}Q1KQ15Q16Q17Q16Q1YQ3yO1O2Q1ZO3S3~Q1KQ15Q16Q17Q16Q1[Q3yO1O2Q1ZO3S40Q1KQ15Q16Q17Q16Q1\Q3yO1O2Q1]O3S41Q1KQ15Q16Q17Q16Q1^Q3yO1O2Q1TO3S42Q15Q16Q17Q16Q1_Q3yO1O2Q1TO3S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:Q1aQ3zQ4:Q1wQ3jQ3wQ1aQ3jQ3wQ1wQ3{Q49Q1aQ3{Q49Q1wQ3kQ3vQ1aQ3kQ3vQ1wQ3|Q48Q1aQ3|Q48Q1wQ3lQ3uQ1aQ3lQ3uQ1wQ3}Q47Q1aQ3}Q47Q1wQ3mQ3tQ1aQ3mQ3tQ1wQ3~Q46Q1aQ3~Q46Q1wQ3nQ3sQ1aQ3nQ3sQ1wQ40Q45Q1aQ40Q45Q1wQ3oQ3rQ1aQ3oQ3rQ1wQ41Q44Q1aQ41Q44Q1wQ3pQ3qQ1aQ3pQ3qQ1wQ42Q43Q1aQ42Q43f3pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1bQ1iQ1wQ3iQ3xQ1bQ3iQ3xQ1wQ3zQ4:Q1bQ3zQ4:Q1wQ3jQ3wQ1bQ3jQ3wQ1wQ3{Q49Q1bQ3{Q49Q1wQ3kQ3vQ1bQ3kQ3vQ1wQ3|Q48Q1bQ3|Q48Q1wQ3lQ3uQ1bQ3lQ3uQ1wQ3}Q47Q1bQ3}Q47Q1wQ3mQ3tQ1bQ3mQ3tQ1wQ3~Q46Q1bQ3~Q46Q1wQ3nQ3sQ1bQ3nQ3sQ1wQ40Q45Q1bQ40Q45Q1wQ3oQ3rQ1bQ3oQ3rQ1wQ41Q44Q1bQ41Q44Q1wQ3pQ3qQ1bQ3pQ3qQ1wQ42Q43Q1bQ42Q43f1pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1cQ1hQ1wQ3iQ3xQ1cQ3iQ3xQ1wQ3zQ4:Q1cQ3zQ4:Q1wQ3jQ3wQ1cQ3jQ3wQ1wQ3{Q49Q1cQ3{Q49Q1wQ3kQ3vQ1cQ3kQ3vQ1wQ3|Q48Q1cQ3|Q48Q1wQ3lQ3uQ1cQ3lQ3uQ1wQ3}Q47Q1cQ3}Q47Q1wQ3mQ3tQ1cQ3mQ3tQ1wQ3~Q46Q1cQ3~Q46Q1wQ3nQ3sQ1cQ3nQ3sQ1wQ40Q45Q1cQ40Q45Q1wQ3oQ3rQ1cQ3oQ3rQ1wQ41Q44Q1cQ41Q44Q1wQ3pQ3qQ1cQ3pQ3qQ1wQ42Q43Q1cQ42Q43f2pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1dQ1gQ1wQ3iQ3xQ1dQ3iQ3xQ1wQ3zQ4:Q1dQ3zQ4:Q1wQ3jQ3wQ1dQ3jQ3wQ1wQ3{Q49Q1dQ3{Q49Q1wQ3kQ3vQ1dQ3kQ3vQ1wQ3|Q48Q1dQ3|Q48Q1wQ3lQ3uQ1dQ3lQ3uQ1wQ3}Q47Q1dQ3}Q47Q1wQ3mQ3tQ1dQ3mQ3tQ1wQ3~Q46Q1dQ3~Q46Q1wQ3nQ3sQ1dQ3nQ3sQ1wQ40Q45Q1dQ40Q45Q1wQ3oQ3rQ1dQ3oQ3rQ1wQ41Q44Q1dQ41Q44Q1wQ3pQ3qQ1dQ3pQ3qQ1wQ42Q43Q1dQ42Q43f0pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1sQ1eQ1fQ1wQ3iQ3xQ1eQ3iQ3xQ1wQ3zQ4:Q1eQ3zQ4:Q1wQ3jQ3wQ1eQ3jQ3wQ1wQ3{Q49Q1eQ3{Q49Q1wQ3kQ3vQ1eQ3kQ3vQ1wQ3|Q48Q1eQ3|Q48Q1wQ3lQ3uQ1eQ3lQ3uQ1wQ3}Q47Q1eQ3}Q47Q1wQ3mQ3tQ1eQ3mQ3tQ1wQ3~Q46Q1eQ3~Q46Q1wQ3nQ3sQ1eQ3nQ3sQ1wQ40Q45Q1eQ40Q45Q1wQ3oQ3rQ1eQ3oQ3rQ1wQ41Q44Q1eQ41Q44Q1wQ3pQ3qQ1eQ3pQ3qQ1wQ42Q43Q1eQ42Q43f7pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5Q1wQ3iQ3xQ1fQ3iQ3xQ1wQ3zQ4:Q1fQ3zQ4:Q1wQ3jQ3wQ1fQ3jQ3wQ1wQ3{Q49Q1fQ3{Q49Q1wQ3kQ3vQ1fQ3kQ3vQ1wQ3|Q48Q1fQ3|Q48Q1wQ3lQ3uQ1fQ3lQ3uQ1wQ3}Q47Q1fQ3}Q47Q1wQ3mQ3tQ1fQ3mQ3tQ1wQ3~Q46Q1fQ3~Q46Q1wQ3nQ3sQ1fQ3nQ3sQ1wQ40Q45Q1fQ40Q45Q1wQ3oQ3rQ1fQ3oQ3rQ1wQ41Q44Q1fQ41Q44Q1wQ3pQ3qQ1fQ3pQ3qQ1wQ42Q43Q1fQ42Q43f5pB0128pB0129f2O5pB012:pB012;f2O5pB012<pB012=f2O5pB0129pB012>f2O5pB012;pB012?f2O5pB012=pB012@f2O5pB012>pB012Af2O5pB012?pB012Bf2O5pB012@pB012Cf2O5pB012ApB012Df2O5pB012BpB012Ef2O5pB012CpB012Ff2O5pB012DpB012Gf2O5pB012EpB012Hf2O5pB012FpB012If6O5pB012GpB012Jf5O5O4O4O4O4O4O4O4O4O4Q1KQ3aQ3gO2epB0121pB0122pB0123pB0124pB0125pB0126pB0127i2K1tn0112K0103010101p,1Rf:f9f4f3f2f1O7i2L2t0pB212LpB2121pB2122pB2123pB2124pB2121pB2122pB2123pB2124pB2125pB2126o").
Qed.
End UFacts.

Lemma HR2_U_mc V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 MC1' MC2' :
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) ->
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1') (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2').
Proof.
  intros R. pose proof (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (LFC1 & LFC2 & LDL1 & LDL2 & LHP1 & LHP2 & LDP1 & LDP2 & LBC1 & LBC2).
  apply HR2_U; try assumption.
  - exact (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
  - exact (hu_dl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
  - exact (hu_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
  - exact (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
  - exact (hu_V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
Qed.

Lemma pqdownheap_relU V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 k :
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) ->
  1 <= k <= HL -> HL <= 572 ->
  exists HP1' HP2',
    pqdownheap (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) t k = U1 FC1 DL1 HP1' HL HM DP1 BC1 OL SL MC1
    /\ pqdownheap (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) t k = U2 FC2 DL2 HP2' HL HM DP2 BC2 OL SL MC2
    /\ HR2 V D (U1 FC1 DL1 HP1' HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2' HL HM DP2 BC2 OL SL MC2)
    /\ (forall i, ~ (1 <= i <= HL) -> arr_get HP1' i = arr_get HP1 i)
    /\ arr_len HP1' = 573.
Proof.
  intros R Hk Hhl.
  set (X1 := U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) in *. set (X2 := U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) in *.
  assert (EL1 : ds_heap_len X1 = HL) by (subst X1; apply bt_heap_len).
  assert (EH1 : ds_heap X1 = HP1) by (subst X1; apply bt_heap).
  destruct (pqdownheap_rel V D X1 X2 k R ltac:(rewrite EL1; exact Hk) ltac:(rewrite EL1; exact Hhl)) as (R' & _ & _).
  pose proof (pqdownheap_out_cells X1 k) as O. rewrite EL1, EH1 in O.
  pose proof (pqdownheap_len X1 t k) as L. rewrite EH1 in L.
  assert (E1 : pqdownheap X1 t k = U1 FC1 DL1 (ds_heap (pqdownheap X1 t k)) HL HM DP1 BC1 OL SL MC1).
  { rewrite (pqdownheap_shape X1 t k) at 1. subst X1. rewrite bt_set_heap. reflexivity. }
  assert (E2 : pqdownheap X2 t k = U2 FC2 DL2 (ds_heap (pqdownheap X2 t k)) HL HM DP2 BC2 OL SL MC2).
  { rewrite (pqdownheap_shape X2 t k) at 1. subst X2. rewrite bt_set_heap. reflexivity. }
  exists (ds_heap (pqdownheap X1 t k)), (ds_heap (pqdownheap X2 t k)).
  split; [exact E1|]. split; [exact E2|].
  split; [rewrite <- E1, <- E2; exact R'|].
  split; [intros i Hi; apply O; [exact Hk | exact Hi]|].
  rewrite L. subst X1 X2. exact (proj1 (proj2 (proj2 (proj2 (proj2 (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)))))).
Qed.

Lemma loop3_relU : forall f n V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2,
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) ->
  0 <= n <= HL -> HL <= 572 ->
  exists HP1' HP2',
    build_tree_loop3 f (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) t n = U1 FC1 DL1 HP1' HL HM DP1 BC1 OL SL MC1
    /\ build_tree_loop3 f (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) t n = U2 FC2 DL2 HP2' HL HM DP2 BC2 OL SL MC2
    /\ HR2 V D (U1 FC1 DL1 HP1' HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2' HL HM DP2 BC2 OL SL MC2)
    /\ (forall i, ~ (1 <= i <= HL) -> arr_get HP1' i = arr_get HP1 i).
Proof.
  induction f as [|f IH]; intros n V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 R Hn Hhl.
  - exists HP1, HP2. cbn [build_tree_loop3]. split; [reflexivity|]. split; [reflexivity|]. split; [exact R|]. intros; reflexivity.
  - cbn [build_tree_loop3]. destruct (Z.leb_spec 1 n) as [C|C].
    + destruct (pqdownheap_relU V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 n R ltac:(lia) Hhl)
        as (HP1a & HP2a & E1 & E2 & Ra & Oa & La).
      rewrite E1, E2.
      destruct (IH (n - 1) V D FC1 DL1 HP1a DP1 BC1 FC2 DL2 HP2a DP2 BC2 HL HM OL SL MC1 MC2 Ra ltac:(lia) Hhl)
        as (HP1b & HP2b & E1b & E2b & Rb & Ob).
      exists HP1b, HP2b. split; [exact E1b|]. split; [exact E2b|]. split; [exact Rb|].
      intros i Hi. rewrite (Ob i Hi). apply Oa. exact Hi.
    + exists HP1, HP2. split; [reflexivity|]. split; [reflexivity|]. split; [exact R|]. intros; reflexivity.
Qed.

Lemma loop1_relU : forall f n mc V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL OL SL MC1 MC2,
  HR2 V D (U1 FC1 DL1 HP1 HL 573 DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL 573 DP2 BC2 OL SL MC2) ->
  Z.of_nat f = E - n -> 0 <= n <= E -> 0 <= HL <= n -> -1 <= mc < E ->
  exists DL1' HP1' DP1' DL2' HP2' DP2' HL' mc',
    build_tree_loop1 f (U1 FC1 DL1 HP1 HL 573 DP1 BC1 OL SL MC1) t E n mc = (U1 FC1 DL1' HP1' HL' 573 DP1' BC1 OL SL MC1, mc')
    /\ build_tree_loop1 f (U2 FC2 DL2 HP2 HL 573 DP2 BC2 OL SL MC2) t E n mc = (U2 FC2 DL2' HP2' HL' 573 DP2' BC2 OL SL MC2, mc')
    /\ HR2 (fun u => V u \/ (n <= u < E /\ arr_get FC1 u <> 0)) (fun u => D u \/ (n <= u < E /\ arr_get FC1 u = 0))
           (U1 FC1 DL1' HP1' HL' 573 DP1' BC1 OL SL MC1) (U2 FC2 DL2' HP2' HL' 573 DP2' BC2 OL SL MC2)
    /\ HL <= HL' <= HL + (E - n) /\ -1 <= mc' < E.
Proof.
  induction f as [|f IH]; intros n mc V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL OL SL MC1 MC2 R Hf Hn HHL Hmc.
  - exists DL1, HP1, DP1, DL2, HP2, DP2, HL, mc. cbn [build_tree_loop1].
    split; [reflexivity|]. split; [reflexivity|]. split; [| lia].
    apply (HR2_ext _ _ _ _ _ _ R); intros u; split; intros X;
      first [left; exact X | destruct X as [X|[X1 X2]]; [exact X | exfalso; lia]].
  - pose proof (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (LFC1 & LFC2 & LDL1 & LDL2 & LHP1 & LHP2 & LDP1 & LDP2 & LBC1 & LBC2).
    pose proof E_TS as HE.
    rewrite !loop1_step. destruct (Z.ltb_spec n E) as [Cn|Cn]; [|lia].
    rewrite <- (AG_get _ _ _ n (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)) by (left; lia).
    destruct (Z.eqb_spec (arr_get FC1 n) 0) as [Z0|Z0]; cbn [negb].
    +
      assert (R1 : HR2 V (fun u => D u \/ u = n)
                     (U1 FC1 (arr_set DL1 n (wrap16 0)) HP1 HL 573 DP1 BC1 OL SL MC1)
                     (U2 FC2 (arr_set DL2 n (wrap16 0)) HP2 HL 573 DP2 BC2 OL SL MC2)).
      { apply HR2_U; try assumption; try (rewrite arr_len_set; assumption).
        - exact (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
        - apply AG_set_ext; [exact (hu_dl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) | lia].
        - exact (hu_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
        - exact (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
        - exact (hu_V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R). }
      destruct (IH (n + 1) mc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (DL1' & HP1' & DP1' & DL2' & HP2' & DP2' & HL' & mc' & E1 & E2 & R' & B').
      exists DL1', HP1', DP1', DL2', HP2', DP2', HL', mc'. split; [exact E1|]. split; [exact E2|]. split; [| lia].
      apply (HR2_ext _ _ _ _ _ _ R'); intros u; split; intros X.
      * destruct X as [X|[X1 X2]]; [left; exact X | right; split; [lia | exact X2]].
      * destruct X as [X|[X1 X2]]; [left; exact X|]. right. destruct (Z.eq_dec u n) as [->|N]; [exfalso; exact (X2 Z0) | split; [lia | exact X2]].
      * destruct X as [[X| ->]|[X1 X2]]; [left; exact X | right; split; [lia | exact Z0] | right; split; [lia | exact X2]].
      * destruct X as [X|[X1 X2]]; [left; left; exact X|]. destruct (Z.eq_dec u n) as [->|N]; [left; right; reflexivity | right; split; [lia | exact X2]].
    +
      assert (R1 : HR2 (fun u => V u \/ u = n) D
                     (U1 FC1 DL1 (arr_set HP1 (HL + 1) n) (HL + 1) 573 (arr_set DP1 n (wrap8 0)) BC1 OL SL MC1)
                     (U2 FC2 DL2 (arr_set HP2 (HL + 1) n) (HL + 1) 573 (arr_set DP2 n (wrap8 0)) BC2 OL SL MC2)).
      { apply HR2_U; try assumption; try (rewrite arr_len_set; assumption).
        - eapply AG_mono; [exact (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)|]. intros i [X|[X| ->]]; [left; exact X | right; exact X | left; lia].
        - exact (hu_dl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
        - apply AG_set_ext; [exact (hu_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) | lia].
        - intros j Hj. rewrite !arr_get_set. unfold arr_inb. rewrite LHP1, LHP2.
          destruct (Z.eqb_spec (HL + 1) j) as [<-|N]; cbn [andb].
          + replace ((0 <=? HL + 1) && (HL + 1 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
            split; [reflexivity | right; reflexivity].
          + destruct (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R j ltac:(unfold live in *; lia)) as [A B]. split; [exact A | left; exact B].
        - intros u [X| ->]; [exact (hu_V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R u X) | lia]. }
      destruct (IH (n + 1) n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (DL1' & HP1' & DP1' & DL2' & HP2' & DP2' & HL' & mc' & E1 & E2 & R' & B').
      exists DL1', HP1', DP1', DL2', HP2', DP2', HL', mc'. split; [exact E1|]. split; [exact E2|]. split; [| lia].
      apply (HR2_ext _ _ _ _ _ _ R'); intros u; split; intros X.
      * destruct X as [[X| ->]|[X1 X2]]; [left; exact X | right; split; [lia | exact Z0] | right; split; [lia | exact X2]].
      * destruct X as [X|[X1 X2]]; [left; left; exact X|]. destruct (Z.eq_dec u n) as [->|N]; [left; right; reflexivity | right; split; [lia | exact X2]].
      * destruct X as [X|[X1 X2]]; [left; exact X | right; split; [lia | exact X2]].
      * destruct X as [X|[X1 X2]]; [left; exact X|]. right. destruct (Z.eq_dec u n) as [->|N]; [exfalso; exact (Z0 X2) | split; [lia | exact X2]].
Qed.

Lemma loop2_relU : forall f mc V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL OL SL MC1 MC2,
  HR2 V D (U1 FC1 DL1 HP1 HL 573 DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL 573 DP2 BC2 OL SL MC2) ->
  0 <= HL <= E -> -1 <= mc < E ->
  exists FC1' HP1' DP1' FC2' HP2' DP2' HL' OL' SL' mc' (V' : Z -> Prop),
    build_tree_loop2 f (U1 FC1 DL1 HP1 HL 573 DP1 BC1 OL SL MC1) t mc = (U1 FC1' DL1 HP1' HL' 573 DP1' BC1 OL' SL' MC1, mc')
    /\ build_tree_loop2 f (U2 FC2 DL2 HP2 HL 573 DP2 BC2 OL SL MC2) t mc = (U2 FC2' DL2 HP2' HL' 573 DP2' BC2 OL' SL' MC2, mc')
    /\ HR2 V' D (U1 FC1' DL1 HP1' HL' 573 DP1' BC1 OL' SL' MC1) (U2 FC2' DL2 HP2' HL' 573 DP2' BC2 OL' SL' MC2)
    /\ (forall u, V u -> V' u) /\ (forall u, V' u -> V u \/ 0 <= u < E)
    /\ HL <= HL' <= HL + Z.of_nat f /\ (forall i, E <= i -> arr_get FC1' i = arr_get FC1 i).
Proof.
  induction f as [|f IH]; intros mc V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL OL SL MC1 MC2 R HHL Hmc.
  - exists FC1, HP1, DP1, FC2, HP2, DP2, HL, OL, SL, mc, V. cbn [build_tree_loop2].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact R|]. split; [intros u Hu; exact Hu|]. split; [intros u Hu; left; exact Hu|].
    split; [lia|]. intros; reflexivity.
  - pose proof (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (LFC1 & LFC2 & LDL1 & LDL2 & LHP1 & LHP2 & LDP1 & LDP2 & LBC1 & LBC2).
    pose proof E_TS as HE.
    rewrite !loop2_step. destruct (Z.ltb_spec HL 2) as [C|C].
    2:{ exists FC1, HP1, DP1, FC2, HP2, DP2, HL, OL, SL, mc, V.
        split; [reflexivity|]. split; [reflexivity|]. split; [exact R|]. split; [intros u Hu; exact Hu|]. split; [intros u Hu; left; exact Hu|].
        split; [lia|]. intros; reflexivity. }
    cbv zeta.
    set (node := if mc <? 2 then mc + 1 else 0). set (mc' := if mc <? 2 then mc + 1 else mc).
    assert (Hnode : 0 <= node < E /\ -1 <= mc' < E /\ node <= 2) by (subst node mc'; destruct (Z.ltb_spec mc 2); lia).
    clearbody node mc'.
    set (SL' := if stree_has t then wrap64 (SL - stree_Len t node) else SL). clearbody SL'.
    assert (R1 : HR2 (fun u => V u \/ u = node) D
                   (U1 (arr_set FC1 node (wrap16 1)) DL1 (arr_set HP1 (HL + 1) node) (HL + 1) 573 (arr_set DP1 node (wrap8 0)) BC1 (wrap64 (OL - 1)) SL' MC1)
                   (U2 (arr_set FC2 node (wrap16 1)) DL2 (arr_set HP2 (HL + 1) node) (HL + 1) 573 (arr_set DP2 node (wrap8 0)) BC2 (wrap64 (OL - 1)) SL' MC2)).
    { apply HR2_U; try assumption; try (rewrite arr_len_set; assumption).
      - eapply AG_mono; [apply AG_set; exact (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)|]. intros i [X|[X| ->]]; [left; exact X | right; exact X | left; lia].
      - exact (hu_dl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
      - apply AG_set_ext; [exact (hu_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) | lia].
      - intros j Hj. rewrite !arr_get_set. unfold arr_inb. rewrite LHP1, LHP2.
        destruct (Z.eqb_spec (HL + 1) j) as [<-|N]; cbn [andb].
        + replace ((0 <=? HL + 1) && (HL + 1 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
          split; [reflexivity | right; reflexivity].
        + destruct (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R j ltac:(unfold live in *; lia)) as [A B]. split; [exact A | left; exact B].
      - intros u [X| ->]; [exact (hu_V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R u X) | lia]. }
    destruct (IH mc' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 ltac:(lia) ltac:(lia))
      as (FC1' & HP1' & DP1' & FC2' & HP2' & DP2' & HL' & OL' & SL'' & mc'' & V' & E1 & E2 & R' & V1 & V2 & B' & FE).
    exists FC1', HP1', DP1', FC2', HP2', DP2', HL', OL', SL'', mc'', V'.
    split; [exact E1|]. split; [exact E2|]. split; [exact R'|].
    split; [intros u Hu; apply V1; left; exact Hu|].
    split; [intros u Hu; destruct (V2 u Hu) as [[X| ->]|X]; [left; exact X | right; lia | right; exact X]|].
    split; [lia|].
    intros i Hi. rewrite (FE i Hi). rewrite arr_get_set. destruct (Z.eqb_spec node i); [lia | reflexivity].
Qed.

Lemma loop4_step_relU V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 node :
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) ->
  2 <= HL -> HL + 2 <= HM -> HM <= 573 -> E <= node -> node + 1 < TS ->
  (forall i, HM <= i < 573 -> D (arr_get HP1 i)) ->
  exists FC1' DL1' HP1' DP1' FC2' DL2' HP2' DP2' n m,
    V n /\ V m
    /\ (forall f, build_tree_loop4 (S f) (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) t node
         = let s4 := U1 FC1' DL1' HP1' (HL - 1) (HM - 2) DP1' BC1 OL SL MC1 in
           if 2 <=? HL - 1 then build_tree_loop4 f s4 t (node + 1) else s4)
    /\ (forall f, build_tree_loop4 (S f) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) t node
         = let s4 := U2 FC2' DL2' HP2' (HL - 1) (HM - 2) DP2' BC2 OL SL MC2 in
           if 2 <=? HL - 1 then build_tree_loop4 f s4 t (node + 1) else s4)
    /\ HR2 (fun u => V u \/ u = node) (fun u => D u \/ u = m \/ u = n)
           (U1 FC1' DL1' HP1' (HL - 1) (HM - 2) DP1' BC1 OL SL MC1) (U2 FC2' DL2' HP2' (HL - 1) (HM - 2) DP2' BC2 OL SL MC2)
    /\ (forall i, HM - 2 <= i < 573 -> D (arr_get HP1' i) \/ arr_get HP1' i = m \/ arr_get HP1' i = n)
    /\ (forall i, 0 <= i < E -> arr_get FC1' i = arr_get FC1 i).
Proof.
  intros R HHL HHM H573 Hn1 Hn2 TD.
  pose proof (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (LFC1 & LFC2 & LDL1 & LDL2 & LHP1 & LHP2 & LDP1 & LDP2 & LBC1 & LBC2).
  pose proof E_TS as HE.
  pose proof (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as AFC. pose proof (hu_dl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as ADL.
  pose proof (hu_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as ADP. pose proof (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as AHP.
  pose proof (hu_V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as HV.

  set (n := arr_get HP1 1).
  destruct (AHP 1 ltac:(unfold live; lia)) as [E2n Vn]. fold n in E2n, Vn.
  destruct (AHP HL ltac:(unfold live; lia)) as [E2l Vl].
  set (HPa1 := arr_set HP1 1 (arr_get HP1 HL)). set (HPa2 := arr_set HP2 1 (arr_get HP1 HL)).
  assert (Ra : HR2 V D (U1 FC1 DL1 HPa1 (HL - 1) HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HPa2 (HL - 1) HM DP2 BC2 OL SL MC2)).
  { apply HR2_U; try assumption; try (subst HPa1 HPa2; rewrite arr_len_set; assumption).
    intros j Hj. subst HPa1 HPa2. rewrite !arr_get_set. unfold arr_inb. rewrite LHP1, LHP2.
    destruct (Z.eqb_spec 1 j) as [<-|N]; cbn [andb]; [split; [reflexivity | exact Vl]|].
    apply AHP. unfold live in *; lia. }
  destruct (pqdownheap_relU V D FC1 DL1 HPa1 DP1 BC1 FC2 DL2 HPa2 DP2 BC2 (HL - 1) HM OL SL MC1 MC2 1 Ra ltac:(lia) ltac:(lia))
    as (HPb1 & HPb2 & Eb1 & Eb2 & Rb & Ob & Lb).
  pose proof (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rb) as AHPb.
  set (m := arr_get HPb1 1).
  destruct (AHPb 1 ltac:(unfold live; lia)) as [E2m Vm]. fold m in E2m, Vm.
  pose proof (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rb) as (_ & _ & _ & _ & _ & LHPb2 & _).

  set (fq := arr_get FC1 n + arr_get FC1 m).
  set (dq := (if arr_get DP1 m <=? arr_get DP1 n then arr_get DP1 n else arr_get DP1 m) + 1).
  assert (Efq : arr_get FC2 n + arr_get FC2 m = fq) by (subst fq; rewrite <- !(AG_get _ _ _ _ AFC) by (right; assumption); reflexivity).
  assert (Edq : (if arr_get DP2 m <=? arr_get DP2 n then arr_get DP2 n else arr_get DP2 m) + 1 = dq)
    by (subst dq; rewrite <- !(AG_get _ _ _ _ ADP) by assumption; reflexivity).
  set (FC1' := arr_set FC1 node (wrap16 fq)). set (FC2' := arr_set FC2 node (wrap16 fq)).
  set (DL1' := arr_set (arr_set DL1 m (wrap16 node)) n (wrap16 node)). set (DL2' := arr_set (arr_set DL2 m (wrap16 node)) n (wrap16 node)).
  set (DP1' := arr_set DP1 node (wrap8 dq)). set (DP2' := arr_set DP2 node (wrap8 dq)).
  set (HPc1 := arr_set (arr_set (arr_set HPb1 (HM - 1) n) (HM - 2) m) 1 node).
  set (HPc2 := arr_set (arr_set (arr_set HPb2 (HM - 1) n) (HM - 2) m) 1 node).
  pose proof (HV n Vn) as Rn. pose proof (HV m Vm) as Rm.
  assert (Rc : HR2 (fun u => V u \/ u = node) (fun u => D u \/ u = m \/ u = n)
                 (U1 FC1' DL1' HPc1 (HL - 1) (HM - 2) DP1' BC1 OL SL MC1) (U2 FC2' DL2' HPc2 (HL - 1) (HM - 2) DP2' BC2 OL SL MC2)).
  { apply HR2_U; try assumption; try (subst FC1' FC2' DL1' DL2' DP1' DP2' HPc1 HPc2; rewrite !arr_len_set; first [assumption | lia]).
    - subst FC1' FC2'. eapply AG_mono; [apply AG_set_ext; [exact AFC | lia]|].
      intros i [X|[X| ->]]; [left; left; exact X | left; right; exact X | right; reflexivity].
    - subst DL1' DL2'. eapply AG_mono; [apply AG_set_ext; [apply AG_set_ext; [exact ADL | lia] | rewrite arr_len_set; lia]|].
      intros i [X|[-> | ->]]; [left; left; exact X | left; right; reflexivity | right; reflexivity].
    - subst DP1' DP2'. apply AG_set_ext; [exact ADP | lia].
    - intros j Hj. subst HPc1 HPc2. rewrite !arr_get_set. unfold arr_inb. rewrite !arr_len_set, Lb, LHPb2.
      destruct (Z.eqb_spec 1 j) as [<-|N1]; cbn [andb].
      { replace ((0 <=? 1) && (1 <? 573)) with true by reflexivity. split; [reflexivity | right; reflexivity]. }
      destruct (Z.eqb_spec (HM - 2) j) as [<-|N2]; cbn [andb].
      { replace ((0 <=? HM - 2) && (HM - 2 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        split; [reflexivity | left; exact Vm]. }
      destruct (Z.eqb_spec (HM - 1) j) as [<-|N3]; cbn [andb].
      { replace ((0 <=? HM - 1) && (HM - 1 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        split; [reflexivity | left; exact Vn]. }
      destruct (AHPb j ltac:(unfold live in *; lia)) as [A B]. split; [exact A | left; exact B].
    - intros u [X| ->]; [exact (HV u X) | lia]. }
  assert (LHPc1 : arr_len HPc1 = 573) by (subst HPc1; rewrite !arr_len_set; exact Lb).
  destruct (pqdownheap_relU _ _ FC1' DL1' HPc1 DP1' BC1 FC2' DL2' HPc2 DP2' BC2 (HL - 1) (HM - 2) OL SL MC1 MC2 1 Rc ltac:(lia) ltac:(lia))
    as (HPd1 & HPd2 & Ed1 & Ed2 & Rd & Od & Ld).
  exists FC1', DL1', HPd1, DP1', FC2', DL2', HPd2, DP2', n, m.
  split; [exact Vn|]. split; [exact Vm|].
  split.
  { intros f. rewrite loop4_unfold. unfold SMALLEST. cbv zeta. autorewrite with btupd.
    fold n. fold HPa1. rewrite Eb1. autorewrite with btupd. fold m.
    replace (HM - 1 - 1) with (HM - 2) by lia.
    fold fq. fold FC1'. fold dq. fold DP1'. fold DL1'. fold HPc1.
    rewrite Ed1. autorewrite with btupd. reflexivity. }
  split.
  { intros f. rewrite loop4_unfold. unfold SMALLEST. cbv zeta. autorewrite with btupd.
    rewrite E2n, E2l. fold HPa2. rewrite Eb2. autorewrite with btupd. rewrite E2m.
    replace (HM - 1 - 1) with (HM - 2) by lia.
    rewrite Efq, Edq. fold FC2'. fold DP2'. fold DL2'. fold HPc2.
    rewrite Ed2. autorewrite with btupd. reflexivity. }
  split; [exact Rd|].
  split.
  { intros i Hi. rewrite (Od i) by lia. subst HPc1. rewrite !arr_get_set. unfold arr_inb. rewrite !arr_len_set, Lb.
    destruct (Z.eqb_spec 1 i) as [<-|N1]; [exfalso; lia|]. cbn [andb].
    destruct (Z.eqb_spec (HM - 2) i) as [<-|N2]; cbn [andb].
    { replace ((0 <=? HM - 2) && (HM - 2 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). right; left; reflexivity. }
    destruct (Z.eqb_spec (HM - 1) i) as [<-|N3]; cbn [andb].
    { replace ((0 <=? HM - 1) && (HM - 1 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). right; right; reflexivity. }
    left. rewrite (Ob i) by lia. subst HPa1. rewrite arr_get_set. destruct (Z.eqb_spec 1 i); [exfalso; lia|]. cbn [andb]. apply TD. lia. }
  intros i Hi. subst FC1'. rewrite arr_get_set. destruct (Z.eqb_spec node i); [exfalso; lia | reflexivity].
Qed.

Lemma loop4_relU : forall f j L V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 OL SL MC1 MC2,
  HR2 V D (U1 FC1 DL1 HP1 (L - j) (573 - 2 * j) DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 (L - j) (573 - 2 * j) DP2 BC2 OL SL MC2) ->
  2 <= L <= E -> 0 <= j <= L - 2 -> (Z.of_nat f >= L - j - 1) ->
  (forall i, 573 - 2 * j <= i < 573 -> D (arr_get HP1 i)) ->
  exists FC1' DL1' HP1' DP1' FC2' DL2' HP2' DP2' (V' D' : Z -> Prop),
    build_tree_loop4 f (U1 FC1 DL1 HP1 (L - j) (573 - 2 * j) DP1 BC1 OL SL MC1) t (E + j) = U1 FC1' DL1' HP1' 1 (573 - 2 * (L - 1)) DP1' BC1 OL SL MC1
    /\ build_tree_loop4 f (U2 FC2 DL2 HP2 (L - j) (573 - 2 * j) DP2 BC2 OL SL MC2) t (E + j) = U2 FC2' DL2' HP2' 1 (573 - 2 * (L - 1)) DP2' BC2 OL SL MC2
    /\ HR2 V' D' (U1 FC1' DL1' HP1' 1 (573 - 2 * (L - 1)) DP1' BC1 OL SL MC1) (U2 FC2' DL2' HP2' 1 (573 - 2 * (L - 1)) DP2' BC2 OL SL MC2)
    /\ (forall i, 573 - 2 * (L - 1) <= i < 573 -> D' (arr_get HP1' i))
    /\ (forall u, V u -> V' u) /\ (forall u, D u -> D' u) /\ (forall u, V' u -> V u \/ E <= u)
    /\ (forall i, 0 <= i < E -> arr_get FC1' i = arr_get FC1 i).
Proof.
  induction f as [|f IH]; intros j L V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 OL SL MC1 MC2 R HL Hj Hf TD; [lia|].
  pose proof E_TS as HE.
  destruct (loop4_step_relU V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 (L - j) (573 - 2 * j) OL SL MC1 MC2 (E + j) R
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) TD)
    as (FC1a & DL1a & HP1a & DP1a & FC2a & DL2a & HP2a & DP2a & n & m & Vn & Vm & EQ1 & EQ2 & Ra & TDa & FE).
  rewrite (EQ1 f), (EQ2 f). cbv zeta.
  destruct (Z.leb_spec 2 (L - j - 1)) as [C|C].
  - replace (L - j - 1) with (L - (j + 1)) in Ra |- * by lia.
    replace (573 - 2 * j - 2) with (573 - 2 * (j + 1)) in Ra, TDa |- * by lia.
    replace (E + j + 1) with (E + (j + 1)) by lia.
    destruct (IH (j + 1) L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; exact (TDa i Hi)))
      as (FC1' & DL1' & HP1' & DP1' & FC2' & DL2' & HP2' & DP2' & V' & D' & E1 & E2 & R' & TD' & HV1 & HD1 & HV2 & FE').
    exists FC1', DL1', HP1', DP1', FC2', DL2', HP2', DP2', V', D'.
    split; [exact E1|]. split; [exact E2|]. split; [exact R'|]. split; [exact TD'|].
    split; [intros u Hu; apply HV1; left; exact Hu|].
    split; [intros u Hu; apply HD1; left; exact Hu|].
    split; [intros u Hu; destruct (HV2 u Hu) as [[X| ->]|X]; [left; exact X | right; lia | right; exact X]|].
    intros i Hi. rewrite (FE' i Hi). apply FE. exact Hi.
  - exists FC1a, DL1a, HP1a, DP1a, FC2a, DL2a, HP2a, DP2a, (fun u => V u \/ u = E + j), (fun u => D u \/ u = m \/ u = n).
    replace (L - j - 1) with 1 in Ra |- * by lia.
    replace (573 - 2 * j - 2) with (573 - 2 * (L - 1)) in Ra, TDa |- * by lia.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Ra|]. split; [exact TDa|].
    split; [intros u Hu; left; exact Hu|]. split; [intros u Hu; left; exact Hu|].
    split; [intros u [X| ->]; [left; exact X | right; lia]|].
    exact FE.
Qed.

End Flat.
End BT.
