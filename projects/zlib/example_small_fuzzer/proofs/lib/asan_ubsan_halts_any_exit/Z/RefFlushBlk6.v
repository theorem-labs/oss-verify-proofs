(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefBuildTree9.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefTrStored_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefScanTree_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefTrInit_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefFlushBlk1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefFlushBlk2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefFlushBlk3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefFlushBlk4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefFlushBlk5.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefBuildTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.BuildTreeRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require SendModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ScanModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require  GenCodesModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefSendTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefBitsFwd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefBuildTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefBuildTreeLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefBuildTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefBuildTree1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefBuildTree9.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefTrStored_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefSendTree4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefSendTree1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefSendTree4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefCompressBlk1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefScanTree_run.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefTrInit_run.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefFlushBlk1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefFlushBlk2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefFlushBlk3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefFlushBlk4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefFlushBlk5.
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
Variable buf : option Z.
Variable bufp : Z.
Variable len : Z.
Variable last : Z.
Local Notation PB := (p_pending_buf p).
Local Notation SP := (sp - 80).

Local Ltac nf := cbn [OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefBuildTree1.stF].

Local Ltac sideF := try solve [ intros; apply (RefBuildTree5.extra_view_bound' TL) ].
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma bbl_step : forall f X mb mb' c, 3 <= mb -> mb' = mb - 1 -> arr_get bl_order_a mb = c ->
  build_bl_tree_loop (Datatypes.S f) X mb = if Len X TB c =? 0 then build_bl_tree_loop f X mb' else mb.
Proof.
  intros f X mb mb' c Hmb -> <-. cbn [build_bl_tree_loop].
  replace (3 <=? mb) with true by (symmetry; apply Z.leb_le; lia).
  destruct (Len X TB (arr_get bl_order_a mb) =? 0); reflexivity.
Qed.

Lemma bbl_two : forall f X, build_bl_tree_loop f X 2 = 2.
Proof. intros [|f] X; reflexivity. Qed.

Lemma ite_t : forall (a b : Z), (if 0 =? 0 then a else b) = a.
Proof. intros. reflexivity. Qed.
Lemma ite_f : forall v (a b : Z), v <> 0 -> (if v =? 0 then a else b) = b.
Proof. intros v a b H. destruct (Z.eqb_spec v 0); [lia | reflexivity]. Qed.

Lemma bls_0 : forall X, Len X TB 15 <> 0 -> build_bl_tree_loop 17%nat X 18 = 18.
Proof.
  intros X  NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_1 : forall X, Len X TB 15 = 0 -> Len X TB 1 <> 0 -> build_bl_tree_loop 17%nat X 18 = 17.
Proof.
  intros X Z0 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_2 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 <> 0 -> build_bl_tree_loop 17%nat X 18 = 16.
Proof.
  intros X Z0 Z1 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_3 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 <> 0 -> build_bl_tree_loop 17%nat X 18 = 15.
Proof.
  intros X Z0 Z1 Z2 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_4 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 <> 0 -> build_bl_tree_loop 17%nat X 18 = 14.
Proof.
  intros X Z0 Z1 Z2 Z3 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_5 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 <> 0 -> build_bl_tree_loop 17%nat X 18 = 13.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_6 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 <> 0 -> build_bl_tree_loop 17%nat X 18 = 12.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_7 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 = 0 -> Len X TB 4 <> 0 -> build_bl_tree_loop 17%nat X 18 = 11.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 Z6 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite Z6, ite_t.
  rewrite (bbl_step 9%nat X 11 10 4) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_8 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 = 0 -> Len X TB 4 = 0 -> Len X TB 11 <> 0 -> build_bl_tree_loop 17%nat X 18 = 10.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite Z6, ite_t.
  rewrite (bbl_step 9%nat X 11 10 4) by (lia || reflexivity). rewrite Z7, ite_t.
  rewrite (bbl_step 8%nat X 10 9 11) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_9 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 = 0 -> Len X TB 4 = 0 -> Len X TB 11 = 0 -> Len X TB 5 <> 0 -> build_bl_tree_loop 17%nat X 18 = 9.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite Z6, ite_t.
  rewrite (bbl_step 9%nat X 11 10 4) by (lia || reflexivity). rewrite Z7, ite_t.
  rewrite (bbl_step 8%nat X 10 9 11) by (lia || reflexivity). rewrite Z8, ite_t.
  rewrite (bbl_step 7%nat X 9 8 5) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_10 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 = 0 -> Len X TB 4 = 0 -> Len X TB 11 = 0 -> Len X TB 5 = 0 -> Len X TB 10 <> 0 -> build_bl_tree_loop 17%nat X 18 = 8.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite Z6, ite_t.
  rewrite (bbl_step 9%nat X 11 10 4) by (lia || reflexivity). rewrite Z7, ite_t.
  rewrite (bbl_step 8%nat X 10 9 11) by (lia || reflexivity). rewrite Z8, ite_t.
  rewrite (bbl_step 7%nat X 9 8 5) by (lia || reflexivity). rewrite Z9, ite_t.
  rewrite (bbl_step 6%nat X 8 7 10) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_11 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 = 0 -> Len X TB 4 = 0 -> Len X TB 11 = 0 -> Len X TB 5 = 0 -> Len X TB 10 = 0 -> Len X TB 6 <> 0 -> build_bl_tree_loop 17%nat X 18 = 7.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite Z6, ite_t.
  rewrite (bbl_step 9%nat X 11 10 4) by (lia || reflexivity). rewrite Z7, ite_t.
  rewrite (bbl_step 8%nat X 10 9 11) by (lia || reflexivity). rewrite Z8, ite_t.
  rewrite (bbl_step 7%nat X 9 8 5) by (lia || reflexivity). rewrite Z9, ite_t.
  rewrite (bbl_step 6%nat X 8 7 10) by (lia || reflexivity). rewrite Z10, ite_t.
  rewrite (bbl_step 5%nat X 7 6 6) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_12 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 = 0 -> Len X TB 4 = 0 -> Len X TB 11 = 0 -> Len X TB 5 = 0 -> Len X TB 10 = 0 -> Len X TB 6 = 0 -> Len X TB 9 <> 0 -> build_bl_tree_loop 17%nat X 18 = 6.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite Z6, ite_t.
  rewrite (bbl_step 9%nat X 11 10 4) by (lia || reflexivity). rewrite Z7, ite_t.
  rewrite (bbl_step 8%nat X 10 9 11) by (lia || reflexivity). rewrite Z8, ite_t.
  rewrite (bbl_step 7%nat X 9 8 5) by (lia || reflexivity). rewrite Z9, ite_t.
  rewrite (bbl_step 6%nat X 8 7 10) by (lia || reflexivity). rewrite Z10, ite_t.
  rewrite (bbl_step 5%nat X 7 6 6) by (lia || reflexivity). rewrite Z11, ite_t.
  rewrite (bbl_step 4%nat X 6 5 9) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_13 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 = 0 -> Len X TB 4 = 0 -> Len X TB 11 = 0 -> Len X TB 5 = 0 -> Len X TB 10 = 0 -> Len X TB 6 = 0 -> Len X TB 9 = 0 -> Len X TB 7 <> 0 -> build_bl_tree_loop 17%nat X 18 = 5.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite Z6, ite_t.
  rewrite (bbl_step 9%nat X 11 10 4) by (lia || reflexivity). rewrite Z7, ite_t.
  rewrite (bbl_step 8%nat X 10 9 11) by (lia || reflexivity). rewrite Z8, ite_t.
  rewrite (bbl_step 7%nat X 9 8 5) by (lia || reflexivity). rewrite Z9, ite_t.
  rewrite (bbl_step 6%nat X 8 7 10) by (lia || reflexivity). rewrite Z10, ite_t.
  rewrite (bbl_step 5%nat X 7 6 6) by (lia || reflexivity). rewrite Z11, ite_t.
  rewrite (bbl_step 4%nat X 6 5 9) by (lia || reflexivity). rewrite Z12, ite_t.
  rewrite (bbl_step 3%nat X 5 4 7) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_14 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 = 0 -> Len X TB 4 = 0 -> Len X TB 11 = 0 -> Len X TB 5 = 0 -> Len X TB 10 = 0 -> Len X TB 6 = 0 -> Len X TB 9 = 0 -> Len X TB 7 = 0 -> Len X TB 8 <> 0 -> build_bl_tree_loop 17%nat X 18 = 4.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite Z6, ite_t.
  rewrite (bbl_step 9%nat X 11 10 4) by (lia || reflexivity). rewrite Z7, ite_t.
  rewrite (bbl_step 8%nat X 10 9 11) by (lia || reflexivity). rewrite Z8, ite_t.
  rewrite (bbl_step 7%nat X 9 8 5) by (lia || reflexivity). rewrite Z9, ite_t.
  rewrite (bbl_step 6%nat X 8 7 10) by (lia || reflexivity). rewrite Z10, ite_t.
  rewrite (bbl_step 5%nat X 7 6 6) by (lia || reflexivity). rewrite Z11, ite_t.
  rewrite (bbl_step 4%nat X 6 5 9) by (lia || reflexivity). rewrite Z12, ite_t.
  rewrite (bbl_step 3%nat X 5 4 7) by (lia || reflexivity). rewrite Z13, ite_t.
  rewrite (bbl_step 2%nat X 4 3 8) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_15 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 = 0 -> Len X TB 4 = 0 -> Len X TB 11 = 0 -> Len X TB 5 = 0 -> Len X TB 10 = 0 -> Len X TB 6 = 0 -> Len X TB 9 = 0 -> Len X TB 7 = 0 -> Len X TB 8 = 0 -> Len X TB 0 <> 0 -> build_bl_tree_loop 17%nat X 18 = 3.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 NZ.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite Z6, ite_t.
  rewrite (bbl_step 9%nat X 11 10 4) by (lia || reflexivity). rewrite Z7, ite_t.
  rewrite (bbl_step 8%nat X 10 9 11) by (lia || reflexivity). rewrite Z8, ite_t.
  rewrite (bbl_step 7%nat X 9 8 5) by (lia || reflexivity). rewrite Z9, ite_t.
  rewrite (bbl_step 6%nat X 8 7 10) by (lia || reflexivity). rewrite Z10, ite_t.
  rewrite (bbl_step 5%nat X 7 6 6) by (lia || reflexivity). rewrite Z11, ite_t.
  rewrite (bbl_step 4%nat X 6 5 9) by (lia || reflexivity). rewrite Z12, ite_t.
  rewrite (bbl_step 3%nat X 5 4 7) by (lia || reflexivity). rewrite Z13, ite_t.
  rewrite (bbl_step 2%nat X 4 3 8) by (lia || reflexivity). rewrite Z14, ite_t.
  rewrite (bbl_step 1%nat X 3 2 0) by (lia || reflexivity). rewrite (ite_f _ _ _ NZ). reflexivity.
Qed.

Lemma bls_16 : forall X, Len X TB 15 = 0 -> Len X TB 1 = 0 -> Len X TB 14 = 0 -> Len X TB 2 = 0 -> Len X TB 13 = 0 -> Len X TB 3 = 0 -> Len X TB 12 = 0 -> Len X TB 4 = 0 -> Len X TB 11 = 0 -> Len X TB 5 = 0 -> Len X TB 10 = 0 -> Len X TB 6 = 0 -> Len X TB 9 = 0 -> Len X TB 7 = 0 -> Len X TB 8 = 0 -> Len X TB 0 = 0 -> build_bl_tree_loop 17%nat X 18 = 2.
Proof.
  intros X Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 Z15.
  rewrite (bbl_step 16%nat X 18 17 15) by (lia || reflexivity). rewrite Z0, ite_t.
  rewrite (bbl_step 15%nat X 17 16 1) by (lia || reflexivity). rewrite Z1, ite_t.
  rewrite (bbl_step 14%nat X 16 15 14) by (lia || reflexivity). rewrite Z2, ite_t.
  rewrite (bbl_step 13%nat X 15 14 2) by (lia || reflexivity). rewrite Z3, ite_t.
  rewrite (bbl_step 12%nat X 14 13 13) by (lia || reflexivity). rewrite Z4, ite_t.
  rewrite (bbl_step 11%nat X 13 12 3) by (lia || reflexivity). rewrite Z5, ite_t.
  rewrite (bbl_step 10%nat X 12 11 12) by (lia || reflexivity). rewrite Z6, ite_t.
  rewrite (bbl_step 9%nat X 11 10 4) by (lia || reflexivity). rewrite Z7, ite_t.
  rewrite (bbl_step 8%nat X 10 9 11) by (lia || reflexivity). rewrite Z8, ite_t.
  rewrite (bbl_step 7%nat X 9 8 5) by (lia || reflexivity). rewrite Z9, ite_t.
  rewrite (bbl_step 6%nat X 8 7 10) by (lia || reflexivity). rewrite Z10, ite_t.
  rewrite (bbl_step 5%nat X 7 6 6) by (lia || reflexivity). rewrite Z11, ite_t.
  rewrite (bbl_step 4%nat X 6 5 9) by (lia || reflexivity). rewrite Z12, ite_t.
  rewrite (bbl_step 3%nat X 5 4 7) by (lia || reflexivity). rewrite Z13, ite_t.
  rewrite (bbl_step 2%nat X 4 3 8) by (lia || reflexivity). rewrite Z14, ite_t.
  rewrite (bbl_step 1%nat X 3 2 0) by (lia || reflexivity). rewrite Z15, ite_t.
  apply bbl_two.
Qed.


Lemma pb_Len : forall X c, 0 <= arr_get (ds_bl_tree_dl X) c < 65536 -> pb (ds_bl_tree_dl X) c = Len X TB c.
Proof. intros X c H. unfold pb, Len, tree_dl. apply Z.mod_small. exact H. Qed.

End Walk.
