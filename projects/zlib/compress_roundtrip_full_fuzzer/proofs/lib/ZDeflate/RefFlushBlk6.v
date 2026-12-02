(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module names for the proof library of zlib/compress_roundtrip_full_fuzzer; the Require of the removed TreesRod and BuildTreeRod (addresses of another zlib build) dropped. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import DSLayout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import FillWinMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import TreeMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import BitsModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import BitsModel2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import TreesTab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import CompressModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ScanModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require  GenCodesModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefBitsLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefBitsFwd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefBuildTreeLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefBuildTree1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefBuildTree9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefTrStored_run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefSendTree1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefSendTree4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefCompressBlk1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefScanTree_run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefTrInit_run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefFlushBlk1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefFlushBlk2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefFlushBlk3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefFlushBlk4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefFlushBlk5.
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

Local Ltac nf := cbn [RefBuildTree1.stF].

Local Ltac sideF := try solve [ intros; apply (RefBuildTree5.extra_view_bound' TL) ].

Lemma bbl_step : forall f X mb mb' c, 3 <= mb -> mb' = mb - 1 -> arr_get bl_order_a mb = c ->
  build_bl_tree_loop (Datatypes.S f) X mb = if Len X TB c =? 0 then build_bl_tree_loop f X mb' else mb.
Proof.
  intros f X mb mb' c Hmb -> <-. cbn [build_bl_tree_loop].
  replace (3 <=? mb) with true by (symmetry; apply Z.leb_le; lia).
  destruct (Len X TB (arr_get bl_order_a mb) =? 0); reflexivity.
Qed.

End Walk.