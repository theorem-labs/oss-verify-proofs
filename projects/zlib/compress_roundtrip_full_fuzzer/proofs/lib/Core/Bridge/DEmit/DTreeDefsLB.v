(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                          with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.DTreeDefs — the definitions group D's tree pairs share.

    The trees are compared on RT's [TSt] alone: [trel] is [IRelDefl.tree_rel]
    with the [TSt] in place of [d_ts t] ([tree_rel_trel]).  [DTreeIface]
    states the tree pairs over these and re-exports their proofs.

    Ownership: group D (pc-deflate). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.TreeModel ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.SendModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.RefSendTree4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Definition trel (s : ubsan_halts.Z.DeflateState.deflate_state) (ts : PngModel.Trees.TSt) : Prop :=
  let L := PngModel.Trees.ts_trees ts PngModel.Trees.TK_L in
  let D := PngModel.Trees.ts_trees ts PngModel.Trees.TK_D in
  let B := PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL in
  arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc s) (PngModel.Trees.tr_fc L) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl s) (PngModel.Trees.tr_dl L) 0
    ubsan_halts.Z.DeflateState.HEAP_SIZE
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc s) (PngModel.Trees.tr_fc D) 0 (2 *
    ubsan_halts.Z.DeflateState.D_CODES + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl s) (PngModel.Trees.tr_dl D) 0 (2 *
    ubsan_halts.Z.DeflateState.D_CODES + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_bl_tree_fc s) (PngModel.Trees.tr_fc B) 0 (2 *
    ubsan_halts.Z.DeflateState.BL_CODES + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_bl_tree_dl s) (PngModel.Trees.tr_dl B) 0 (2 *
    ubsan_halts.Z.DeflateState.BL_CODES + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_bl_count s) (PngModel.Trees.ts_blcount ts) 0
    (ubsan_halts.Z.DeflateState.MAX_BITS + 1)
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_heap s) (PngModel.Trees.ts_heap ts) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE
  /\ arr_rel (ubsan_halts.Z.DeflateState.ds_depth s) (PngModel.Trees.ts_depth ts) 0 ubsan_halts.Z.DeflateState.HEAP_SIZE
  /\ ubsan_halts.Z.DeflateState.ds_l_max_code s = PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_L
  /\ ubsan_halts.Z.DeflateState.ds_d_max_code s = PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_D
  /\ ubsan_halts.Z.DeflateState.ds_bl_max_code s = PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_BL
  /\ ubsan_halts.Z.DeflateState.ds_heap_len s = PngModel.Trees.ts_heaplen ts /\ ubsan_halts.Z.DeflateState.ds_heap_max s
    = PngModel.Trees.ts_heapmax ts
  /\ ubsan_halts.Z.DeflateState.ds_opt_len s = PngModel.Trees.ts_optlen ts /\ ubsan_halts.Z.DeflateState.ds_static_len s
    = PngModel.Trees.ts_statlen ts
  /\ ubsan_halts.Z.DeflateState.ds_matches s = PngModel.Trees.ts_matches ts.

Lemma tree_rel_trel : forall s t, tree_rel s t <-> trel s (RtDeflate14.d_ts t).
Proof. intros s t. split; intros H; exact H. Qed.

(** S5's tree ids as RT's tree kinds. *)
Definition tk_of (t : ubsan_halts.Z.DeflateState.tree_id) : Z :=
  match t with ubsan_halts.Z.DeflateState.TL => PngModel.Trees.TK_L | ubsan_halts.Z.DeflateState.TD =>
    PngModel.Trees.TK_D | ubsan_halts.Z.DeflateState.TB => PngModel.Trees.TK_BL end.

(** RT's [scan_tree] returns the guarded tree and the new [bl_tree];
    [build_bl_tree] installs both. *)
Definition scan_ts (k mc : Z) (ts : PngModel.Trees.TSt) : PngModel.Trees.TSt :=
  let p := PngModel.Trees.scan_tree (PngModel.Trees.ts_trees ts k) mc (PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL)
    in
  PngModel.Trees.set_tree PngModel.Trees.TK_BL (snd p) (PngModel.Trees.set_tree k (fst p) ts).

(** The code lengths [scan_tree]/[send_tree] walk are at most 15 up to
    [mc] (so every [bl_tree] index they touch is below 19), and the guard
    slot [mc + 1] is inside the array. *)
Definition scan_ok (s : ubsan_halts.Z.DeflateState.deflate_state) (t : ubsan_halts.Z.DeflateState.tree_id) (mc : Z) :
  Prop :=
  t <> ubsan_halts.Z.DeflateState.TB /\ 0 <= mc /\ mc + 1 < ubsan_halts.Z.TreeModel.tsize t
  /\ (forall i, 0 <= i <= mc -> 0 <= ubsan_halts.Z.DeflateState.Len s t i <= 15).

(** The bit-length tree's code lengths are usable [send_bits] lengths. *)
Definition bl_lens_ok (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  forall i, 0 <= i < ubsan_halts.Z.DeflateState.BL_CODES -> 0 <= ubsan_halts.Z.DeflateState.Len s
    ubsan_halts.Z.DeflateState.TB i <= 16.
