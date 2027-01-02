(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                           with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.DTreeIface — group D's tree pairs, as D22 ([BrFbPre], [BrFbEmit]) uses them.

    Pairs D26 (build_tree + pqdownheap), D27 (gen_bitlen), D28 (gen_codes,
    bi_reverse), D29 (scan_tree, send_tree), D30 (build_bl_tree,
    send_all_trees), D33 (detect_data_type) and D4 (init_block).  Each
    statement here is proved in its own file and re-exported:
    [BrBuildTree] (with [BrBuildTree0]-[BrBuildTree4]), [BrScanTree],
    [BrSendTree], [BrBlTree], [BrSendAll], [BrDetect], [BrInitBlock].
    Internal to group D (not consumed by other groups).

    The side conditions are S5's OWN safety predicates for the same calls
    ([GenBitlenModel.bt_safe], [RefSendTree4.send_tree_safe],
    [SendModel.sbs_ok]): S5's closed [FB_CALL] supplies all of them at a
    flush (inside [flush_ok]), and they give exactly what the bridge needs
    beyond the relation: every array index S5 touches is inside its array,
    every loop ends before its fuel runs out, and every emitting
    [send_bits] has room.

    [scan_tree]/[send_tree] also need [max_code < L_CODES]: RT's loops are
    fuelled [L_CODES + 3] steps where S5's run to [max_code]
    ([BrScanTreeLB.scan_cex] computes a disagreement at [max_code = 400]);
    [br_build_tree_mc] gives the bound for every tree [build_tree] made. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.TreeModel ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.SendModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.RefSendTree4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.BrSbs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Core.Bridge.DEmit.DTreeDefsLB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.BrBuildTreeLB
  Core.Bridge.DEmit.BrScanTreeLB Core.Bridge.DEmit.BrSendTreeLB Core.Bridge.DEmit.BrBlTreeLB
  Core.Bridge.DEmit.BrSendAllLB Core.Bridge.DEmit.BrDetectLB Core.Bridge.DEmit.BrInitBlockLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  D26-D28: build_tree (with pqdownheap, gen_bitlen, gen_codes)          *)
(* ------------------------------------------------------------------------- *)

Theorem br_build_tree : forall s ts t,
  trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s -> ubsan_halts.Z.GenBitlenModel.bt_safe s t ->
  trel (ubsan_halts.Z.Trees.build_tree s t) (PngModel.Trees.build_tree (tk_of t) ts).
Proof. exact BrBuildTreeLB.br_build_tree. Qed.

Theorem br_build_tree_mc : forall s ts t,
  trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s -> ubsan_halts.Z.GenBitlenModel.bt_safe s t ->
  -1 <= ubsan_halts.Z.DeflateState.max_code (ubsan_halts.Z.Trees.build_tree s t) t < ubsan_halts.Z.DeflateState.sd_elems
    t.
Proof. exact BrBuildTreeLB.br_build_tree_mc. Qed.

Theorem br_build_tree_lens : forall s ts t,
  trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s -> ubsan_halts.Z.GenBitlenModel.bt_safe s t ->
    ubsan_halts.Z.TreeModel.tree_lens (ubsan_halts.Z.Trees.build_tree s t).
Proof. exact BrBuildTreeLB.br_build_tree_lens. Qed.

Lemma rt_build_tree_frame : forall k ts,
  let ts' := PngModel.Trees.build_tree k ts in
  PngModel.Trees.ts_symbuf ts' = PngModel.Trees.ts_symbuf ts /\ PngModel.Trees.ts_symnext ts' =
    PngModel.Trees.ts_symnext ts
  /\ PngModel.Trees.ts_matches ts' = PngModel.Trees.ts_matches ts /\ PngModel.Trees.ts_bw ts' = PngModel.Trees.ts_bw ts.
Proof. exact BrBuildTreeLB.rt_build_tree_frame. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  D29: scan_tree / send_tree                                            *)
(* ------------------------------------------------------------------------- *)

Theorem br_scan_tree : forall s ts t mc,
  trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s -> scan_ok s t mc -> mc < ubsan_halts.Z.DeflateState.L_CODES ->
  trel (ubsan_halts.Z.Trees.scan_tree s t mc) (scan_ts (tk_of t) mc ts).
Proof. exact BrScanTreeLB.br_scan_tree'. Qed.

Theorem br_send_tree : forall s b ts t mc,
  bw_rel s b -> trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s -> scan_ok s t mc -> mc <
    ubsan_halts.Z.DeflateState.L_CODES -> bl_lens_ok s ->
  ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  ubsan_halts.Z.RefSendTree4.send_tree_safe (arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s)) s t mc ->
  bw_rel (ubsan_halts.Z.Trees.send_tree s t mc) (PngModel.Trees.send_tree (PngModel.Trees.ts_trees ts (tk_of t)) mc
    (PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL) b)
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.Trees.send_tree s t mc) = 0
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.send_tree s t mc)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof. exact BrSendTreeLB.br_send_tree'. Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  D30: build_bl_tree / send_all_trees                                   *)
(* ------------------------------------------------------------------------- *)

Theorem br_build_bl_tree : forall s ts,
  trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s ->
  scan_ok s ubsan_halts.Z.DeflateState.TL (ubsan_halts.Z.DeflateState.ds_l_max_code s) ->
    ubsan_halts.Z.DeflateState.ds_l_max_code s < ubsan_halts.Z.DeflateState.L_CODES ->
  scan_ok s ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code s) ->
  ubsan_halts.Z.GenBitlenModel.bt_safe (let s1 := ubsan_halts.Z.Trees.scan_tree s ubsan_halts.Z.DeflateState.TL
    (ubsan_halts.Z.DeflateState.ds_l_max_code s) in
               ubsan_halts.Z.Trees.scan_tree s1 ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code
                 s1)) ubsan_halts.Z.DeflateState.TB ->
  snd (ubsan_halts.Z.Trees.build_bl_tree s) = fst (PngModel.Trees.build_bl_tree ts)
  /\ trel (fst (ubsan_halts.Z.Trees.build_bl_tree s)) (snd (PngModel.Trees.build_bl_tree ts))
  /\ ubsan_halts.Z.TreeModel.tree_lens (fst (ubsan_halts.Z.Trees.build_bl_tree s)).
Proof. exact BrBlTreeLB.br_build_bl_tree. Qed.

(** [lc]/[dc]/[bc] are the counts the dynamic block header announces; the
    three room conditions are those of S5's [RefFlushBlk12.dyn_ok] (the
    block's 3-bit header call is the first of its [hd_calls], already sent
    when [send_all_trees] starts). *)
Theorem br_send_all_trees : forall s b ts lc dc bc,
  bw_rel s b -> trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  lc = ubsan_halts.Z.DeflateState.ds_l_max_code s + 1 -> dc = ubsan_halts.Z.DeflateState.ds_d_max_code s + 1 -> 0 <= bc
    <= 19 -> lc <= ubsan_halts.Z.DeflateState.L_CODES ->
  scan_ok s ubsan_halts.Z.DeflateState.TL (lc - 1) -> scan_ok s ubsan_halts.Z.DeflateState.TD (dc - 1) -> bl_lens_ok s
    ->
  ubsan_halts.Z.SendModel.sbs_ok (arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s)) s
    (ubsan_halts.Z.FlushBlockModel.sat_calls s lc dc bc) ->
  ubsan_halts.Z.RefSendTree4.send_tree_safe (arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s))
    (ubsan_halts.Z.SendModel.sbs_run s (ubsan_halts.Z.FlushBlockModel.sat_calls s lc dc bc))
    ubsan_halts.Z.DeflateState.TL (lc - 1) ->
  ubsan_halts.Z.RefSendTree4.send_tree_safe (arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s))
    (ubsan_halts.Z.Trees.send_tree (ubsan_halts.Z.SendModel.sbs_run s (ubsan_halts.Z.FlushBlockModel.sat_calls s lc dc
      bc)) ubsan_halts.Z.DeflateState.TL (lc - 1)) ubsan_halts.Z.DeflateState.TD (dc - 1) ->
  bw_rel (ubsan_halts.Z.Trees.send_all_trees s lc dc bc) (PngModel.Trees.send_all_trees lc dc bc (PngModel.Trees.set_bw
    b ts))
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.Trees.send_all_trees s lc dc bc) = 0
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.send_all_trees s lc dc bc)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof. exact BrSendAllLB.br_send_all_trees'. Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  D33: detect_data_type; D4: init_block                                 *)
(* ------------------------------------------------------------------------- *)

Theorem br_detect_data_type : forall s ts,
  trel s ts -> ubsan_halts.Z.Trees.detect_data_type s = PngModel.Trees.detect_data_type (PngModel.Trees.ts_trees ts
    PngModel.Trees.TK_L).
Proof. exact BrDetectLB.br_detect_data_type. Qed.

Theorem br_init_block : forall s ts,
  trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s ->
  trel (ubsan_halts.Z.Trees.init_block s) (PngModel.Trees.init_block ts)
  /\ ubsan_halts.Z.DeflateState.ds_sym_next (ubsan_halts.Z.Trees.init_block s) = PngModel.Trees.ts_symnext
    (PngModel.Trees.init_block ts)
  /\ PngModel.Trees.ts_symnext (PngModel.Trees.init_block ts) = 0
  /\ PngModel.Trees.ts_symbuf (PngModel.Trees.init_block ts) = PngModel.Trees.ts_symbuf ts /\ PngModel.Trees.ts_bw
    (PngModel.Trees.init_block ts) = PngModel.Trees.ts_bw ts.
Proof. exact BrInitBlockLB.br_init_block. Qed.

