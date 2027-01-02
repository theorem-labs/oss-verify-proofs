(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                           with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.DEmitIface — group D's day-1 statement file (part C of        2.2).

    The four pair statements group M's [deflate_fast] / [deflate_slow] call:
    the two symbol tallies and the two block flushes.  Group D proves them
    in its own files under [Bridge/DEmit/]; this file re-exports each proof
    under the frozen statement (the tallies: [BrTally]; the flushes:
    [BrFlushBlock] on pair D22, [BrTrFlushLB.br_tr_flush_block]; all four are
    closed under the global context).  Frozen once published: a change goes
    through the part C lead (              ).

    Every statement has the shape of the proved pairs ([BrBits], [BrFlush]):
    the deflate relation [dst_rel] on entry plus named side conditions, then
    [dst_rel] again between the two models' results, equality of the returned
    value, and the side condition back for the next call.

    The side conditions (defined in [DEmitDefs], re-exported here) are
    S5-only predicates ([dst_rel] already carries the RT side), all over the
    EMISSION fields of S5's state, so M's matching and window code leaves
    them alone ([em_inv_frame]):

    - [em_core s]: S5's own flush-entry record [Z.RefDeflSafeFB.fb_entry]
      (S5's safety proof establishes it at every flush point:
      [RefDeflSafeLF.DC_fb_entry]) minus its window and [strstart] fields,
      plus an empty pending queue and room in [total_out].  From it and
      [fb_lz], S5's closed [FB_CALL] gives that a block's emission stays
      inside [pending_buf] and never overwrites a symbol before it is read,
      which is what lets S5's aliased [sym_buf] agree with RT's separate one.
    - [em_inv s]: [em_core s] with room for one more symbol (the state
      between two trips of the deflate loops).
    - [fb_lz t]: the window/[strstart] facts a flush needs, stated on RT's
      side over [d_cfg] and [d_ls] only (group M's matching invariant
      implies it).

    Ownership: group D (pc-deflate).  Reviewer: the part C lead. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.TreeModel ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Core.Bridge.DEmit.DEmitDefsLB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.BrTallyLB
  Core.Bridge.DEmit.BrFlushBlockLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair statements group M calls                                     *)
(* ------------------------------------------------------------------------- *)

(** [_tr_tally_lit] (pair D21).  No condition on [c] (both models store
    [c mod 256]).  Proved: [BrTallyLB.br_tr_tally_lit]. *)
Theorem pair_tr_tally_lit : forall s t pre_out pre_in c,
  dst_rel s t pre_out pre_in -> em_inv s ->
  dst_rel (fst (ubsan_halts.Z.Trees.tr_tally_lit s c))
          (RtDeflate14.setD_ts (snd (PngModel.Trees.tr_tally_lit c (Chunk.dg_sym_end (RtDeflate14.d_cfg t))
            (RtDeflate14.d_ts t))) t)
          pre_out pre_in
  /\ snd (ubsan_halts.Z.Trees.tr_tally_lit s c) = fst (PngModel.Trees.tr_tally_lit c (Chunk.dg_sym_end
    (RtDeflate14.d_cfg t)) (RtDeflate14.d_ts t))
  /\ em_core (fst (ubsan_halts.Z.Trees.tr_tally_lit s c))
  /\ (snd (ubsan_halts.Z.Trees.tr_tally_lit s c) = false -> em_inv (fst (ubsan_halts.Z.Trees.tr_tally_lit s c))).
Proof. exact BrTallyLB.br_tr_tally_lit. Qed.

(** [_tr_tally_dist] (pair D21).  The [dst_rel] half needs nothing of
    [distance]/[length]; [1 <= distance <= 32768] is for [em_core] (a stored
    distance of 0 would read back as a literal and break [freq_hist]).
    Proved: [BrTallyLB.br_tr_tally_dist]. *)
Theorem pair_tr_tally_dist : forall s t pre_out pre_in distance length,
  dst_rel s t pre_out pre_in -> em_inv s -> 1 <= distance <= 32768 ->
  dst_rel (fst (ubsan_halts.Z.Trees.tr_tally_dist s distance length))
          (RtDeflate14.setD_ts (snd (PngModel.Trees.tr_tally_dist distance length (Chunk.dg_sym_end (RtDeflate14.d_cfg
            t)) (RtDeflate14.d_ts t))) t)
          pre_out pre_in
  /\ snd (ubsan_halts.Z.Trees.tr_tally_dist s distance length)
     = fst (PngModel.Trees.tr_tally_dist distance length (Chunk.dg_sym_end (RtDeflate14.d_cfg t)) (RtDeflate14.d_ts t))
  /\ em_core (fst (ubsan_halts.Z.Trees.tr_tally_dist s distance length))
  /\ (snd (ubsan_halts.Z.Trees.tr_tally_dist s distance length) = false -> em_inv (fst
    (ubsan_halts.Z.Trees.tr_tally_dist s distance length))).
Proof. exact BrTallyLB.br_tr_tally_dist. Qed.

(** [FLUSH_BLOCK_ONLY] (pair D23).  When [avail_out] is left non-zero the
    queue has drained and the next block starts empty, so [em_inv] holds
    again. *)
Theorem pair_flush_block_only : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (ubsan_halts.Z.DeflateLz.flush_block_only s last) (RtDeflate14.flush_block_only last t) pre_out pre_in
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
    (ubsan_halts.Z.DeflateLz.flush_block_only s last)) <> 0 -> em_inv (ubsan_halts.Z.DeflateLz.flush_block_only s
    last)).
Proof. exact BrFlushBlockLB.br_flush_block_only. Qed.

(** [FLUSH_BLOCK] (pair D23): the same, plus the early-return block state. *)
Theorem pair_flush_block : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (fst (ubsan_halts.Z.DeflateBlk.flush_block s last)) (snd (RtDeflate14.flush_block last t)) pre_out pre_in
  /\ option_map bs_of (snd (ubsan_halts.Z.DeflateBlk.flush_block s last)) = fst (RtDeflate14.flush_block last t)
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.flush_block s last))) <> 0 -> em_inv (fst (ubsan_halts.Z.DeflateBlk.flush_block s last))).
Proof. exact BrFlushBlockLB.br_flush_block. Qed.
