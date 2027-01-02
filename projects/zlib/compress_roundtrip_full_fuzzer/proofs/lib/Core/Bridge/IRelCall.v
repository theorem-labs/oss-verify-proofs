(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCall — J2-M4: the S5-to-RT relation across deflate() calls (statements;               's DRAFT r0
      of       , built by              in its combined twin          ,           )

    (a) [M4a_boundary]: the call boundary.  (c) [em_core_b]: the emitter invariant between calls (the pending queue
    may be non-empty).  (b) [M4b_call]: deflate()'s top function at Z_NO_FLUSH / Z_FINISH from any related state,
    keeping the whole relation.  Statements only: the proofs are J2-M4's. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Local Open Scope Z_scope.


(** (a) The call boundary.  S5 builds a new stream record for each call (gzio's DInstance.call_strm).  RT's stream
    is cumulative: the caller replaces the unread input and the room.  The relation moves this call's consumed input
    and output into pre_in / pre_out, and the other five clusters do not mention the call. *)
Definition next_call_rt (t : RtDeflate14.DSt) (inp : list Z) (ao : Z) : RtDeflate14.DSt :=
  RtDeflate14.setD_strm (RtDeflate14.setZ_availout ao (RtDeflate14.setZ_in inp (RtDeflate14.d_strm t))) t.

(** What a call's new S5 stream record holds: the call's input array from 0, no output yet, the room, and the totals,
    adler and data_type carried over from the previous record. *)
Definition call_entry (c0 c : ubsan_halts.Z.DeflateState.cstrm) (inp : list Z) (ao : Z) : Prop :=
  arr_slice (ubsan_halts.Z.DeflateState.cs_input c) 0 (arr_len (ubsan_halts.Z.DeflateState.cs_input c)) = inp
  /\ (forall i, 0 <= i < arr_len (ubsan_halts.Z.DeflateState.cs_input c) -> 0 <= arr_get
    (ubsan_halts.Z.DeflateState.cs_input c) i < 256)
  /\ ubsan_halts.Z.DeflateState.cs_next_in c = 0 /\ ubsan_halts.Z.DeflateState.cs_avail_in c = Chunk.zlen inp
  /\ ubsan_halts.Z.DeflateState.cs_output c = [] /\ ubsan_halts.Z.DeflateState.cs_avail_out c = ao
  /\ ubsan_halts.Z.DeflateState.cs_total_in c = ubsan_halts.Z.DeflateState.cs_total_in c0 /\
    ubsan_halts.Z.DeflateState.cs_total_out c = ubsan_halts.Z.DeflateState.cs_total_out c0
  /\ ubsan_halts.Z.DeflateState.cs_adler c = ubsan_halts.Z.DeflateState.cs_adler c0 /\
    ubsan_halts.Z.DeflateState.cs_data_type c = ubsan_halts.Z.DeflateState.cs_data_type c0.

(** gzio keeps the unread input at the front of the next call's input ([extra] = the bytes added in between). *)
(** gzio keeps the unread input at the front of the next call's input ([extra] = the bytes added in between). *)
Definition M4a_boundary_g (w m : Z) : Prop :=
  forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in -> mt_inv_g w m t ->
    call_entry (ubsan_halts.Z.DeflateState.ds_strm s) c (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao ->
    Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) + Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++
      extra) < 2 ^ 32 ->
    dst_rel (ubsan_halts.Z.DeflateState.set_strm s c) (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++
      extra) ao)
            (pre_out ++ ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s))
            (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)) 0
              (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)))
    /\ mt_inv_g w m (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao).

Definition M4a_boundary : Prop :=
  forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in -> mt_inv t ->
    call_entry (ubsan_halts.Z.DeflateState.ds_strm s) c (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao ->
    Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) + Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++
      extra) < 2 ^ 32 ->
    dst_rel (ubsan_halts.Z.DeflateState.set_strm s c) (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++
      extra) ao)
            (pre_out ++ ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s))
            (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)) 0
              (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)))
    /\ mt_inv (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao).

(** (c) The emitter invariant BETWEEN calls.  em_core says the pending queue is empty.  A call that stops on
    avail_out = 0 can leave bytes in it, and the next call's flush_pending drains them first.  First guess: em_core
    without ec_pending / ec_pout, plus the queue inside the buffer. *)
Record em_core_b (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop := {
  (* r1 (                   ): em_inv, not em_core, so the strict nsym bound survives the call boundary *)
  eb_core : em_inv (ubsan_halts.Z.DeflateState.set_pending (ubsan_halts.Z.DeflateState.set_pending_out s 0) 0);
  eb_q : 0 <= ubsan_halts.Z.DeflateState.ds_pending_out s /\ 0 <= ubsan_halts.Z.DeflateState.ds_pending s
         /\ ubsan_halts.Z.DeflateState.ds_pending_out s + ubsan_halts.Z.DeflateState.ds_pending s <= arr_len
           (ubsan_halts.Z.DeflateState.ds_pending_buf s)
         (* r1: an empty queue starts at 0 (flush_pending resets pending_out when pending reaches 0) *)
         /\ (ubsan_halts.Z.DeflateState.ds_pending s = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0) }.

(** (b) deflate()'s top function from any related state at Z_NO_FLUSH or Z_FINISH, keeping the WHOLE relation. *)
(** (b) deflate()'s top function from any related state at Z_NO_FLUSH or Z_FINISH, keeping the WHOLE relation. *)
Definition M4b_call_g (w m : Z) : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_core_b_w s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ mt_inv_g w m t' /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
Definition M4b_call : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> mt_inv t -> em_core_b s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ mt_inv t' /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).
