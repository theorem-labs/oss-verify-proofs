(** * Bridge.IRelCall — J2-M4: the S5-to-RT relation across deflate() calls (statements;               's DRAFT r0
      of       , built by              in its combined twin          ,           )

    (a) [M4a_boundary]: the call boundary.  (c) [em_core_b]: the emitter invariant between calls (the pending queue
    may be non-empty).  (b) [M4b_call]: deflate()'s top function at Z_NO_FLUSH / Z_FINISH from any related state,
    keeping the whole relation.  Statements only: the proofs are J2-M4's. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require DeflateState Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge Require Import IRelArr IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DEmit Require Import DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch Require Import DMatchDefs.
Import ListNotations.
Local Open Scope Z_scope.

Module SDfl := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate.

(** (a) The call boundary.  S5 builds a new stream record for each call (gzio's DInstance.call_strm).  RT's stream
    is cumulative: the caller replaces the unread input and the room.  The relation moves this call's consumed input
    and output into pre_in / pre_out, and the other five clusters do not mention the call. *)
Definition next_call_rt (t : RD.DSt) (inp : list Z) (ao : Z) : RD.DSt :=
  RD.setD_strm (RD.setZ_availout ao (RD.setZ_in inp (RD.d_strm t))) t.

(** What a call's new S5 stream record holds: the call's input array from 0, no output yet, the room, and the totals,
    adler and data_type carried over from the previous record. *)
Definition call_entry (c0 c : DS.cstrm) (inp : list Z) (ao : Z) : Prop :=
  arr_slice (DS.cs_input c) 0 (arr_len (DS.cs_input c)) = inp
  /\ (forall i, 0 <= i < arr_len (DS.cs_input c) -> 0 <= arr_get (DS.cs_input c) i < 256)
  /\ DS.cs_next_in c = 0 /\ DS.cs_avail_in c = Chunk.zlen inp
  /\ DS.cs_output c = [] /\ DS.cs_avail_out c = ao
  /\ DS.cs_total_in c = DS.cs_total_in c0 /\ DS.cs_total_out c = DS.cs_total_out c0
  /\ DS.cs_adler c = DS.cs_adler c0 /\ DS.cs_data_type c = DS.cs_data_type c0.

(** gzio keeps the unread input at the front of the next call's input ([extra] = the bytes added in between). *)
(** gzio keeps the unread input at the front of the next call's input ([extra] = the bytes added in between). *)
Definition M4a_boundary_g (w m : Z) : Prop :=
  forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in -> mt_inv_g w m t ->
    call_entry (DS.ds_strm s) c (RD.zs_in (RD.d_strm t) ++ extra) ao ->
    Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen (RD.zs_in (RD.d_strm t) ++ extra) < 2 ^ 32 ->
    dst_rel (DS.set_strm s c) (next_call_rt t (RD.zs_in (RD.d_strm t) ++ extra) ao)
            (pre_out ++ DS.cs_output (DS.ds_strm s))
            (pre_in ++ arr_slice (DS.cs_input (DS.ds_strm s)) 0 (DS.cs_next_in (DS.ds_strm s)))
    /\ mt_inv_g w m (next_call_rt t (RD.zs_in (RD.d_strm t) ++ extra) ao).

Definition M4a_boundary : Prop :=
  forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in -> mt_inv t ->
    call_entry (DS.ds_strm s) c (RD.zs_in (RD.d_strm t) ++ extra) ao ->
    Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen (RD.zs_in (RD.d_strm t) ++ extra) < 2 ^ 32 ->
    dst_rel (DS.set_strm s c) (next_call_rt t (RD.zs_in (RD.d_strm t) ++ extra) ao)
            (pre_out ++ DS.cs_output (DS.ds_strm s))
            (pre_in ++ arr_slice (DS.cs_input (DS.ds_strm s)) 0 (DS.cs_next_in (DS.ds_strm s)))
    /\ mt_inv (next_call_rt t (RD.zs_in (RD.d_strm t) ++ extra) ao).

(** (c) The emitter invariant BETWEEN calls.  em_core says the pending queue is empty.  A call that stops on
    avail_out = 0 can leave bytes in it, and the next call's flush_pending drains them first.  First guess: em_core
    without ec_pending / ec_pout, plus the queue inside the buffer. *)
Record em_core_b (s : DS.deflate_state) : Prop := {
  (* r1 (                   ): em_inv, not em_core, so the strict nsym bound survives the call boundary *)
  eb_core : em_inv (DS.set_pending (DS.set_pending_out s 0) 0);
  eb_q : 0 <= DS.ds_pending_out s /\ 0 <= DS.ds_pending s
         /\ DS.ds_pending_out s + DS.ds_pending s <= arr_len (DS.ds_pending_buf s)
         (* r1: an empty queue starts at 0 (flush_pending resets pending_out when pending reaches 0) *)
         /\ (DS.ds_pending s = 0 -> DS.ds_pending_out s = 0) }.

(** (b) deflate()'s top function from any related state at Z_NO_FLUSH or Z_FINISH, keeping the WHOLE relation. *)
(** (b) deflate()'s top function from any related state at Z_NO_FLUSH or Z_FINISH, keeping the WHOLE relation. *)
Definition M4b_call_g (w m : Z) : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_core_b_w s ->
    (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE) ->
    0 < DS.cs_avail_out (DS.ds_strm s) ->
    DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RD.deflate flush t = RD.DfRet code t'
      /\ snd (SDfl.deflate_core s flush) = code
      /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
      /\ mt_inv_g w m t' /\ em_core_b_w (fst (SDfl.deflate_core s flush)).
Definition M4b_call : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> mt_inv t -> em_core_b s ->
    (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE) ->
    0 < DS.cs_avail_out (DS.ds_strm s) ->
    DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RD.deflate flush t = RD.DfRet code t'
      /\ snd (SDfl.deflate_core s flush) = code
      /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
      /\ mt_inv t' /\ em_core_b (fst (SDfl.deflate_core s flush)).
