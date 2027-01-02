(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * RtSession — one RT deflate stream made over several calls, and J2-M3's statements on it (g-residue,
                , DRAFT r0, STATEMENTS ONLY: for               's agreement, and to be shared with        's M1 and
      the M2 seat)

    The session, as gzio drives it.  Before each [deflate] call the caller puts back the unread input with the new
    bytes after it and gives this call's output room (              's M4 [next_call_rt],       , copied here); between
    calls it may change the level and the strategy ([deflateParams], Spec/PngModel/DeflateParams).  RT's stream record
    is cumulative: [zs_done] is every byte consumed so far and [zs_out] every byte written so far, so the session's
    output is [zs_out] at its end, and its input is the bytes fed ([rt_fed]).

    Faces, in the conditional form                agreed for S1 (       item 1 (d)): a session whose last call ends the
    stream ([Z_STREAM_END]) wrote a stream that decodes to the bytes it was fed.  [rt_sess_face ok] says so for the
    sessions whose operations meet [ok]:
    - M1: Z_NO_FLUSH and Z_FINISH calls ([m1_op]);
    - M2: also the flush markers ([m2_op]);
    - M3: also deflateParams ([m3_op]).
    M3's own content is [M3a_params_keep]: deflateParams keeps the session invariant M1 defines.  The faces then
    compose: M1's invariant, M2's per-flush keep (deflateParams' own flush is a Z_BLOCK call), M3a. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Checksum Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees
  Core.Spec.PngModel.Deflate Core.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZRepro.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The session *)

(** One operation: a [deflate(flush)] call with [extra] new bytes after the unread input and [ao] bytes of room, or a
    [deflateParams(level, strategy)] call. *)
Inductive rt_op : Type :=
| RtCall (extra : list Z) (ao : Z) (flush : Z)
| RtParams (level strategy : Z).

(**               's M4 [next_call_rt] (J2-M4 r0,       ). *)
Definition next_call_rt (t : DSt) (inp : list Z) (ao : Z) : DSt :=
  setD_strm (setZ_availout ao (setZ_in inp (d_strm t))) t.

Definition rt_op_step (o : rt_op) (t : DSt) : DfOut :=
  match o with
  | RtCall extra ao flush => deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao)
  | RtParams level strategy => deflate_params level strategy t
  end.

(** The run: every operation's return code, or [None] where the model declines ([DfUnmodelled]). *)
Fixpoint rt_run (ops : list rt_op) (t : DSt) : option (list Z * DSt) :=
  match ops with
  | [] => Some ([], t)
  | o :: os =>
      match rt_op_step o t with
      | DfUnmodelled => None
      | DfRet c t1 =>
          match rt_run os t1 with
          | None => None
          | Some (cs, t2) => Some (c :: cs, t2)
          end
      end
  end.

(** The bytes the session fed, in order. *)
Fixpoint rt_fed (ops : list rt_op) : list Z :=
  match ops with
  | [] => []
  | RtCall extra _ _ :: os => extra ++ rt_fed os
  | RtParams _ _ :: os => rt_fed os
  end.

(** ** 2. The faces (conditional form) *)

(** A call as gzio makes it: byte input, some room. *)
Definition rt_call_ok (flushes : Z -> Prop) (o : rt_op) : Prop :=
  match o with
  | RtCall extra ao flush => Forall (fun b => 0 <= b < 256) extra /\ 0 < ao /\ flushes flush
  | RtParams _ _ => False
  end.

Definition m1_op (o : rt_op) : Prop := rt_call_ok (fun f => f = Z_NO_FLUSH \/ f = Z_FINISH) o.

Definition m2_flush (f : Z) : Prop :=
  f = Z_NO_FLUSH \/ f = Z_PARTIAL_FLUSH \/ f = Z_SYNC_FLUSH \/ f = Z_FULL_FLUSH \/ f = Z_FINISH \/ f = Z_BLOCK.

Definition m2_op (o : rt_op) : Prop := rt_call_ok m2_flush o.

(** M3: also deflateParams, at ANY arguments (gzio passes the fuzzer's bytes; out of range is Z_STREAM_ERROR and no
    change). *)
Definition m3_op (o : rt_op) : Prop := m2_op o \/ exists level strategy, o = RtParams level strategy.

(** A session from deflateInit2(level, Z_DEFLATED, wbits, 8, strategy) at zlib (15) or gzip (31) framing (gzio:
    MAX_WBITS + 16, DEF_MEM_LEVEL, the mode's level or Z_DEFAULT_COMPRESSION, the mode's strategy), whose last
    operation returned Z_STREAM_END, wrote a stream that RT's inflater decodes to the bytes it was fed.  The length
    bounds are the two the one-call faces carry: [ZR_MAX_INPUT] on the bytes fed, and the stream fits one call's
    [avail_in] ([ZR_InflaterConsumes]' [zlen enc <= 4294967290]; GtInfTotal.reach_entry_fresh needs it).
    AMENDMENT r1 (       ,           ): the second bound is new.  A session's output is not bounded by its input
    (a Z_FULL_FLUSH / Z_SYNC_FLUSH pair with no new input writes an empty stored block each time, deflate.c's
    RANK test passes when the flush value goes up), so no session invariant can give it; the caller has the file. *)
Definition rt_sess_face (ok : rt_op -> Prop) : Prop :=
  forall (level wbits strategy : Z) (t0 : DSt) (ops : list rt_op) (codes : list Z) (t : DSt),
    (wbits = 15 \/ wbits = 31) ->
    defl_new level Z_DEFLATED wbits 8 strategy = Some t0 ->   (* checks level (-1 is 6) and strategy *)
    Forall ok ops ->
    rt_run ops t0 = Some (codes, t) ->
    last codes Z_OK = Z_STREAM_END ->
    zlen (rt_fed ops) < ZR_MAX_INPUT ->
    zlen (zs_out (d_strm t)) <= 4294967290 ->
    zr_inflate Z_NO_FLUSH wbits (zlen (rt_fed ops)) (zs_out (d_strm t)) = Some (rt_fed ops).

Definition M1_face : Prop := rt_sess_face m1_op.
Definition M2_face : Prop := rt_sess_face m2_op.
Definition M3_face : Prop := rt_sess_face m3_op.

(** ** 3. M3's own piece: deflateParams keeps the session invariant *)

Section ParamsKeep.

(** M1's session invariant at a state, with the bytes fed so far (M1 defines it; here it is a parameter).  It must not
    pin the level, the strategy or the four configuration numbers except through [dg_frame] (the geometry deflateParams
    keeps): a block's events may carry the configuration they were made under. *)
Variable inv : Z -> DSt -> list Z -> Prop.   (* wbits, state, fed *)

(** M2's piece for one flush value: a Z_BLOCK call on the unread input keeps the invariant (deflateParams' own flush). *)
Definition M2_block_keep : Prop :=
  forall wbits t fed c t', inv wbits t fed -> deflate Z_BLOCK t = DfRet c t' -> inv wbits t' fed.

(** M3a: deflateParams keeps the invariant, whatever it returns.  The cases it covers:
    - out-of-range arguments: Z_STREAM_ERROR, nothing changes;
    - no flush needed (same compression function and strategy, or no deflate call yet, [last_flush = -2]): only the
      level's four numbers change, mid-block;
    - the Z_BLOCK flush returns with input left or a block in progress: Z_BUF_ERROR, the state after the flush;
    - otherwise, at a block boundary: the level, its numbers and the strategy change, and leaving level 0 slides or
      clears the hash ([matches]). *)
Definition M3a_params_keep : Prop :=
  M2_block_keep ->
  forall wbits t fed level strategy c t',
    inv wbits t fed -> deflate_params level strategy t = DfRet c t' -> inv wbits t' fed.

End ParamsKeep.

(** ** 4. What M3 delivers, in one line: with M1's invariant [inv] and its two face lemmas (the start and the end),
    M2's Z_BLOCK keep and M3a give [M3_face] (with M2's other flush keeps for [m2_op] calls). *)
