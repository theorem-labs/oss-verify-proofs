(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DShiftStmt — W3, the RD half: STATEMENT ONLY (              ,           , r0;           s2         the
      every-size deflate counter goes by two shift lemmas, RD and S5; each owner files its statement first by md5).

    RT deflate model (Spec/PngModel/Deflate.v) never READS zs_totalout; it only adds to it (flush_pending l.561,
    deflate_stored l.993 / l.1003) and zeroes it at deflate_reset (l.1303).  So deflate commutes with adding a
    constant to the counter:
    - [shift_out d t]: t with zs_totalout + d, every other field kept;
    - [RD_SHIFT]: deflate f (shift_out d t) is deflate f t with its result state shifted by the same d (the code,
      and DfUnmodelled, unchanged);
    - [RD_SHIFT_CALL]: the same at the harness call D4dLoop.rt_dcall (code, bytes taken and bytes written
      unchanged), which follows from RD_SHIFT because next_call_rt does not touch zs_totalout.
    With              S5 half (deflate_core commutes with total_out := wrap64 (total_out + d)), a call at any
    counter is rebased onto counter 0, where the bridge (DCallRT.dcall_rbi_all) applies unchanged.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dLoop.
Local Open Scope Z_scope.

Definition shift_out (d : Z) (t : DSt) : DSt :=
  setD_strm (setZ_totalout (zs_totalout (d_strm t) + d) (d_strm t)) t.

Definition RD_SHIFT : Prop :=
  forall (f d : Z) (t : DSt),
    deflate f (shift_out d t)
    = match deflate f t with
      | DfRet c t1 => DfRet c (shift_out d t1)
      | DfUnmodelled => DfUnmodelled
      end.

Definition RD_SHIFT_CALL : Prop :=
  forall (d : Z) (t : DSt) (din : list Z) (room fl : Z),
    D4dLoop.rt_dcall (shift_out d t) din room fl
    = let '(c, t1, used, made) := D4dLoop.rt_dcall t din room fl in (c, shift_out d t1, used, made).

(** the call form follows from the deflate form: next_call_rt does not touch zs_totalout (the consumer-shape check
    of the statement; the open lemma is RD_SHIFT) *)
Lemma rd_shift_call : RD_SHIFT -> RD_SHIFT_CALL.
Proof.
  intros H d t din room fl. unfold D4dLoop.rt_dcall.
  change (RtSession.next_call_rt (shift_out d t) din room) with (shift_out d (RtSession.next_call_rt t din room)).
  rewrite H. destruct (deflate fl (RtSession.next_call_rt t din room)) as [c t1|]; reflexivity.
Qed.
