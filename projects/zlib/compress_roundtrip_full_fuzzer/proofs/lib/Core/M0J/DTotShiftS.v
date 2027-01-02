(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DTotShiftS — W3, the S5 / DS half (            ,           ;           s2): S5's [deflate_core]
      ([Z.Deflate]) commutes with "add d to total_out" modulo 2^64.

    r2 (PROVED): the statement of r1 (        , reviewed FITS by                      ) unchanged; the proof is
    M0J.DTotShiftC.sh_deflate_core (kit DTotShiftK, parts DTotShiftT / L / B / C, every function of Z/Trees,
    Z/DeflateLz, Z/DeflateBlk and Z/Deflate's deflate_core commuting with the shift).

    [shiftS d s] adds [d] to the stream's [total_out] under [wrap64], as the C's [uLong] does.  zlib's deflate never
    reads [total_out] except to add to it ([flush_pending], the two stored-block copies: [DeflateLz] l.298,
    [DeflateBlk] l.72 / l.83), so one call from a shifted state is the shifted call: the same return code and every
    other field equal.  No range premise: [wrap64] is [mod 2^64] on all of Z.

    The rebasing use (the meeting point with               's RD half): for a state [s] whose total_out is in
    [0, 2^64), [s = shiftS T (tz s)] with [T] its total_out ([tz] zeroes it), so [ds_core_rebase] runs the call
    at total_out 0, where the bridge's no-wrap premise [0 + room + 2^17 < 2^64] holds, and shifts the result back.
    [TSH] is the same fact as a relation, in the shape of the RD half ([RSH d t t']: equal apart from zs_totalout,
    and zs_totalout t' = zs_totalout t + d). *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTotShiftC.

Local Open Scope Z_scope.

(** ** 1. The shift *)

Definition shiftS (d : Z) (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_total_out (ubsan_halts.Z.DeflateState.ds_strm
    s) (wrap64 (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) + d))).

Definition tz (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_total_out (ubsan_halts.Z.DeflateState.ds_strm
    s) 0).

(** ** 2. THE STATEMENT *)

Theorem ds_core_shift : forall d s fl,
  ubsan_halts.Z.Deflate.deflate_core (shiftS d s) fl = (shiftS d (fst (ubsan_halts.Z.Deflate.deflate_core s fl)), snd
    (ubsan_halts.Z.Deflate.deflate_core s fl)).
Proof. intros d s fl. exact
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTotShiftC.sh_deflate_core d s fl). Qed.

(** ** 3. Its two consumer faces (proved from section 2) *)

Lemma wrap64_mod : forall x, wrap64 x = x mod 2 ^ 64.
Proof.
  intros x. unfold wrap64. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia.
Qed.

Lemma tz_shift : forall s, 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 64
  ->
  shiftS (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s)) (tz s) = s.
Proof.
  intros s H. unfold shiftS, tz.
  replace (wrap64 (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm
    (ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_total_out
    (ubsan_halts.Z.DeflateState.ds_strm s) 0)))
                   + ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s)))
    with (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s)).
  - destruct s; destruct ds_strm; reflexivity.
  - cbn [ubsan_halts.Z.DeflateState.ds_strm ubsan_halts.Z.DeflateState.set_strm ubsan_halts.Z.DeflateState.cs_total_out
    ubsan_halts.Z.DeflateState.cset_total_out].
    rewrite wrap64_mod, Z.add_0_l, Z.mod_small by exact H. reflexivity.
Qed.

(** the rebasing instance: the call at total_out 0, shifted back *)
Corollary ds_core_rebase : forall s fl, 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm
  s) < 2 ^ 64 ->
  ubsan_halts.Z.Deflate.deflate_core s fl
  = (shiftS (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s)) (fst
    (ubsan_halts.Z.Deflate.deflate_core (tz s) fl)), snd (ubsan_halts.Z.Deflate.deflate_core (tz s) fl)).
Proof.
  intros s fl H. rewrite <- (ds_core_shift (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm
    s)) (tz s) fl).
  rewrite (tz_shift s H). reflexivity.
Qed.

(** the relational face, in the RD half's shape *)
Definition TSH (d : Z) (s s' : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  tz s' = tz s /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s') = wrap64
    (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) + d).

Lemma tsh_shift : forall d s s', TSH d s s' -> s' = shiftS d s.
Proof.
  intros d s s' (E & T).
  assert (Hs' : s' = ubsan_halts.Z.DeflateState.set_strm (tz s') (ubsan_halts.Z.DeflateState.cset_total_out
    (ubsan_halts.Z.DeflateState.ds_strm (tz s')) (ubsan_halts.Z.DeflateState.cs_total_out
    (ubsan_halts.Z.DeflateState.ds_strm s'))))
    by (destruct s'; destruct ds_strm; reflexivity).
  rewrite Hs', E, T. reflexivity.
Qed.

Corollary ds_core_tsh : forall d s s' fl, TSH d s s' ->
  snd (ubsan_halts.Z.Deflate.deflate_core s' fl) = snd (ubsan_halts.Z.Deflate.deflate_core s fl)
  /\ TSH d (fst (ubsan_halts.Z.Deflate.deflate_core s fl)) (fst (ubsan_halts.Z.Deflate.deflate_core s' fl)).
Proof.
  intros d s s' fl H. rewrite (tsh_shift d s s' H), ds_core_shift. cbn [fst snd].
  split; [reflexivity|]. split; reflexivity.
Qed.
