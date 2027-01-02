(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (          s1, round B of the 1.4 top): rt14 REPLACE of live M0J/DRebaseStmt.v md5
   4c74bcf1da6889632dc335a4843c9a6c: the harness call is the 1.4 one, D4d14.rt_dcall14 RtDeflate14.deflate (as
           m0j14 DM0Pure.dm0_call_all states it), and the RD shift premise is M0J/DShiftE14.RD_SHIFT_CALL14 (its 1.4
   form, PROVED there); edits marked [14]. *)
(** * M0J.DRebaseStmt — W3, the rebasing lemma: STATEMENT (              ,           , r0;                     s3:
      the rebasing over rbi is               's).

    M0 (DM0Pure.dm0) ties S5's cs_total_out to RT's zs_totalout EXACTLY (IRelDefl.strm_rel), and every call needs
    the output total below 2^64 - room - 2^17 (dm0_call_all's premise (c)).  For every size the totals part ways:
    S5 (the C uLong) wraps at 2^64, RT does not.  [dm0w] is M0 MODULO the output total:
    - the zeroed states are M0-related ([dm0 (tz sa) (tzR t)]);
    - the RT total is nonnegative, and the S5 total is the RT total mod 2^64.
    One call keeps [dm0w] with NO output-total premise: run it at total 0 (where dm0_call_all applies, 0 + room +
    2^17 < 2^64), then shift both results back, by the two shift theorems (RD: DShiftStmt.RD_SHIFT_CALL, PROVED;
    S5:              DTotShiftS.ds_core_shift, restated here as DS_CORE_SHIFT over byte-identical bodies of its
    shiftS / tz).
    - [DM0_TZ] (OPEN,               ): M0 survives zeroing both totals;
    - [dm0w_call_of]: DM0_TZ + RD_SHIFT_CALL + DS_CORE_SHIFT give [DM0W_CALL] (PROVED here: the consumer-shape check);
    - [dm0_dm0w], [dm0w_status], [dm0w_totalin]: the faces (PROVED from DM0_TZ / outright).
    The fed < 2^32 premise (total_in, B4) is unchanged.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate
  ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallR2 Core.Bridge.IRelCallL0 Core.Bridge.IRelCallM5T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4d14 Core.ZL2.RtDeflate14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DShiftE14.                (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DM0Pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DShiftStmt.
Import ListNotations.
Local Open Scope Z_scope.


(** ** 1. The two zeroings and the S5 shift (shiftS / tz:              DTotShiftS 54a5188e section 1, same bodies) *)

Definition shiftS (d : Z) (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_total_out (ubsan_halts.Z.DeflateState.ds_strm
    s) (wrap64 (ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) + d))).

Definition tz (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_strm s (ubsan_halts.Z.DeflateState.cset_total_out (ubsan_halts.Z.DeflateState.ds_strm
    s) 0).

Definition tzR (t : RtDeflate14.DSt) : RtDeflate14.DSt := RtDeflate14.setD_strm (RtDeflate14.setZ_totalout 0
  (RtDeflate14.d_strm t)) t.

(** S5 half (             DTotShiftS.ds_core_shift, as a Prop) *)
Definition DS_CORE_SHIFT : Prop := forall d s fl,
  ubsan_halts.Z.Deflate.deflate_core (shiftS d s) fl = (shiftS d (fst (ubsan_halts.Z.Deflate.deflate_core s fl)), snd
    (ubsan_halts.Z.Deflate.deflate_core s fl)).

(** ** 2. M0 modulo the output total *)

Definition dm0w (sa : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : Prop :=
  dm0 (tz sa) (tzR t) /\ 0 <= RtDeflate14.zs_totalout (RtDeflate14.d_strm t)
  /\ ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm sa) = RtDeflate14.zs_totalout
    (RtDeflate14.d_strm t) mod 2 ^ 64.

(** ** 3. THE STATEMENTS *)

(** OPEN (              ): rbi, the junk relation and rtin survive zeroing both output totals *)
Definition DM0_TZ : Prop := forall sa t, dm0 sa t -> dm0 (tz sa) (tzR t).

(** one harness call at any output total: dm0_call_all without its premise (c) *)
Definition DM0W_CALL : Prop := forall sa t din room fl,
  dm0w sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32 ->
  m2f fl ->
  exists t1,
    (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl   (* [14] *)
      = (snd (dc_res sa din room fl), t1, ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst
        (dc_res sa din room fl))),
         ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res sa din room fl))))
    /\ dm0w (fst (dc_res sa din room fl)) t1.

(** ** 4. The composition (the consumer-shape check of the statements) *)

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

Lemma tz_shiftS : forall d s, tz (shiftS d s) = tz s.
Proof. intros d s. destruct s; destruct ds_strm; reflexivity. Qed.

Lemma tzR_shift : forall d t, tzR (DShiftStmt.shift_out d t) = tzR t.
Proof. intros d t. destruct t; destruct d_strm; reflexivity. Qed.

Lemma shift_tzR : forall t, 0 <= RtDeflate14.zs_totalout (RtDeflate14.d_strm t) ->
  DShiftStmt.shift_out (RtDeflate14.zs_totalout (RtDeflate14.d_strm t)) (tzR t) = t.
Proof. intros t _. destruct t; destruct d_strm; reflexivity. Qed.

(** the harness call record from a shifted S5 state is the shifted record (call_strm copies cs_total_out) *)
Lemma dc_res_shift : DS_CORE_SHIFT -> forall d s din room fl,
  dc_res (shiftS d s) din room fl = (shiftS d (fst (dc_res s din room fl)), snd (dc_res s din room fl)).
Proof.
  intros Hds d s din room fl. unfold DS_CORE_SHIFT in Hds. unfold dc_res.
  rewrite <- Hds. f_equal. all: destruct s; destruct ds_strm; reflexivity.
Qed.

Lemma dm0w_call_of : DM0_TZ -> DShiftE14.RD_SHIFT_CALL14 -> DS_CORE_SHIFT -> DM0W_CALL.   (* [14] *)
Proof.
  intros Htz Hrd Hds sa t din room fl (H0 & Hnn & Hmod) Hb Hdl Hroom Hti Hfl.
  unfold DShiftE14.RD_SHIFT_CALL14 in Hrd.   (* [14] *)
  assert (Hti0 : RtDeflate14.zs_totalin (RtDeflate14.d_strm (tzR t)) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32)
    by (destruct t; destruct d_strm; exact Hti).
  assert (Hto0 : RtDeflate14.zs_totalout (RtDeflate14.d_strm (tzR t)) + room + 2 ^ 17 < 2 ^ 64)
    by (destruct t; destruct d_strm; cbn; lia).
  destruct (dm0_call_all (tz sa) (tzR t) din room fl H0 Hb Hdl Hroom Hti0 Hto0 Hfl) as (t1 & E & H1).
  set (T := RtDeflate14.zs_totalout (RtDeflate14.d_strm t)) in *.
  set (T' := ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm sa)) in *.
  assert (HT' : 0 <= T' < 2 ^ 64) by (rewrite Hmod; apply Z.mod_pos_bound; lia).
  assert (Ea : dc_res sa din room fl
               = (shiftS T' (fst (dc_res (tz sa) din room fl)), snd (dc_res (tz sa) din room fl))).
  { rewrite <- (dc_res_shift Hds). unfold T'. rewrite (tz_shift sa HT'). reflexivity. }
  assert (Et : D4d14.rt_dcall14 RtDeflate14.deflate t din room fl   (* [14] *)
               = let '(c, t2, used, made) := D4d14.rt_dcall14 RtDeflate14.deflate (tzR t) din room fl in
                 (c, DShiftStmt.shift_out T t2, used, made)).
  { rewrite <- (Hrd T (tzR t) din room fl). unfold T. rewrite (shift_tzR t Hnn). reflexivity. }
  rewrite E in Et. cbv iota beta in Et.
  rewrite Ea, Et. cbn [fst snd].
  (* forget the zero-total call record: only its two parts are used from here on *)
  set (R0 := dc_res (tz sa) din room fl) in *. clearbody R0. destruct R0 as [S1 rc1]. cbn [fst snd] in *.
  exists (DShiftStmt.shift_out T t1). split.
  - reflexivity.
  - split; [|split].
    + rewrite tz_shiftS, tzR_shift. exact (Htz _ _ H1).
    + destruct (dm0_totals _ _ H1) as (_ & To1).
      pose proof (Dinv6G.dinvq6G_zok _ (dm0_inv _ _ H1)) as (_ & Z2 & _).
      unfold DShiftStmt.shift_out. destruct t1; destruct d_strm; cbn in To1 |- *.
      cbn in Z2. lia.
    + destruct (dm0_totals _ _ H1) as (_ & To1).
      unfold shiftS at 1. cbn [ubsan_halts.Z.DeflateState.ds_strm ubsan_halts.Z.DeflateState.set_strm
        ubsan_halts.Z.DeflateState.cs_total_out ubsan_halts.Z.DeflateState.cset_total_out].
      rewrite wrap64_mod.
      replace (RtDeflate14.zs_totalout (RtDeflate14.d_strm (DShiftStmt.shift_out T t1))) with (RtDeflate14.zs_totalout
        (RtDeflate14.d_strm t1) + T)
        by (destruct t1; destruct d_strm; reflexivity).
      rewrite <- To1, Hmod. rewrite Z.add_mod_idemp_r by lia. reflexivity.
Qed.

(** ** 5. The faces *)

Lemma dm0_dm0w : DM0_TZ -> forall sa t, dm0 sa t -> dm0w sa t.
Proof.
  intros Htz sa t H. split; [exact (Htz sa t H)|].
  destruct (dm0_totals _ _ H) as (_ & To).
  pose proof (Dinv6G.dinvq6G_zok _ (dm0_inv _ _ H)) as (_ & Z2 & _). cbn in Z2.
  rewrite To. split; [lia|]. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma dm0w_status : forall sa t, dm0w sa t -> ubsan_halts.Z.DeflateState.ds_status sa = RtDeflate14.d_status t.
Proof.
  intros sa t (H & _). pose proof (dm0_status _ _ H) as E.
  destruct sa; destruct t; exact E.
Qed.

Lemma dm0w_totalin : forall sa t, dm0w sa t ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) = ubsan_halts.Z.DeflateState.cs_total_in
    (ubsan_halts.Z.DeflateState.ds_strm sa).
Proof.
  intros sa t (H & _). destruct (dm0_totals _ _ H) as (Ti & _).
  destruct sa; destruct ds_strm; destruct t; destruct d_strm; exact Ti.
Qed.
