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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallC asan_agrees.Bridge.IRelCallR2 asan_agrees.Bridge.IRelCallL0
  asan_agrees.Bridge.IRelCallM5T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4dLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4d14 RtDeflate14.   (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DShiftE14.                (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0Pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DShiftStmt.
Import ListNotations.
Local Open Scope Z_scope.

Module SH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DShiftStmt.

(** ** 1. The two zeroings and the S5 shift (shiftS / tz:              DTotShiftS 54a5188e section 1, same bodies) *)

Definition shiftS (d : Z) (s : DS.deflate_state) : DS.deflate_state :=
  DS.set_strm s (DS.cset_total_out (DS.ds_strm s) (wrap64 (DS.cs_total_out (DS.ds_strm s) + d))).

Definition tz (s : DS.deflate_state) : DS.deflate_state :=
  DS.set_strm s (DS.cset_total_out (DS.ds_strm s) 0).

Definition tzR (t : RD.DSt) : RD.DSt := RD.setD_strm (RD.setZ_totalout 0 (RD.d_strm t)) t.

(** S5 half (             DTotShiftS.ds_core_shift, as a Prop) *)
Definition DS_CORE_SHIFT : Prop := forall d s fl,
  SDfl.deflate_core (shiftS d s) fl = (shiftS d (fst (SDfl.deflate_core s fl)), snd (SDfl.deflate_core s fl)).

(** ** 2. M0 modulo the output total *)

Definition dm0w (sa : DS.deflate_state) (t : RD.DSt) : Prop :=
  dm0 (tz sa) (tzR t) /\ 0 <= RD.zs_totalout (RD.d_strm t)
  /\ DS.cs_total_out (DS.ds_strm sa) = RD.zs_totalout (RD.d_strm t) mod 2 ^ 64.

(** ** 3. THE STATEMENTS *)

(** OPEN (              ): rbi, the junk relation and rtin survive zeroing both output totals *)
Definition DM0_TZ : Prop := forall sa t, dm0 sa t -> dm0 (tz sa) (tzR t).

(** one harness call at any output total: dm0_call_all without its premise (c) *)
Definition DM0W_CALL : Prop := forall sa t din room fl,
  dm0w sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RD.zs_totalin (RD.d_strm t) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32 ->
  m2f fl ->
  exists t1,
    (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl   (* [14] *)
      = (snd (dc_res sa din room fl), t1, DS.cs_next_in (DS.ds_strm (fst (dc_res sa din room fl))),
         DS.cs_output (DS.ds_strm (fst (dc_res sa din room fl))))
    /\ dm0w (fst (dc_res sa din room fl)) t1.

(** ** 4. The composition (the consumer-shape check of the statements) *)

Lemma wrap64_mod : forall x, wrap64 x = x mod 2 ^ 64.
Proof.
  intros x. unfold wrap64. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia.
Qed.

Lemma tz_shift : forall s, 0 <= DS.cs_total_out (DS.ds_strm s) < 2 ^ 64 ->
  shiftS (DS.cs_total_out (DS.ds_strm s)) (tz s) = s.
Proof.
  intros s H. unfold shiftS, tz.
  replace (wrap64 (DS.cs_total_out (DS.ds_strm (DS.set_strm s (DS.cset_total_out (DS.ds_strm s) 0)))
                   + DS.cs_total_out (DS.ds_strm s)))
    with (DS.cs_total_out (DS.ds_strm s)).
  - destruct s; destruct ds_strm; reflexivity.
  - cbn [DS.ds_strm DS.set_strm DS.cs_total_out DS.cset_total_out].
    rewrite wrap64_mod, Z.add_0_l, Z.mod_small by exact H. reflexivity.
Qed.

Lemma tz_shiftS : forall d s, tz (shiftS d s) = tz s.
Proof. intros d s. destruct s; destruct ds_strm; reflexivity. Qed.

Lemma tzR_shift : forall d t, tzR (SH.shift_out d t) = tzR t.
Proof. intros d t. destruct t; destruct d_strm; reflexivity. Qed.

Lemma shift_tzR : forall t, 0 <= RD.zs_totalout (RD.d_strm t) ->
  SH.shift_out (RD.zs_totalout (RD.d_strm t)) (tzR t) = t.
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
  assert (Hti0 : RD.zs_totalin (RD.d_strm (tzR t)) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32)
    by (destruct t; destruct d_strm; exact Hti).
  assert (Hto0 : RD.zs_totalout (RD.d_strm (tzR t)) + room + 2 ^ 17 < 2 ^ 64)
    by (destruct t; destruct d_strm; cbn; lia).
  destruct (dm0_call_all (tz sa) (tzR t) din room fl H0 Hb Hdl Hroom Hti0 Hto0 Hfl) as (t1 & E & H1).
  set (T := RD.zs_totalout (RD.d_strm t)) in *.
  set (T' := DS.cs_total_out (DS.ds_strm sa)) in *.
  assert (HT' : 0 <= T' < 2 ^ 64) by (rewrite Hmod; apply Z.mod_pos_bound; lia).
  assert (Ea : dc_res sa din room fl
               = (shiftS T' (fst (dc_res (tz sa) din room fl)), snd (dc_res (tz sa) din room fl))).
  { rewrite <- (dc_res_shift Hds). unfold T'. rewrite (tz_shift sa HT'). reflexivity. }
  assert (Et : D4d14.rt_dcall14 RtDeflate14.deflate t din room fl   (* [14] *)
               = let '(c, t2, used, made) := D4d14.rt_dcall14 RtDeflate14.deflate (tzR t) din room fl in
                 (c, SH.shift_out T t2, used, made)).
  { rewrite <- (Hrd T (tzR t) din room fl). unfold T. rewrite (shift_tzR t Hnn). reflexivity. }
  rewrite E in Et. cbv iota beta in Et.
  rewrite Ea, Et. cbn [fst snd].
  (* forget the zero-total call record: only its two parts are used from here on *)
  set (R0 := dc_res (tz sa) din room fl) in *. clearbody R0. destruct R0 as [S1 rc1]. cbn [fst snd] in *.
  exists (SH.shift_out T t1). split.
  - reflexivity.
  - split; [|split].
    + rewrite tz_shiftS, tzR_shift. exact (Htz _ _ H1).
    + destruct (dm0_totals _ _ H1) as (_ & To1).
      pose proof (Dinv6G.dinvq6G_zok _ (dm0_inv _ _ H1)) as (_ & Z2 & _).
      unfold SH.shift_out. destruct t1; destruct d_strm; cbn in To1 |- *.
      cbn in Z2. lia.
    + destruct (dm0_totals _ _ H1) as (_ & To1).
      unfold shiftS at 1. cbn [DS.ds_strm DS.set_strm DS.cs_total_out DS.cset_total_out].
      rewrite wrap64_mod.
      replace (RD.zs_totalout (RD.d_strm (SH.shift_out T t1))) with (RD.zs_totalout (RD.d_strm t1) + T)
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

Lemma dm0w_status : forall sa t, dm0w sa t -> DS.ds_status sa = RD.d_status t.
Proof.
  intros sa t (H & _). pose proof (dm0_status _ _ H) as E.
  destruct sa; destruct t; exact E.
Qed.

Lemma dm0w_totalin : forall sa t, dm0w sa t ->
  RD.zs_totalin (RD.d_strm t) = DS.cs_total_in (DS.ds_strm sa).
Proof.
  intros sa t (H & _). destruct (dm0_totals _ _ H) as (Ti & _).
  destruct sa; destruct ds_strm; destruct t; destruct d_strm; exact Ti.
Qed.
