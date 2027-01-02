(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IJunkRS — GzI/IJunkR at IRealS: two handles' inflate states agree up to uninitialised bytes (       ,
                ; the IRealS move,          ;          's inflate-facts layer GzI/IRealSL)

    [IJ i1 i2], over any two allocators:
    - the first state has IRealSL's invariant [INVz], and the two are [IEQz] (spec/zmodel's SEQ);
    - their z_stream fields agree except data_type ([ZEQ]: inflate computes data_type from bits the junk may touch,
      so the congruence keeps it apart, InflateIeqApi.zret_dteq);
    - the first's z_stream fields are in C's ranges ([ZSOK]: a call's zcall_ok needs them);
    - they hold a window alike.
    The gz layer's handles ([ii_s], the window's) are not compared.
    - [izc_dt]: the second side's call stream is the first's at the second's data_type;
    - [ij_init]: what gi_init2_of builds from any two contents of the state block;
    - [ij_reset]: gi_reset_of keeps IJ. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqApi Core.ZlibSpec.zmodel.InflateInvCall Core.ZlibSpec.zmodel.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS Core.GzI.IRealSL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IResetM Core.GzI.IInitS.
Import ListNotations.
Local Open Scope Z_scope.

(** z_stream fields equal but data_type. *)
Definition ZEQ (z1 z2 : zstrm) : Prop :=
  zs_total_in z2 = zs_total_in z1 /\ zs_total_out z2 = zs_total_out z1 /\ zs_adler z2 = zs_adler z1
  /\ zs_msg z2 = zs_msg z1.

(** z_stream fields in C's ranges (InflateInvCall.zcall_ok's stream part). *)
Definition ZSOK (z : zstrm) : Prop :=
  0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ 0 <= zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31.

Definition IJ {p1 p2 : Type} (i1 : istate p1) (i2 : istate p2) : Prop :=
  INVz (ii_x i1) /\ IEQz (ii_x i1) (ii_x i2) /\ ZEQ (ii_z i1) (ii_z i2) /\ ZSOK (ii_z i1)
  /\ (ii_w i1 = None <-> ii_w i2 = None).

Lemma izc_dt : forall p1 p2 (i1 : istate p1) (i2 : istate p2) inb ao, ZEQ (ii_z i1) (ii_z i2) ->
  izc i2 inb ao = InflateIeqApi.zc_dt (izc i1 inb ao) (zs_data_type (ii_z i2)).
Proof.
  intros p1 p2 i1 i2 inb ao HZ. destruct i2 as [x2 z2 q2 w2]. cbn [ii_z] in *.
  destruct z2 as [a b c d e]. destruct HZ as (E1 & E2 & E3 & E4). cbn [zs_total_in zs_total_out zs_adler zs_msg] in *.
  subst a b c e. reflexivity.
Qed.

(** The inflate state's mode is a live field, so the state check agrees across IEQz. *)
Lemma IEQz_check : forall s1 s2, IEQz s1 s2 -> inflateStateCheck s2 = inflateStateCheck s1.
Proof. intros s1 s2 Q. unfold inflateStateCheck. rewrite (InflateIeqApi.SEQ_mode s1 s2 Q). reflexivity. Qed.

Lemma IEQz_wrap : forall s1 s2, IEQz s1 s2 -> is_wrap s2 = is_wrap s1.
Proof. intros s1 s2 [C _]. unfold InflateIeq.icoreq in C. congruence. Qed.

(** inflateInit2's stream fields: inflateReset's at wrap 6 on all-zero fields, which are all zero again. *)
Lemma init31_z : forall j, snd (init31 j) = iz0.
Proof. intros j. rewrite IInitS.init31_eq. cbn [snd]. unfold IResetM.zrk. reflexivity. Qed.

Lemma ZSOK_iz0 : ZSOK iz0.
Proof. unfold ZSOK, iz0. cbn [zs_total_in zs_total_out zs_adler zs_data_type]. lia. Qed.

(** A call inside izc_ok, on C-range stream fields, has IRealSL's call facts. izc_ok's room for the padded read is
    the   's        route (b); this is the one lemma that reads it. *)
Lemma ZCz_of_ok : forall p (i : istate p) inb ao, izc_ok inb ao = true -> ZSOK (ii_z i) -> ZCz (izc i inb ao).
Proof.
  intros p i inb ao H (Z1 & Z2 & Z3 & Z4). unfold izc_ok in H. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H1 H2]. apply Z.ltb_lt in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3.
  unfold ZCz, InflateInvCall.zcall_ok, izc. cbn [zc_input zc_avail_out zc_strm].
  unfold zlength. rewrite length_map.
  split; [|lia].
  split; [apply Forall_forall; intros x Hx; apply in_map_iff in Hx as (v & <- & _); apply Z.mod_pos_bound; lia|].
  split; [lia|]. split; [lia|]. split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3| exact Z4].
Qed.

(** A finished call's stream fields are in C's ranges (InflateCall.IPOST's zret_ok). *)
Lemma ZSOK_post : forall zc z, InflateCall.IPOST zc z -> ZSOK (zr_strm z).
Proof. intros zc z ((_ & K1 & K2 & K3 & K4) & _). exact (conj K1 (conj K2 (conj K3 K4))). Qed.

(** inflateReset at wrap 6 keeps the stream fields in C's ranges. *)
Lemma ZSOK_reset : forall p (i : istate p), INVz (ii_x i) -> ZSOK (ii_z i) -> ZSOK (ii_z (gi_reset_of i)).
Proof.
  intros p i I1 (S1 & S2 & S3 & S4). pose proof (INVz_check _ I1) as C1. pose proof I1 as (_ & W6 & _).
  unfold gi_reset_of. rewrite (IResetM.r_model ivar_ref (ii_x i) (ii_z i) eq_refl C1). cbn [ii_z].
  unfold IResetM.zrk. rewrite W6. change (Z.land 6 1) with 0. unfold ZSOK. cbn. lia.
Qed.

Lemma ij_init : forall p1 p2 (q1 : p1) (q2 : p2) j1 j2 s1 z1 s2 z2, init31 j1 = (s1, z1) -> init31 j2 = (s2, z2) ->
  IJ (mkIState s1 z1 q1 None) (mkIState s2 z2 q2 None).
Proof.
  intros p1 p2 q1 q2 j1 j2 s1 z1 s2 z2 E1 E2.
  pose proof (INVz_init31 j1) as I1. pose proof (IEQz_init31 j1 j2) as Q.
  pose proof (init31_z j1) as Z1. pose proof (init31_z j2) as Z2.
  rewrite E1 in I1, Z1. rewrite E1, E2 in Q. rewrite E2 in Z2. cbn [fst snd] in I1, Q, Z1, Z2. subst z1 z2.
  unfold IJ. cbn [ii_x ii_z ii_w].
  split; [exact I1|]. split; [exact Q|]. split; [unfold ZEQ; auto|]. split; [exact ZSOK_iz0|].
  split; intros _; reflexivity.
Qed.

Lemma ij_reset : forall p1 p2 (i1 : istate p1) (i2 : istate p2), IJ i1 i2 -> IJ (gi_reset_of i1) (gi_reset_of i2).
Proof.
  intros p1 p2 i1 i2 (I1 & Q & ZE & ZS & HW).
  pose proof (INVz_check _ I1) as C1.
  assert (C2 : inflateStateCheck (ii_x i2) = false) by (rewrite (IEQz_check _ _ Q); exact C1).
  pose proof (INVz_reset (ii_x i1) (ii_z i1) I1) as I1'.
  pose proof (IEQz_reset (ii_x i1) (ii_x i2) (ii_z i1) (ii_z i2) I1 Q) as Q'.
  pose proof (IEQz_wrap _ _ Q) as EW. pose proof I1 as (_ & W6 & _).
  unfold gi_reset_of.
  rewrite (IResetM.r_model ivar_ref (ii_x i1) (ii_z i1) eq_refl C1) in I1', Q' |- *.
  rewrite (IResetM.r_model ivar_ref (ii_x i2) (ii_z i2) eq_refl C2) in Q' |- *.
  cbn [fst] in I1', Q'.
  unfold IJ. cbn [ii_x ii_z ii_w].
  split; [exact I1'|]. split; [exact Q'|].
  destruct ZS as (S1 & S2 & S3 & S4).
  unfold IResetM.zrk. rewrite EW, W6. change (Z.land 6 1) with 0.
  split; [unfold ZEQ; cbn; auto|].
  split; [unfold ZSOK; cbn; lia| exact HW].
Qed.
