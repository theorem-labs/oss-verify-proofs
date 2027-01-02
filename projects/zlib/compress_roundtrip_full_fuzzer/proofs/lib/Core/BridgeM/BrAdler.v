(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * BridgeM.BrAdler — Adler-32, zmodel's inflate spelling vs RT (       ,           , R2 A: the inflate half of
      Bridge.BrAdler, pair 37 of         ,                to            ).

    zmodel's inflate [UPDATE_CHECK] calls [spec.zmodel.InflateState.iadler32_upd], pc-inflate's byte-exact version
    (F2,           ): the C's [len == 1] fast path, and otherwise the raw sums reduced once ([adl_raw], then mod BASE),
    which is the mathematical [ZChecksum.adler32_model].  (Z/'s [iadler32_upd] was [adler32_model] at every length,
    so the bridge needed a canonical incoming check; zmodel's needs none.)  RT has one C-faithful transcription,
    [Spec.PngModel.Checksum.adler32_z], and the closed forms [GtAdlerChunk.adler32_z_closed_form(_nn)].
    The deflate half of Bridge.BrAdler is not ported: R2 reads only inflate. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.ZChecksum
  ubsan_halts.ZlibSpec.zmodel.DeflateLz ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GtAdlerChunk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition bytes (bs : list Z) : Prop := forall b, In b bs -> 0 <= b < 256.

(* ------------------------------------------------------------------------- *)
(* 1.  The mathematical model is RT's closed form                            *)
(* ------------------------------------------------------------------------- *)

Lemma ad_run_adl_raw : forall bs s1 s2,
  Checksum.a_adler (Checksum.ad_run {| Checksum.a_adler := s1 ; Checksum.a_sum2 := s2 |} bs)
    = fst (Common.ZChecksum.adl_raw bs s1 s2)
  /\ Checksum.a_sum2 (Checksum.ad_run {| Checksum.a_adler := s1 ; Checksum.a_sum2 := s2 |} bs)
    = snd (Common.ZChecksum.adl_raw bs s1 s2).
Proof.
  induction bs as [|b bs IH]; intros s1 s2.
  - split; reflexivity.
  - exact (IH (s1 + b) (s2 + (s1 + b))).
Qed.

Lemma lor_shiftl_lxor : forall x y,
  0 <= x < 65536 -> 0 <= y ->
  Z.lor x (Z.shiftl y 16) = Z.lxor (Z.shiftl y 16) x.
Proof.
  intros x y Hx Hy. rewrite Z.lxor_comm.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.lor_spec, Z.lxor_spec.
  destruct (Z.ltb_spec n 16) as [Hlt|Hge].
  - rewrite (Z.shiftl_spec_low y 16 n) by lia. now destruct (Z.testbit x n).
  - rewrite (Common.ZChecksum.testbit_high x 16 n) by lia.
    now destruct (Z.testbit (Z.shiftl y 16) n).
Qed.

Theorem ad_closed_s5_model : forall a bs,
  GtAdlerChunk.ad_closed a bs = Common.ZChecksum.adler32_model a bs.
Proof.
  intros a bs. unfold GtAdlerChunk.ad_closed, GtAdlerChunk.ad_state0, Common.ZChecksum.adler32_model.
  cbv zeta.
  destruct (ad_run_adl_raw bs (Z.land a 65535) (Z.land (Z.shiftr a 16) 65535)) as [E1 E2].
  rewrite E1, E2, Common.ZChecksum.adl_raw_mod. cbv beta iota. cbn [fst snd].
  unfold Checksum.ADLER_BASE, Common.ZChecksum.ABASE.
  apply lor_shiftl_lxor.
  - pose proof (Z.mod_pos_bound (fst (Common.ZChecksum.adl_raw bs (Z.land a 65535)
                                       (Z.land (Z.shiftr a 16) 65535))) 65521 ltac:(lia)). lia.
  - pose proof (Z.mod_pos_bound (snd (Common.ZChecksum.adl_raw bs (Z.land a 65535)
                                       (Z.land (Z.shiftr a 16) 65535))) 65521 ltac:(lia)). lia.
Qed.

Lemma mod16_land : forall x, x mod 2 ^ 16 = Z.land x 65535.
Proof.
  intros x. replace 65535 with (Z.ones 16) by reflexivity.
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma mod32_div16 : forall x, (x mod 2 ^ 32) / 2 ^ 16 = Z.land (Z.shiftr x 16) 65535.
Proof.
  intros x. replace 65535 with (Z.ones 16) by reflexivity.
  rewrite Z.land_ones, Z.shiftr_div_pow2 by lia.
  replace (2 ^ 32) with (2 ^ 16 * 2 ^ 16) by reflexivity.
  rewrite Z.rem_mul_r by lia.
  rewrite Z.mul_comm, Z.div_add by lia.
  rewrite Z.div_small by (apply Z.mod_pos_bound; lia). lia.
Qed.

(** zmodel's general branch (any length but 1) is the mathematical model. *)
Lemma iadler_model : forall a bs, (length bs <> 1)%nat ->
  InflateState.iadler32_upd a bs = Common.ZChecksum.adler32_model a bs.
Proof.
  intros a bs Hl. rewrite <- ad_closed_s5_model.
  unfold GtAdlerChunk.ad_closed, GtAdlerChunk.ad_state0.
  assert (E : InflateState.iadler32_upd a bs
              = let (x, y) := Common.ZChecksum.adl_raw bs (a mod 2 ^ 16) ((a mod 2 ^ 32) / 2 ^ 16) in
                Z.lor ((y mod Common.ZChecksum.ABASE) * 2 ^ 16) (x mod Common.ZChecksum.ABASE)).
  { unfold InflateState.iadler32_upd. cbv zeta.
    destruct bs as [|b0 [|b1 r]]; [reflexivity | exfalso; apply Hl; reflexivity | reflexivity]. }
  rewrite E, mod16_land, mod32_div16. cbv zeta.
  destruct (ad_run_adl_raw bs (Z.land a 65535) (Z.land (Z.shiftr a 16) 65535)) as [E1 E2].
  rewrite E1, E2.
  destruct (Common.ZChecksum.adl_raw bs (Z.land a 65535) (Z.land (Z.shiftr a 16) 65535)) as [x y]. cbn [fst snd].
  unfold Checksum.ADLER_BASE, Common.ZChecksum.ABASE.
  rewrite Z.lor_comm, <- Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The len-1 fast path agrees for EVERY adler and byte                   *)
(* ------------------------------------------------------------------------- *)

Lemma csub_eq' : forall x,
  (if 65520 <? x then x - 65521 else x) = (if Z.leb Checksum.ADLER_BASE x then x - Checksum.ADLER_BASE else x).
Proof.
  intros x. unfold Checksum.ADLER_BASE.
  destruct (Z.ltb_spec 65520 x), (Z.leb_spec 65521 x); lia.
Qed.

Theorem br_iadler32_len1 : forall a c, 0 <= c < 256 ->
  InflateState.iadler32_upd a [c] = Checksum.adler32_z a false [c].
Proof.
  intros a c Hc. unfold InflateState.iadler32_upd, Checksum.adler32_z. cbv zeta.
  cbn [length nth Z.of_nat Z.eqb].
  rewrite (Z.mod_small c (2 ^ 8)) by lia.
  rewrite mod16_land, mod32_div16, !csub_eq'.
  set (lo := if Z.leb Checksum.ADLER_BASE (Z.land a 65535 + c)
             then Z.land a 65535 + c - Checksum.ADLER_BASE else Z.land a 65535 + c).
  rewrite (Z.add_comm lo (Z.land (Z.shiftr a 16) 65535)).
  set (hi := if Z.leb Checksum.ADLER_BASE (Z.land (Z.shiftr a 16) 65535 + lo)
             then Z.land (Z.shiftr a 16) 65535 + lo - Checksum.ADLER_BASE
             else Z.land (Z.shiftr a 16) 65535 + lo).
  rewrite Z.lor_comm, <- Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The call-site bridge                                                  *)
(* ------------------------------------------------------------------------- *)

(** Inflate side ([UPDATE_CHECK], [inflateSetDictionary]).  The canonical-check premise of Z/'s version is kept so
    that IArmCheck's call reads as before; zmodel's byte-exact spelling does not need it. *)
Theorem br_iadler32_upd : forall a bs,
  GtAdlerChunk.AdWf a -> bytes bs ->
  InflateState.iadler32_upd a bs = Checksum.adler32_z a false bs.
Proof.
  intros a bs _ Hb.
  destruct bs as [|c [|c' r]].
  - rewrite (iadler_model a [] ltac:(discriminate)).
    rewrite GtAdlerChunk.adler32_z_closed_form_nn.
    + symmetry. apply ad_closed_s5_model.
    + split; [exact Hb | discriminate].
    + cbn. discriminate.
  - apply br_iadler32_len1. apply Hb. left. reflexivity.
  - rewrite (iadler_model a (c :: c' :: r) ltac:(discriminate)).
    rewrite GtAdlerChunk.adler32_z_closed_form_nn.
    + symmetry. apply ad_closed_s5_model.
    + split; [exact Hb | discriminate].
    + cbn [length]. lia.
Qed.

(** Every model result is canonical, whatever the incoming value. *)
Theorem s5_adler32_model_adwf : forall a bs, GtAdlerChunk.AdWf (Common.ZChecksum.adler32_model a bs).
Proof. intros a bs. rewrite <- ad_closed_s5_model. apply GtAdlerChunk.ad_closed_is_adwf. Qed.

(** Initial values: zmodel's [adler32_init] / [iadler32_init] (the literal 1) are RT's [adler32_z 0 true []]. *)
Theorem br_adler32_init :
  DeflateLz.adler32_init = Checksum.adler32_z 0 true []
  /\ InflateState.iadler32_init = Checksum.adler32_z 0 true [].
Proof. split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  Non-vacuity        (computed)                                         *)
(* ------------------------------------------------------------------------- *)

Example probe_check9 :
  InflateState.iadler32_upd 1 [49;50;51;52;53;54;55;56;57] = 152961502
  /\ Checksum.adler32_z 1 false [49;50;51;52;53;54;55;56;57] = 152961502.
Proof. split; vm_compute; reflexivity. Qed.

(** A non-canonical incoming value (Z/'s witness): zmodel's byte-exact inflate spelling agrees with RT, while the
    plain model does not, so the byte-exact spelling is what makes the premise-free equation true. *)
Example probe_noncanonical :
  let a := Z.lor (Z.shiftl 65535 16) 65300 in
  InflateState.iadler32_upd a [210] = Checksum.adler32_z a false [210]
  /\ Common.ZChecksum.adler32_model a [210] <> Checksum.adler32_z a false [210].
Proof. cbv zeta. split; vm_compute; [reflexivity | discriminate]. Qed.
