(* SPDX-License-Identifier: MIT *)
(** SokDims (agent G, 2026-11-20): ff_get_buffer's size check av_image_check_size2(FFALIGN(w, 8), ht, maxp) with
    maxp <= 2^24 bounds both dimensions, for every width 1 <= w < 2^31 (the compiled FFALIGN masks with 2^31 - 8; the
    eight widths above 2^31 - 9 give 0 or 2^31 - 8 and fail the check).  Pure arithmetic over the unfolded
    [FfgbSpec.size2_ok] / [FfgbSpec.ffalign8]; used by [FgbSokG.sok_dims]. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require GbArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG Require GbArithN.
Open Scope Z_scope.

Lemma land_hi : forall x, 2 ^ 31 - 1 <= x <= 2 ^ 31 + 6 -> Z.land x (2 ^ 31 - 8) = 0 \/ Z.land x (2 ^ 31 - 8) = 2 ^ 31 - 8.
Proof.
intros x Hx.
assert (E : Z.land x (2 ^ 31 - 8) = Z.land (Z.land x (- 2 ^ 3)) (2 ^ 31 - 1)) by (rewrite <- Z.land_assoc; reflexivity).
rewrite E, GbArithN.land_pow2 by lia. change (2 ^ 31 - 1) with (Z.ones 31). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
destruct (Z_lt_ge_dec x (2 ^ 31)) as [L|L].
- right. replace (x / 8) with (2 ^ 28 - 1) by (apply Z.div_unique with (r := x - (2 ^ 31 - 8)); lia).
  reflexivity.
- left. replace (x / 8) with (2 ^ 28) by (apply Z.div_unique with (r := x - 2 ^ 31); lia). reflexivity.
Qed.

Lemma dims : forall w ht maxp, 1 <= w < 2 ^ 31 -> 1 <= ht -> 0 <= maxp <= 2 ^ 24 ->
  (let F := Z.land (w + 7) (2 ^ 31 - 8) in
   1 <= F < 2 ^ 31 /\ 1 <= ht < 2 ^ 31 /\ (8 * F + 1024) * (ht + 128) < 2 ^ 31 - 1 /\ F * ht <= maxp < 2 ^ 63 - 1) ->
  1 <= w < 2 ^ 21 /\ 1 <= ht < 2 ^ 21 /\ w * ht <= 2 ^ 24 /\ Z.land (w + 7) (2 ^ 31 - 8) = GbArith.ffalign w 8.
Proof.
intros w ht maxp Hw Hh Hm Hs. cbv zeta in Hs. set (F := Z.land (w + 7) (2 ^ 31 - 8)) in *.
destruct Hs as (S1 & S2 & S3 & S4).
destruct (Z_le_gt_dec w (2 ^ 31 - 9)) as [Lw|Lw].
- assert (EF : F = GbArith.ffalign w 8) by exact (GbArithN.ffalign8_eq w ltac:(lia)).
  destruct (GbArith.ffalign_bounds w 8 ltac:(lia) ltac:(lia)) as [B8 _]. rewrite <- EF in B8.
  assert (P1 : w * ht <= F * ht) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (P2 : (8 * F + 1024) * 129 <= (8 * F + 1024) * (ht + 128)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (P3 : 1032 * (ht + 128) <= (8 * F + 1024) * (ht + 128)) by (apply Z.mul_le_mono_nonneg_r; lia).
  split; [lia|]. split; [lia|]. split; [lia | exact EF].
- exfalso. destruct (land_hi (w + 7) ltac:(lia)) as [C|C]; fold F in C; [lia|].
  rewrite C in S4. lia.
Qed.
