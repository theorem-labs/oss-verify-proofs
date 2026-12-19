(* SPDX-License-Identifier: MIT *)
(** Buffer-request arithmetic without the 16,384 clause, over the ZERO12V root's [GetBuffer.GbArith] definitions
    (ffalign, aw, ah, pixels).  PORTED (agent E, 2026-11-20) from the QOI root's GetBuffer/GbArithN.v
    ([land_pow2], [aw_facts_n], [ah_facts_n] verbatim; QOI's copies of the definitions are dropped, ZERO12V's GbArith
    is imported instead).  NEW: [land_m64] (the compiled 64-bit mask 2^64 - 2^k is FFALIGN's mask on [0, 2^64)),
    [aw_mask] / [ah_mask] (the masked terms (w + 15) & (2^64 - 16), (h + 31) & (2^64 - 32) are aw w / ah h), which
    replace AlN's enumerations [aw_all] / [ah_all] over 1 .. 16384. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith.
Open Scope Z_scope.

Lemma land_pow2 : forall x k, 0 <= x -> 0 <= k -> Z.land x (- 2 ^ k) = x / 2 ^ k * 2 ^ k.
Proof.
intros x k Hx Hk.
assert (E : - 2 ^ k = Z.lnot (Z.ones k)) by (rewrite Z.ones_equiv; unfold Z.lnot, Z.pred; lia).
rewrite E, <- Z.ldiff_land. rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2 by lia.
rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma land_m64 : forall x k, 0 <= x < 2 ^ 64 -> 0 <= k <= 64 -> Z.land x (2 ^ 64 - 2 ^ k) = x / 2 ^ k * 2 ^ k.
Proof.
intros x k Hx Hk.
assert (E : 2 ^ 64 - 2 ^ k = Z.land (- 2 ^ k) (Z.ones 64)).
{ rewrite Z.land_ones by lia. assert (2 ^ k <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia). assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  apply (Z.mod_unique _ _ (-1) (2 ^ 64 - 2 ^ k)); lia. }
rewrite E, Z.land_assoc, land_pow2 by lia. rewrite Z.land_ones by lia. apply Z.mod_small.
assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
assert (x / 2 ^ k * 2 ^ k <= x) by (rewrite Z.mul_comm; apply Z.mul_div_le; lia).
split; [apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia | lia].
Qed.
Lemma aw_mask : forall w, 0 <= w -> w + 15 < 2 ^ 64 -> Z.land (w + 15) (18446744073709551600) = aw w.
Proof.
intros w H0 H1. change 18446744073709551600 with (2 ^ 64 - 2 ^ 4). rewrite land_m64 by lia.
unfold aw, ffalign. replace (w + 16 - 1) with (w + 15) by ring. reflexivity.
Qed.
Lemma ah_mask : forall h, 0 <= h -> h + 31 < 2 ^ 64 -> Z.land (h + 31) (18446744073709551584) = ah h.
Proof.
intros h H0 H1. change 18446744073709551584 with (2 ^ 64 - 2 ^ 5). rewrite land_m64 by lia.
unfold ah, ffalign. replace (h + 32 - 1) with (h + 31) by ring. reflexivity.
Qed.

Lemma aw_facts_n : forall w, 1 <= w -> w <= aw w <= w + 15 /\ aw w mod 16 = 0 /\ 16 <= aw w.
Proof.
intros w Hw. destruct (ffalign_bounds w 16 ltac:(lia) ltac:(lia)) as [B M]. unfold aw. split; [lia|]. split; [exact M|].
unfold ffalign. assert (1 <= (w + 16 - 1) / 16) by (apply Z.div_le_lower_bound; lia). lia.
Qed.
Lemma ah_facts_n : forall h, 1 <= h -> h <= ah h <= h + 31 /\ 32 <= ah h.
Proof.
intros h Hh. destruct (ffalign_bounds h 32 ltac:(lia) ltac:(lia)) as [B M]. unfold ah. split; [lia|].
unfold ffalign. assert (1 <= (h + 32 - 1) / 32) by (apply Z.div_le_lower_bound; lia). lia.
Qed.
