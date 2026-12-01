(* SPDX-License-Identifier: MIT *)
(* Port (agent G, 2026-11-20) of the QOI root's Codec/GetBuffer/GbArithN.v, verbatim (pure arithmetic, decoder-neutral);
   logical name NativeWorld.ZERO12V.Codec.BigG.GbArithN.  No change. *)
(** Buffer-request arithmetic WITHOUT the 16,384 clause: what ff_get_buffer's own size check
    av_image_check_size2(FFALIGN(w, 8), h, max_pixels) (with max_pixels <= 2^24, the harness value) implies for the
    quantities fuzz_get_buffer2 computes.  Pure integer arithmetic, decoder-neutral.

    Replacements for the ZERO12V root's enumeration- and class-based lemmas (its [GbArith], [Gb2Fps.sz_bounds]), which
    assume 1 <= w, h <= 16384 (a proof-technique limit, not a program fact):

      here                      ZERO12V root                         note
      [size2_dims]              (the class clause [dims_small])   w' = FFALIGN(w, 8), h < 2^21, w' h <= 2^24
      [land_pow2], [ffalign8_eq] [AlN.aw_ok] / [ah_ok] (forallb   FFALIGN as a bit mask, any x >= 0
                                over seq 1 16384), [Y216Impl1.land_m4]
      [aw_facts_n], [ah_facts_n] [GbArith.aw_facts], [ah_facts]    no upper bound 16384
      [ls0_eq_n], [ls12_eq_n]   [GbArith.ls0_eq], [ls12_eq]        hypothesis 1 <= w only
      [sz_bounds_n]             [Gb2Fps.sz_bounds] (and the        sizes <= 2^28 (the room clause's request bound)
                                [Gb2FpsN(b)] copies)               from the size check
      [ls_bounds_n]             [GbArith.gb_ranges] (linesizes)    linesizes <= 2^22 + 16
      [qoi_plane_bound]         (QOI only)                         one plane: FFALIGN(ch w, 8) * h <= 2^28

    The definitions [ffalign] .. [pixels] are the ZERO12V root's [GbArith] ones, verbatim. *)
From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

Definition ffalign (x a : Z) : Z := (x + a - 1) / a * a.     (* FFALIGN for a power of two a and x >= 0 *)
Definition ceil_rshift1 (x : Z) : Z := - ((- x) / 2).        (* AV_CEIL_RSHIFT(x, 1) *)
Definition aw (w : Z) : Z := ffalign w 16.
Definition ah (h : Z) : Z := ffalign h 32.
Definition ls0 (w : Z) : Z := ffalign (2 * aw w) 8.
Definition ls12 (w : Z) : Z := ffalign (2 * ceil_rshift1 (aw w)) 8.
Definition sz0 (w h : Z) : Z := ls0 w * ah h.
Definition sz12 (w h : Z) : Z := ls12 w * ah h.
Definition pixels (w h : Z) : Z := aw w * ah h.

(* av_image_check_size2 for pix_fmt NONE (GbBase.size2_ok, restated here so this module stays pure) *)
Definition size2_okN (w ht maxp : Z) : Prop :=
  1 <= w < 2 ^ 31 /\ 1 <= ht < 2 ^ 31 /\ (8 * w + 1024) * (ht + 128) < 2 ^ 31 - 1 /\ w * ht <= maxp < 2 ^ 63 - 1.

Lemma size2_dims : forall w' ht mp, size2_okN w' ht mp -> mp <= 2 ^ 24 ->
  1 <= w' < 2 ^ 21 /\ 1 <= ht < 2 ^ 21 /\ w' * ht <= 2 ^ 24.
Proof. intros w' ht mp (H1 & H2 & H3 & H4) Hm. split; [nia|]. split; [nia|]. lia. Qed.

Lemma ffalign_bounds : forall x a, 0 <= x -> 0 < a -> x <= ffalign x a <= x + a - 1 /\ ffalign x a mod a = 0.
Proof.
intros x a Hx Ha. unfold ffalign. pose proof (Z.div_mod (x + a - 1) a ltac:(lia)) as D.
pose proof (Z.mod_pos_bound (x + a - 1) a Ha) as M. split; [lia|]. rewrite Z.mod_mul by lia. reflexivity.
Qed.
Lemma ffalign_id : forall x a, 0 < a -> x mod a = 0 -> ffalign x a = x.
Proof.
intros x a Ha Hm. unfold ffalign. apply Z.mod_divide in Hm as [q ->]; [|lia].
replace (q * a + a - 1) with ((a - 1) + q * a) by ring. rewrite Z.div_add by lia.
rewrite Z.div_small by lia. ring.
Qed.

(* FFALIGN as the compiled bit mask: (x + 2^k - 1) & -2^k, for every x >= 0 (no enumeration) *)
Lemma land_pow2 : forall x k, 0 <= x -> 0 <= k -> Z.land x (- 2 ^ k) = x / 2 ^ k * 2 ^ k.
Proof.
intros x k Hx Hk.
assert (E : - 2 ^ k = Z.lnot (Z.ones k)) by (rewrite Z.ones_equiv; unfold Z.lnot, Z.pred; lia).
rewrite E, <- Z.ldiff_land. rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2 by lia.
rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
(* GbBase.ffalign8 (the mask 2^31 - 8 that the compiled code uses) is FFALIGN(w, 8) on the int range *)
Lemma ffalign8_eq : forall w, 0 <= w <= 2 ^ 31 - 9 -> Z.land (w + 7) (2 ^ 31 - 8) = ffalign w 8.
Proof.
intros w Hw. unfold ffalign. replace (w + 8 - 1) with (w + 7) by ring.
assert (E : Z.land (w + 7) (2 ^ 31 - 8) = Z.land (Z.land (w + 7) (- 2 ^ 3)) (2 ^ 31 - 1)).
{ rewrite <- Z.land_assoc. reflexivity. }
rewrite E, land_pow2 by lia. change (2 ^ 31 - 1) with (Z.ones 31). rewrite Z.land_ones by lia.
apply Z.mod_small. change (2 ^ 3) with 8. split; [apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia|].
assert ((w + 7) / 8 * 8 <= w + 7) by (pose proof (Z.mul_div_le (w + 7) 8); lia). lia.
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
Lemma ls0_eq_n : forall w, 1 <= w -> ls0 w = 2 * aw w.
Proof.
intros w Hw. destruct (aw_facts_n w Hw) as (_ & M & _). unfold ls0. apply ffalign_id; [lia|].
apply Z.mod_divide in M as [q Hq]; [|lia]. rewrite Hq. replace (2 * (q * 16)) with ((4 * q) * 8) by ring. apply Z.mod_mul. lia.
Qed.
Lemma ls12_eq_n : forall w, 1 <= w -> ls12 w = aw w.
Proof.
intros w Hw. destruct (aw_facts_n w Hw) as (_ & M & _). apply Z.mod_divide in M as [q Hq]; [|lia].
unfold ls12, ceil_rshift1. rewrite Hq.
replace (- (q * 16)) with ((- (8 * q)) * 2) by ring. rewrite Z.div_mul by lia.
replace (2 * - - (8 * q)) with ((2 * q) * 8) by ring. rewrite ffalign_id by (try lia; apply Z.mod_mul; lia). ring.
Qed.

(* aw w is at most w' + 8 for w' = FFALIGN(w, 8) *)
Lemma aw_le : forall w, 1 <= w -> aw w <= ffalign w 8 + 8.
Proof.
intros w Hw. destruct (ffalign_bounds w 8 ltac:(lia) ltac:(lia)) as [B8 M8]. destruct (aw_facts_n w Hw) as (A1 & A2 & _).
apply Z.mod_divide in M8 as [p Hp]; [|lia]. apply Z.mod_divide in A2 as [q Hq]; [|lia]. lia.
Qed.

(* the ZERO12V root's sizes (pix_fmt 47: Y plane 2 aw * ah, U and V aw * ah) from the size check alone *)
Theorem sz_bounds_n : forall w h mp, 1 <= w -> size2_okN (ffalign w 8) h mp -> mp <= 2 ^ 24 ->
  1 <= sz0 w h <= 2 ^ 28 /\ 1 <= sz12 w h <= 2 ^ 28.
Proof.
intros w h mp Hw Hs Hm. destruct (size2_dims _ _ _ Hs Hm) as (D1 & D2 & D3).
destruct (aw_facts_n w Hw) as (A1 & _ & A3). destruct (ah_facts_n h ltac:(lia)) as (H1 & H3). pose proof (aw_le w Hw) as AL.
unfold sz0, sz12. rewrite ls0_eq_n, ls12_eq_n by lia.
assert (P : aw w * ah h <= (ffalign w 8 + 8) * (h + 31)) by (apply Z.mul_le_mono_nonneg; lia).
split; nia.
Qed.
Theorem ls_bounds_n : forall w h mp, 1 <= w -> size2_okN (ffalign w 8) h mp -> mp <= 2 ^ 24 ->
  1 <= ls0 w <= 2 ^ 22 + 16 /\ 1 <= ls12 w <= 2 ^ 21 + 8 /\ ls0 w mod 2 = 0.
Proof.
intros w h mp Hw Hs Hm. destruct (size2_dims _ _ _ Hs Hm) as (D1 & D2 & D3).
destruct (aw_facts_n w Hw) as (A1 & A2 & A3). pose proof (aw_le w Hw) as AL.
rewrite ls0_eq_n, ls12_eq_n by lia. split; [lia|]. split; [lia|].
replace (2 * aw w) with (aw w * 2) by ring. apply Z.mod_mul. lia.
Qed.

(* QOI: one plane of linesize FFALIGN(ch * w, 8), ch = 3 or 4, height h *)
Theorem qoi_plane_bound : forall w h mp ch, (ch = 3 \/ ch = 4) -> 1 <= w -> size2_okN (ffalign w 8) h mp -> mp <= 2 ^ 24 ->
  1 <= ffalign (ch * w) 8 /\ ffalign (ch * w) 8 < 2 ^ 31 /\ 1 <= ffalign (ch * w) 8 * h <= 2 ^ 28.
Proof.
intros w h mp ch Hch Hw Hs Hm. destruct (size2_dims _ _ _ Hs Hm) as (D1 & D2 & D3).
destruct (ffalign_bounds w 8 ltac:(lia) ltac:(lia)) as [B8 _].
destruct (ffalign_bounds (ch * w) 8 ltac:(lia) ltac:(lia)) as [C8 _].
assert (L : ffalign (ch * w) 8 <= 4 * ffalign w 8 + 7) by lia.
assert (P : ffalign (ch * w) 8 * h <= (4 * ffalign w 8 + 7) * h) by (apply Z.mul_le_mono_nonneg_r; lia).
split; [lia|]. split; [lia|]. split; nia.
Qed.
