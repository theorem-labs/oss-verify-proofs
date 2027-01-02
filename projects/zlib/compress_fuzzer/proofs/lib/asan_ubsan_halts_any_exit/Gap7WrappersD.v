(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Ltac gap7wrappersd_fs_shed :=
  repeat match goal with
  | H : (_ <= _)%Z |- _ => revert H
  | H : (_ < _)%Z |- _ => revert H
  | H : (_ >= _)%Z |- _ => revert H
  | H : (_ > _)%Z |- _ => revert H
  | H : @eq Z _ _ |- _ => revert H
  | H : not _ |- _ => revert H
  | H : @eq bool _ _ |- _ => revert H
  | H : @eq nat _ _ |- _ => revert H
  | H : (_ <= _)%nat |- _ => revert H
  | H : (_ < _)%nat |- _ => revert H
  | H : (_ >= _)%nat |- _ => revert H
  | H : (_ > _)%nat |- _ => revert H
  | H : @eq N _ _ |- _ => revert H
  | H : (_ <= _)%N |- _ => revert H
  | H : (_ < _)%N |- _ => revert H
  | H : _ /\ _ |- _ => revert H
  | H : _ \/ _ |- _ => revert H
  | H : _ <-> _ |- _ => revert H
  end;
  repeat match goal with H : _ |- _ => clear H end.
Ltac Zify.zify_pre_hook ::= gap7wrappersd_fs_shed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsIn Inflate DeflateSpec StepReach
  DynTblOkHolds.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  DeclIface ZRepro ZReproL0E ZReproL0C ZReproQ6A ZReproQ6I ZReproQ6W
  W2Stream Q6AsmSupport Q6ZlibEntry Q6GzipEntry GtInfTotal
  GtAdlerChunk GtCrcChunk GtDecPump ZRRawShell
  Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Decapp DecappStrict
  Q6TailPos ZReproG6RawLen.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   0.  Supply arithmetic: the deflateBound ceiling fits the u32 budget at
       the 64 MiB input cap, at every config.
   ========================================================================== *)

Lemma zr_bound_fits : forall wb n,
  0 <= n < 67108864 ->
  zr_deflate_bound wb n <= 4294967290.
Proof.
  intros wb n [Hn0 Hn].
  unfold zr_deflate_bound, zr_wraplen.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 12) with 4096.
  change (2 ^ 14) with 16384.
  change (2 ^ 25) with 33554432.
  assert (H12 : n / 4096 <= n) by (apply Z.div_le_upper_bound; lia).
  assert (H14 : n / 16384 <= n) by (apply Z.div_le_upper_bound; lia).
  assert (H25 : n / 33554432 <= n) by (apply Z.div_le_upper_bound; lia).
  destruct (wb <? 0); [lia | destruct (15 <? wb); lia].
Qed.

(** Single-bit tests through division: both directions of
    [Z.land v (2^p) = 0  <->  (v / 2^p) mod 2 = 0] at [0 <= v]. *)
Lemma zr_land_pow2_of_div : forall v p,
  0 <= v -> 0 <= p ->
  (v / 2 ^ p) mod 2 = 0 ->
  Z.land v (2 ^ p) = 0.
Proof.
  intros v p Hv Hp Hb.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eqb_spec n p) as [->|Hne].
  - rewrite Z.pow2_bits_true by lia.
    rewrite andb_true_r.
    destruct (Z.testbit v p) eqn:E; [|reflexivity].
    apply Z.testbit_true in E; [|lia]. lia.
  - rewrite Z.pow2_bits_false by lia.
    apply andb_false_r.
Qed.

Lemma zr_div_of_land_pow2 : forall v p,
  0 <= v -> 0 <= p ->
  Z.land v (2 ^ p) = 0 ->
  (v / 2 ^ p) mod 2 = 0.
Proof.
  intros v p Hv Hp HL.
  pose proof (Z.mod_pos_bound (v / 2 ^ p) 2 ltac:(lia)) as HM.
  destruct (Z.eqb_spec ((v / 2 ^ p) mod 2) 1) as [E1|E1]; [|lia].
  exfalso.
  assert (ET : Z.testbit v p = true)
    by (apply Z.testbit_true; [lia | exact E1]).
  assert (EB : Z.testbit (Z.land v (2 ^ p)) p = true)
    by (rewrite Z.land_spec, ET, Z.pow2_bits_true by lia; reflexivity).
  rewrite HL, Z.bits_0 in EB. discriminate.
Qed.

(** The 2-byte LE hold, normalised. *)
Lemma zr_hold2_val : forall b0 b1,
  Z.shiftl b0 0 + Z.shiftl b1 8 = b0 + b1 * 256.
Proof.
  intros b0 b1.
  rewrite Z.shiftl_0_r, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 8) with 256. lia.
Qed.

Lemma zr_hold2_land255 : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.land (b0 + b1 * 256) (Z.shiftl 1 8 - 1) = b0.
Proof.
  intros b0 b1 H0 H1.
  change (Z.shiftl 1 8 - 1) with (Z.ones 8).
  rewrite Z.land_ones by lia.
  change (2 ^ 8) with 256.
  rewrite Z.mod_add by lia.
  apply Z.mod_small. lia.
Qed.

Lemma zr_hold2_shr8 : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.shiftr (b0 + b1 * 256) 8 = b1.
Proof.
  intros b0 b1 H0 H1.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 8) with 256.
  rewrite Z.div_add by lia.
  rewrite Z.div_small by lia. lia.
Qed.

Lemma zr_hold2_land15 : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.land (b0 + b1 * 256) (Z.shiftl 1 4 - 1) = b0 mod 16.
Proof.
  intros b0 b1 H0 H1.
  change (Z.shiftl 1 4 - 1) with (Z.ones 4).
  rewrite Z.land_ones by lia.
  change (2 ^ 4) with 16.
  replace (b0 + b1 * 256) with (b0 + (b1 * 16) * 16) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

(** [hold >> 4] decomposed: quotient/remainder form for the CINFO and
    FDICT reads. *)
Lemma zr_hold2_shr4 : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.shiftr (b0 + b1 * 256) 4 = b0 / 16 + b1 * 16.
Proof.
  intros b0 b1 H0 H1.
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 4) with 16.
  replace (b0 + b1 * 256) with (b0 + (b1 * 16) * 16) by lia.
  rewrite Z.div_add by lia. lia.
Qed.

Lemma zr_hold2_cinfo : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.land (b0 / 16 + b1 * 16) (Z.shiftl 1 4 - 1) = b0 / 16.
Proof.
  intros b0 b1 H0 H1.
  change (Z.shiftl 1 4 - 1) with (Z.ones 4).
  rewrite Z.land_ones by lia.
  change (2 ^ 4) with 16.
  rewrite Z.mod_add by lia.
  apply Z.mod_small.
  split; [apply Z.div_le_lower_bound; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma zr_hold2_fdict : forall b0 b1,
  0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.land (u8 b1) 32 = 0 ->
  Z.land (b0 / 16 + b1 * 16) 512 = 0.
Proof.
  intros b0 b1 H0 H1 HFD.
  assert (Hq : 0 <= b0 / 16 < 16)
    by (split; [apply Z.div_le_lower_bound; lia
               | apply Z.div_lt_upper_bound; lia]).
  unfold u8 in HFD.
  rewrite (Z.mod_small b1 256) in HFD by lia.
  change 32 with (2 ^ 5) in HFD.
  apply (zr_div_of_land_pow2 b1 5 ltac:(lia) ltac:(lia)) in HFD.
  change (2 ^ 5) with 32 in HFD.
  change 512 with (2 ^ 9).
  apply zr_land_pow2_of_div; [lia | lia |].
  change (2 ^ 9) with 512.
  replace (b0 / 16 + b1 * 16) with
    (b0 / 16 + (b1 mod 32) * 16 + (b1 / 32) * 512) by (rewrite (Z.div_mod b1 32) at 2 by lia; lia).
  rewrite Z.div_add by lia.
  rewrite (Z.div_small (b0 / 16 + b1 mod 32 * 16) 512)
    by (pose proof (Z.mod_pos_bound b1 32 ltac:(lia)); lia).
  rewrite Z.add_0_l. exact HFD.
Qed.












Ltac Zify.zify_pre_hook ::= idtac.
