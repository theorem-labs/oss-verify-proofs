(* SPDX-License-Identifier: MIT *)
(* Raw overlay bytes dominate every ROM suffix. These facts make no claim
   that bytes outside the ELF image miss the native vDSO. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0n.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.StartupScratch Require Import NativeRunSegments.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.RunSegmentsPrototype Require Import NativeSuffix.
Import ListNotations.
Open Scope Z_scope.

Lemma mbyte_of_some : forall segs m a b,
m (Z_to_bv 64 a) = Some b -> mbyte segs m a = Some b.
Proof. intros segs m a b H. unfold mbyte. rewrite H. reflexivity. Qed.
Lemma mbyte_eq_raw_of_present : forall segs m a,
present m a -> mbyte segs m a = m (Z_to_bv 64 a).
Proof. intros segs m a [b Hb]. unfold mbyte. rewrite Hb. reflexivity. Qed.
Lemma raw_value_of_mbyte_present : forall segs m a b,
present m a -> mbyte segs m a = Some b -> m (Z_to_bv 64 a) = Some b.
Proof. intros segs m a b Hp Hb. rewrite mbyte_eq_raw_of_present in Hb by exact Hp. exact Hb. Qed.
Lemma overlay_zero_raw : forall m a n x,
0 <= x < 2^64 -> bv_unsigned a <= x < bv_unsigned a + bv_unsigned n ->
apply_zeros m [(a,n)] (Z_to_bv 64 x) = Some (Z_to_bv 8 0).
Proof.
intros m a n x Hx Hrange. apply apply_zeros1_in.
rewrite Z_to_bv_unsigned. rewrite bv_wrap_small by (change (bv_modulus 64) with (2^64); exact Hx). exact Hrange.
Qed.
Lemma framed_overlay_zero_mbyte : forall segs m m' a n x,
0 <= x < 2^64 -> bv_unsigned a <= x < bv_unsigned a + bv_unsigned n ->
m' (Z_to_bv 64 x) = apply_zeros m [(a,n)] (Z_to_bv 64 x) ->
mbyte segs m' x = Some (Z_to_bv 8 0).
Proof. intros. apply mbyte_of_some. rewrite H1. apply overlay_zero_raw; assumption. Qed.
Lemma present_frame : forall m m' x,
present m x -> m' (Z_to_bv 64 x) = m (Z_to_bv 64 x) -> present m' x.
Proof. intros m m' x [b Hb] Hframe. exists b. rewrite Hframe. exact Hb. Qed.

(* Actual native run segments, not a premise saying their ROM misses a. *)
Lemma native_writable_raw_value : forall inp sp mb m a b,
0 <= a < 2^64 -> ~ in_img1 a ->
writable_at (run_segments ZImage.zsegs inp sp mb) m a ->
mbyte (run_segments ZImage.zsegs inp sp mb) m a = Some b ->
m (Z_to_bv 64 a) = Some b.
Proof.
intros inp sp mb m a b Ha Hni Hw Hb. eapply raw_value_of_mbyte_present; [|exact Hb].
exact (native_writable_off_img_present inp sp mb m a Ha Hni Hw).
Qed.

(* Writability gives raw presence even when a readonly suffix has ROM bytes.
   Actual YN0c only has this fact for its first eight metadata bytes. *)
Lemma native_mapping_presence : forall inp sp mb m base len,
0 <= base -> base + len <= 2^64 ->
(forall x, base <= x < base+len -> ~ in_img1 x) ->
(forall x, base <= x < base+len -> writable_at (run_segments ZImage.zsegs inp sp mb) m x) ->
forall x, base <= x < base+len -> present m x.
Proof.
intros inp sp mb m base len Hlo Hhi Himg Hw x Hx.
eapply native_writable_off_img_present; [lia|apply Himg; exact Hx|apply Hw; exact Hx].
Qed.

(* YN0e.P9 pattern: HS9 supplies writable metadata bytes at the head;
   existing P6 plus the raw W9 frame preserves the rest. *)
Lemma native_head_tail_presence : forall inp sp mb m0 m1 base len,
0 <= base -> base+len <= 2^64 ->
(forall x, base <= x < base+len -> present m0 x) ->
(forall x, base <= x < base+len -> ~ in_img1 x) ->
(forall x, base <= x < base+8 -> writable_at (run_segments ZImage.zsegs inp sp mb) m1 x) ->
(forall x, base+8 <= x < base+len -> m1 (Z_to_bv 64 x) = m0 (Z_to_bv 64 x)) ->
forall x, base <= x < base+len -> present m1 x.
Proof.
intros inp sp mb m0 m1 base len Hlo Hhi P0 Himg Hw Hframe x Hx.
destruct (Z_lt_le_dec x (base+8)) as [Hhead|Htail].
- eapply native_writable_off_img_present; [lia|apply Himg; exact Hx|apply Hw; lia].
- eapply present_frame; [apply P0; exact Hx|apply Hframe; lia].
Qed.
(* Exact YN0c.ZP pattern: writable first eight bytes plus the actual
   zero-overlay raw frame for the remainder. *)
Lemma native_zeroed_head_tail_presence : forall inp sp mb m0 m1 a n,
0 <= bv_unsigned a -> bv_unsigned a + bv_unsigned n <= 2^64 ->
(forall x, bv_unsigned a <= x < bv_unsigned a + bv_unsigned n -> ~ in_img1 x) ->
(forall x, bv_unsigned a <= x < bv_unsigned a+8 -> writable_at (run_segments ZImage.zsegs inp sp mb) m1 x) ->
(forall x, bv_unsigned a+8 <= x < bv_unsigned a+bv_unsigned n ->
 m1 (Z_to_bv 64 x) = apply_zeros m0 [(a,n)] (Z_to_bv 64 x)) ->
forall x, bv_unsigned a <= x < bv_unsigned a+bv_unsigned n -> present m1 x.
Proof.
intros inp sp mb m0 m1 a n Hlo Hhi Himg Hw Hframe.
eapply native_head_tail_presence; [exact Hlo|exact Hhi| |exact Himg|exact Hw|exact Hframe].
intros x Hx. exists (Z_to_bv 8 0). apply overlay_zero_raw; [lia|exact Hx].
Qed.
Definition overlay_memory_checked :=
(@mbyte_of_some, @mbyte_eq_raw_of_present, @raw_value_of_mbyte_present,
 @framed_overlay_zero_mbyte, @native_writable_raw_value,
 @native_mapping_presence, @native_head_tail_presence, @native_zeroed_head_tail_presence).
Goal True. idtac "AUDIT::overlay_memory_checked". Abort.
Print Assumptions overlay_memory_checked.
