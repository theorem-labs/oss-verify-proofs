(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3e.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).

(* Adapted from ZERO12V's VnullHI.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer: the decoder descriptor and the end of the
   harness's written range are read from the generated sheets (CodecSyms.CS_codec, AX_c + 24), not written as numbers. *)
(** ZERO12V's harness-state invariant (the form of ZERO12V's zero12v_HI): the harness's static [c] (a pointer) is NULL, or it
    points at the codec descriptor ff_zero12v_decoder and av_log_level (4 bytes) is 0.  It is local to the harness's
    written globals [ms_hw] and holds of the image's bytes of them. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP08 YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN3e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSyms.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Existing Instance PropExec.fx0.
Definition A_codec : Z := CS_codec.
Definition zero12v_HI (segs : list Segment) (m : word -> option byte) : Prop :=
word_mem segs m (AX_c) 0 \/
(word_mem segs m (AX_c) A_codec /\
 forall k, 0 <= k < 4 -> mbyte segs m (AX_av_log_level + k) = Some (Z_to_bv 8 0)).
Lemma zero12v_HI_local : forall B,
(forall a, AX_c <= a < AX_c + 8 -> in_hwB B a) ->
(forall a, AX_av_log_level <= a < AX_av_log_level + 4 -> in_hwB B a) ->
hi_local B (zero12v_HI (ms_segs B)).
Proof.
intros B Hc Hl m m' Heq H.
assert (Wc : forall v, word_mem (ms_segs B) m (AX_c) v -> word_mem (ms_segs B) m' (AX_c) v).
{ intros v Hw k Hk. rewrite Heq by (apply Hc; lia). apply Hw. exact Hk. }
destruct H as [H|[H1 H2]]; [left; apply Wc, H|right; split; [apply Wc, H1|]].
intros k Hk. rewrite Heq by (apply Hl; lia). apply H2. exact Hk.
Qed.
(* the image's bytes of c are zero (c is in .bss) *)
Lemma zero12v_img_c_zero : forall k, (k < 8)%nat ->
img_byte zsegs (AX_c + Z.of_nat k) = Some (Z_to_bv 8 (le_byte 0 8 k)).
Proof.
intros k Hk.
do 8 (destruct k as [|k]; [vm_compute; reflexivity|]). lia.
Qed.
Lemma zero12v_HI_of_img : forall m,
(forall a, AX_c <= a < AX_c + 8 -> mbyte zsegs m a = img_byte zsegs a) -> zero12v_HI zsegs m.
Proof.
intros m H. left. intros k Hk. rewrite H by lia. apply zero12v_img_c_zero. exact Hk.
Qed.
(* the side conditions of ZAllocator.plain_halts_from_harness_h for it *)
Lemma zero12v_hi_local : hi_local src0_msyms (zero12v_HI zsegs).
Proof.
apply zero12v_HI_local.
- intros a Ha. exists (AX_c, (AX_c + 24)). split; [cbn; tauto | cbn [fst snd]; lia].
- intros a Ha. exists (AX_av_log_level, AX_av_log_level + 4). split; [cbn; tauto | cbn [fst snd]; lia].
Qed.
Lemma zero12v_hw_check : hw_check src0_msyms = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero12v_HI_img : HI_img src0_msyms (zero12v_HI zsegs).
Proof.
intros m Hm. apply zero12v_HI_of_img. intros a Ha. apply Hm.
exists (AX_c, (AX_c + 24)). split; [cbn; tauto | cbn [fst snd]; lia].
Qed.

End NativeWorldImage.
