From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* SCRATCH, runtime receipt pending. Selected allocator closure from ZERO12VCodecAlloc; no unused free/caller premises. *)

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig4.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP09 YM05 YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YL01 YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Spec.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmPre AvPreAll AvGlueAll AvmzRun BaRun RsRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import PmBridge AvBridgeAll Avmz Ba2 Bz2 Rs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec Require Import ZERO12VCodecFacts.
Definition codec_API (image : NativeRunImage) (rc : RunCeil) := @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API image rc.
Open Scope Z_scope.

Local Notation AXof image rc := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.vnull_AX image rc).

Theorem zero12v_posix_memalign : forall (image : NativeRunImage) (rc : RunCeil),
  s_holds (codec_API image rc) (@S_posix_memalign image rc) PM_ENTRY.
Proof.
intros image rc.
exact (@pm_holds image rc (codec_API image rc)
         (fun fx => @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlBig4.src0_pm16_all image fx rc (@aa_malloc rc _ (codec_API image rc) fx))
         (@codec_IMG_64 image) (@codec_ERRNO_blk image _ (AXof image rc))).
Qed.

Theorem zero12v_av_malloc_all : forall (image : NativeRunImage) (rc : RunCeil),
  s_holds (codec_API image rc) (@S_av_malloc_all image rc) AV_ENTRY.
Proof.
intros image rc.
exact (@av_malloc_all_holds image rc (codec_API image rc)
         (fun fx => @src0_av_all image fx rc (@aa_malloc rc _ (codec_API image rc) fx))
         (@codec_IMG_64 image) (@codec_ERRNO_blk image _ (AXof image rc))).
Qed.

Theorem zero12v_av_mallocz : forall (image : NativeRunImage) (rc : RunCeil),
  s_holds (codec_API image rc) (@S_av_mallocz image rc) AVZ_ENTRY.
Proof.
intros image rc.
exact (@av_mallocz_holds image rc (codec_API image rc) (AXof image rc) (zero12v_posix_memalign image rc)
         (@codec_IMG_64 image) (@codec_ERRNO_blk image _ (AXof image rc))).
Qed.

Theorem zero12v_buffer_alloc : forall (image : NativeRunImage) (rc : RunCeil),
  s_holds (codec_API image rc) (@S_buffer_alloc3 image rc) BA_ENTRY.
Proof.
intros image rc.
exact (@av_buffer_alloc_holds image rc (codec_API image rc) (AXof image rc) (zero12v_av_malloc_all image rc) (zero12v_av_mallocz image rc)).
Qed.

Theorem zero12v_buffer_allocz : forall (image : NativeRunImage) (rc : RunCeil),
  s_holds (codec_API image rc) (@S_buffer_allocz3 image rc) BZ_ENTRY.
Proof.
intros image rc.
exact (@av_buffer_allocz_holds image rc (codec_API image rc) (AXof image rc) (zero12v_buffer_alloc image rc)).
Qed.

Theorem zero12v_refstruct_alloc0 : forall (image : NativeRunImage) (rc : RunCeil),
  s_holds (codec_API image rc) (@S_refstruct_alloc0 image rc) RS_ENTRY.
Proof.
intros image rc.
exact (@av_refstruct_alloc0_holds image rc (codec_API image rc) (AXof image rc) (zero12v_av_malloc_all image rc)).
Qed.
