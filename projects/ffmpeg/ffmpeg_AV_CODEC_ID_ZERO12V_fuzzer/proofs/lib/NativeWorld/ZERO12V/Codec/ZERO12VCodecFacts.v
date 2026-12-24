(* SPDX-License-Identifier: MIT *)
(* Codec side: the small side hypotheses of the promoted codec proofs (exp7-exp13), discharged for this image and for
   the root's allocator instance.  Each lemma is one of the section hypotheses the promoted theorems carry:
     IMG_LOW, IMG_rng, ERRNO_LOW        (Y216Impl3, GbSpec2, Gb2Chain, AvBridge, FreeBridge);
     ERRNO_blk                          (Gb2Chain, AvBridge), from AllocExtra and the errno check;
     ALLOC_img, ALLOC_ctx, ALLOC_static (Gb2Chain: alloc_pixels is plain image data).
   Nothing here is assumed; ZERO12VCodec.v uses these so the implication theorems do not list them as premises. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YI5c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0k.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr YH03 YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Spec.
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {fx : PropExec.FPState} {rc : RunCeil}.

Lemma codec_IMG_rng : forall a, in_img B a -> AX_page_ro <= a < AX_page_end.
Proof. intros a H. exact (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.B1_img_range a H). Qed.
Lemma codec_IMG_LOW : forall a, in_img B a -> 0 <= a < alloc_ceiling.
Proof.
intros a H. pose proof (codec_IMG_rng a H) as R. pose proof YM05.alloc_ceiling_val as ACV.
pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.img_low as IL. lia.
Qed.
Lemma codec_IMG_64 : forall a, in_img B a -> 0 <= a < 2 ^ 64.
Proof. intros a H. pose proof (codec_IMG_rng a H) as R. lia. Qed.
Lemma codec_ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Proof. pose proof OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PostK.errno_low as EL. pose proof YM05.alloc_ceiling_val as ACV. lia. Qed.
Lemma codec_ERRNO_blk : forall (MR : MR_t), AllocExtra B MR ->
  forall L A m md p n i, MR L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).
Proof.
intros MR AX L A m md p n i HMR Hin Hi He.
destruct (errno_check_sound B _ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0k.src0_errno_check He) as (Himg & _).
exact (ax_blocks_img AX L A m md p n i HMR Hin Hi Himg).
Qed.

(* alloc_pixels and max_alloc_pixels (16 bytes of .bss): image data, outside the allocator context and statics *)
Lemma codec_ALLOC_img : forall i, 0 <= i < 16 -> in_img B (ALLOC_PIXELS_G + i).
Proof. intros i Hi. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YI5c.src0_sink_in_img. unfold ALLOC_PIXELS_G. lia. Qed.
Lemma codec_ALLOC_ctx : forall i, 0 <= i < 16 -> ~ (ms_ctx B <= ALLOC_PIXELS_G + i < ms_ctx B + CTX_SIZE).
Proof. intros i Hi. unfold ALLOC_PIXELS_G, CTX_SIZE. cbn. unfold YH03.src0_D_malloc_context. lia. Qed.
Lemma codec_ALLOC_static : forall i, 0 <= i < 16 -> ~ static_owned B (ALLOC_PIXELS_G + i).
Proof. intros i Hi. unfold static_owned, ALLOC_PIXELS_G. cbn.
unfold src0_D_malloc_lock, src0_D_libc, src0_D_got_stack_chk_guard, src0_D_stack_chk_guard, src0_D_debruijn32, src0_D_size_classes,
  src0_D_small_cnt_tab, src0_D_med_cnt_tab, src0_D_vmlock. lia. Qed.
End c.
End NativeWorldImage.
Print Assumptions codec_ERRNO_blk.
Print Assumptions codec_ALLOC_static.
