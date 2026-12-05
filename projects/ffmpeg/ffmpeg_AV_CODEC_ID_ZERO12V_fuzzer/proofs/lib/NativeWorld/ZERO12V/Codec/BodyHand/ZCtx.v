(* SCRATCH, runtime receipt pending. Copied provider; unchanged statements. *)

(* SPDX-License-Identifier: MIT *)
(** The allocator context block is allocator-owned, for the root's concrete allocator instance
    ([ZERO12VCodecPremises.codec_API]): every address of [ms_ctx, ms_ctx + CTX_SIZE) is in the footprint (the
    [LCtx 0] region, by [mc_ctx]) and is in no user block (user blocks never meet the image, [ax_blocks_img], and
    the context is in the image, [so_ctx_img]).  No premise. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP09 YM05 YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01 YO0d YN03 YN2b.
Definition codec_API (image : NativeRunImage) (rc : RunCeil) := @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API image rc.
Open Scope Z_scope.

Theorem codec_ctx_owned : forall (image : NativeRunImage) (rc : RunCeil) L A m md x,
  aa_MR (codec_API image rc) L A m md ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.ctxX (native_image_ctx := image) x ->
  owned (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) L A x.
Proof.
intros image rc L A m md x HMR Hx.
pose proof (MRx_MRc _ _ _ _ _ HMR) as M.
pose proof (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_allocator_extra image rc) as AX.
left. split.
- exists (LCtx 0, CTX_SIZE). split; [left; reflexivity|]. cbn [fst snd loc_addr].
  rewrite (mc_ctx _ _ _ _ _ M). unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.ctxX in Hx. lia.
- intros ([bp bn] & Hb & Hbx). cbn [fst snd] in Hbx.
  apply (ax_blocks_img AX L A m md bp bn (x - ptr_addr L bp) HMR Hb).
  + unfold ptr_addr. lia.
  + replace (ptr_addr L bp + (x - ptr_addr L bp)) with x by lia.
    apply (so_ctx_img _ (mc_syms _ _ _ _ _ M)). exact Hx.
Qed.
