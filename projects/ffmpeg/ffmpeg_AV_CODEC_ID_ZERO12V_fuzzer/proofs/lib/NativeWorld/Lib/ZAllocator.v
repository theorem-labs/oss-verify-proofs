(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: written for zlib/checksum_fuzzer on the frame of the cgif proof's library; 5 of its 29 lines of code, among them its imports, match lines of proofs/cgif/cgif_rgb_fuzzer/lib/YCfw.v up to module paths and module names, and the rest is new. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/ZAllocator.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed; zlib_ renamed adpcm_, and the contract of zlib's checksum harness replaced by this fuzz target's (adpcm_harness_contract). *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/ZAllocator.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and the glue names that carried the source's name (adpcm_ prefix) made generic (tgt_ prefix). *)
(* Modified by Trevor Hansen, 2026-11: the harness contract also stated with a harness-state invariant HI (tgt_harness_contract_h), and the whole-program theorem over it (plain_halts_from_harness_h; its instance with HI := True, plain_halts_from_harness_h_true; and the old contract through it, plain_halts_from_harness_old). *)
(* Modified by Trevor Hansen, 2026-11: the harness's lib_shape is VNULL's (ZShape.vnull_shape: room for and a bound after 5 small allocations per call) in place of the checksum harness's. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YI5c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0i.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0s.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0i.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0w.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0x.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN10.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN23.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN33.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZComplete.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation HI := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1u.HI native_image_ctx) (only parsing).
Local Notation MRx_AllocExtra := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN33.MRx_AllocExtra native_image_ctx) (only parsing).
Local Notation src0_API := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN33.src0_API native_image_ctx) (only parsing).
Local Notation src0_alloc_meta := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0i.src0_alloc_meta native_image_ctx) (only parsing).
Local Notation src0_alloc_slot := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN10.src0_alloc_slot native_image_ctx) (only parsing).
Local Notation src0_malloc_small := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN23.src0_malloc_small native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0_ntA := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0x.src0_ntA native_image_ctx) (only parsing).
Local Notation tgt_runtime_contracts := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZComplete.tgt_runtime_contracts native_image_ctx) (only parsing).
Local Notation tgt_runtime_contracts_h := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZComplete.tgt_runtime_contracts_h native_image_ctx) (only parsing).








(** Allocator composition adapted from the pinned cgif YZ04 proof, using the
    separately rechecked zlib-specific routine certificates. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g YL0i YL0s YL1a YN33 YN0i YN10 YN0x YN23.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2b YN25.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0w.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import ZTraceSpec ZShape.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib Require Import ZComplete.
Section Allocator.
Context {rc : RunCeil}.
Let AMH : forall fx : FPState, @alloc_meta_hyp fx rc src0_msyms :=
  fun fx => (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0i.src0_alloc_meta native_image_ctx) fx rc.
Let ASH : forall fx : FPState, @alloc_slot_hyp fx rc src0_msyms :=
  fun fx => (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN10.src0_alloc_slot native_image_ctx) fx rc.
Let MSH : forall fx : FPState, @malloc_small_hyp fx rc src0_msyms :=
  fun fx => (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN23.src0_malloc_small native_image_ctx) fx rc (ASH fx).
Let NTA : forall fx : FPState, @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0w.ntA_hyp fx rc src0_msyms :=
  fun fx => (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0x.src0_ntA native_image_ctx) fx rc.
Definition tgt_API : AllocAPI src0_msyms := src0_API AMH MSH NTA.
Theorem tgt_allocator_extra : AllocExtra src0_msyms (aa_MR tgt_API).
Proof. apply MRx_AllocExtra. Qed.
End Allocator.
Definition tgt_harness_contract : Prop := forall rc : RunCeil,
  @lib_contract_x_all rc vnull_shape src0_msyms (@tgt_API rc)
    src0_sink_head src0_sink LIBPC RA_LIB EMPTY LIB_STACK.
Theorem runtime_contracts_from_harness :
  tgt_harness_contract -> tgt_runtime_contracts.
Proof.
  intros H rc. exists (@tgt_API rc). split.
  - apply tgt_allocator_extra.
  - apply H.
Qed.
Definition tgt_harness_contract_h (HI : (word -> option byte) -> Prop) : Prop := forall rc : RunCeil,
  @lib_contract_xh_all rc vnull_shape src0_msyms (@tgt_API rc)
    src0_sink_head src0_sink HI LIBPC RA_LIB EMPTY LIB_STACK.
Theorem runtime_contracts_h_from_harness : forall HI, tgt_harness_contract_h HI -> tgt_runtime_contracts_h HI.
Proof.
  intros HI H rc. exists (@tgt_API rc). split.
  - apply tgt_allocator_extra.
  - apply H.
Qed.
(* the kit's whole-program theorem over the new contract *)

(* WAV's instance: HI := True *)

(* and the old contract still suffices, through it *)


End NativeWorldImage.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g YL0i YL0s YL1a YN33 YN0i YN10 YN0x YN23.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2b YN25.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0w.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import ZTraceSpec ZShape.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib Require Import ZComplete.

(* Global official composition: specialize the proved family at the actual run. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage OfficialEntryFacts.
#[local] Existing Instance PropExec.fx0.

Theorem plain_halts_from_harness_h : forall HI : NativeRunImage -> (word -> option byte) -> Prop,
  (forall image, hi_local (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) (HI image)) ->
  (forall image, hw_check (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) = true) ->
  (forall image, HI_img (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms image) (HI image)) ->
  (forall image, @tgt_harness_contract_h image (HI image)) -> Statements.plain_halts.
Proof.
  intros HI Hloc Hhw Himg H.
  apply (plain_halts_from_runtime_contracts_h HI Hloc Hhw Himg).
  intros image. exact (@runtime_contracts_h_from_harness image (HI image) (H image)).
Qed.
Theorem plain_halts_from_harness_h_true :
  (forall image, @tgt_harness_contract_h image (fun _ => True)) -> Statements.plain_halts.
Proof.
  apply (plain_halts_from_harness_h (fun _ _ => True)).
  - intros image. apply hi_local_true.
  - intros image. vm_compute. reflexivity.
  - intros image. apply HI_img_true.
Qed.
Theorem plain_halts_from_harness_old :
  (forall image, @tgt_harness_contract image) -> Statements.plain_halts.
Proof.
  intros H. apply plain_halts_from_harness_h_true.
  intros image rc. apply lib_contract_xh_all_of_x. apply H.
Qed.
