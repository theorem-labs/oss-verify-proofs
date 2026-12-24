(* SPDX-License-Identifier: MIT *)
(* DescFactsP: PROVED (by computation per format).
   Content: the descriptor av_pix_fmt_descriptors[FMT] (112 bytes) is image data, not an allocator static,
   outside the allocator context and apart from errno.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/DescFactsP.v (logical
   NativeWorld.Exp.Ffgb3.DescFactsP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/DescFacts411.v;
   generator chain: runs/x3-generic-chain/togen.py (CLJR Gb411 text renamed onto the R210 image by runs/r210-getbuffer), runs/x3b-wider-record (vertical chroma shift, hand edits listed in its PROGRESS.md), byte-identical through runs/ffgb-generic2/scripts/gen_x3c.py (planes_differ01/02 widening).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr YH03 YL07 YL01 YO0d YN07 YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Fg2EngP.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Lemma desc_img : forall i, 0 <= i < 112 -> in_img B (PIXDESC + i).
Proof. intros i Hi. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img. hnf. lia. Qed.
Lemma desc_static : forall i, 0 <= i < 112 -> ~ static_owned B (PIXDESC + i).
Proof. intros i Hi. unfold static_owned. cbn.
unfold src0_D_malloc_lock, src0_D_libc, src0_D_got_stack_chk_guard, src0_D_stack_chk_guard, src0_D_debruijn32, src0_D_size_classes,
  src0_D_small_cnt_tab, src0_D_med_cnt_tab, src0_D_vmlock. lia. Qed.
Lemma desc_ctx : forall i, 0 <= i < 112 -> ~ (ms_ctx B <= PIXDESC + i < ms_ctx B + CTX_SIZE).
Proof.
intros i Hi. assert (H : (PIXDESC + 112 <=? ms_ctx B) || (ms_ctx B + CTX_SIZE <=? PIXDESC) = true) by (vm_compute; reflexivity).
apply orb_prop in H as [H|H]; apply Z.leb_le in H; lia.
Qed.
Lemma desc_errno : forall i, 0 <= i < 112 -> ~ (errno_addr B <= PIXDESC + i < errno_addr B + 4).
Proof.
intros i Hi. assert (H : (PIXDESC + 112 <=? errno_addr B) || (errno_addr B + 4 <=? PIXDESC) = true) by (vm_compute; reflexivity).
apply orb_prop in H as [H|H]; apply Z.leb_le in H; lia.
Qed.
End c.
End NativeWorldImage.
