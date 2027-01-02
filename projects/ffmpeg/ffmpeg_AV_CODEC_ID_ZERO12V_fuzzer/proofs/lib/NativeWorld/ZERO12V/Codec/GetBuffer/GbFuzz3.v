(* SPDX-License-Identifier: MIT *)
(* ff_get_buffer: the failure obligation strengthened to what the harness call rule needs (2026-11-17). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import Conseq.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness GbFuzz GbFuzz2.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

(* ---------- the failure side, in the form the harness rule needs ----------
   GbSpec2.GBfail_fuzz2 with FnLang.hframe says: exact code, no block added, frame at get_frame_defaults, memory
   outside the footprint and outside allocator-owned bytes unchanged.  It does NOT say what the allocator state is at
   return, and the driver's resource invariant RK is a statement about that state.  Under the room the success path
   needs, every reachable failure of ff_get_buffer(avctx, frame, 0) on an unreferenced frame happens before any
   allocator call (source and disassembly, 2026-11-17: av_image_check_size2 / pix_fmt / data[] already set give
   EINVAL before ff_decode_frame_props; the fuzzer's pixel budget gives ENOMEM after avcodec_align_dimensions2 only;
   the cleanup av_frame_unref frees nothing; the later ENOMEM exits need av_buffer_allocz or the refstruct allocation
   to return NULL).  So the failure post can say:
     fail_same   layout, allocator state and model are unchanged, memory outside the footprint GBfp_e2 is unchanged
                 (FnLang.hsame, all addresses), and no byte loses writability. *)
Definition fail_same (cf : Z * Z) (h h' : hstate) : Prop :=
  hsame (GBfp_e2 cf) h h' /\
  (forall a, 0 <= a < 2 ^ 64 -> writable_at zsegs (h_mem h) a -> writable_at zsegs (h_mem h') a).
Definition GBfail_fuzz3 (h : hstate) (cf : Z * Z) (h' : hstate) (r : Z) : Prop :=
  GBfail_fuzz2 h cf h' r /\ fail_same cf h h'.

Variable sar_ok : Z -> Z -> Z -> Prop.
Variable GBstk : Z.
Variable GBpre : hstate -> Z * Z -> Prop.
Definition S_ff_get_buffer_fuzz3 : scontract (Z * Z * Z * Z) :=
  @S_ff_get_buffer native_image_ctx rc GBstk GBpre GBfp_e2 GBX_e GBfail_fuzz3 (GBok_e2 sar_ok).
(* THE NEW OBLIGATION (beside GbSpec2.FF_GET_BUFFER_OBLIGATION2, which it implies) *)
Definition FF_GET_BUFFER_OBLIGATION3 (API : AllocAPI B) : Prop :=
  s_holds API S_ff_get_buffer_fuzz3 FF_GET_BUFFER_PC.

Lemma obligation3_2 : forall API, FF_GET_BUFFER_OBLIGATION3 API ->
  @FF_GET_BUFFER_OBLIGATION2 native_image_ctx rc sar_ok GBstk GBpre API.
Proof.
intros API H s a Hpre. apply (SR_mono _ _ _ _ (H s a Hpre)).
intros c [s' [(-> & Hstd & Hscr & (h' & Hoff & Hr)) | (xpc & -> & HM & (h' & Hoff & He))]].
- exists s'. left. split; [reflexivity|]. split; [exact Hstd|]. split; [exact Hscr|]. exists h'. split; [exact Hoff|].
  destruct a as [[[cc f] w] ht]. cbn [sc_ret S_ff_get_buffer_fuzz3 S_ff_get_buffer] in Hr |- *.
  destruct Hr as (Hf & Hk & [(Hn & (Hf2 & _)) | Hok]).
  + split; [exact Hf|]. split; [exact Hk|]. left. split; [exact Hn | exact Hf2].
  + split; [exact Hf|]. split; [exact Hk|]. right. exact Hok.
- exists s'. right. exists xpc. split; [reflexivity|]. split; [exact HM|]. exists h'. split; [exact Hoff | exact He].
Qed.

End c.
End NativeWorldImage.
