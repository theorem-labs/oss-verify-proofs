(* Decoder-neutral: ff_get_buffer with the frame clause hframe_nl.  Moved verbatim out of Y216SpecNl
   (runs/split-neutral/split.py). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Variables (LOGstk : Z) (LOGpre : hstate -> Z -> Prop).

Section y. Context {rc : RunCeil}.
Variables (GBstk : Z) (GBpre : hstate -> Z * Z -> Prop) (GBfp GBX : Z * Z -> Z -> Prop)
          (GBfail : hstate -> Z * Z -> hstate -> Z -> Prop) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop).

(* ---------- ff_get_buffer: Y216Spec.S_ff_get_buffer with the frame clause hframe_nl ---------- *)
Definition S_ff_get_buffer_gnl : scontract (Z * Z * Z * Z) :=
  SC GBstk (fun a => let '(c, f, _, _) := a in [c; f; 0])
     (fun _ a x => let '(c, f, _, _) := a in GBfp (c, f) x)
     (fun h a => let '(c, f, w, ht) := a in GBpre h (c, f) /\ h4 h (c + 112) w /\ h4 h (c + 116) ht /\
        0 <= w < 2 ^ 32 /\ 0 <= ht < 2 ^ 32)
     (fun h a h' r => let '(c, f, w, ht) := a in
        CallKit.hframe_nl (GBfp (c, f)) (GBX (c, f)) h h' /\ keeps_blocks h h' /\
        ((bv_swrap 64 r < 0 /\ GBfail h (c, f) h' r) \/
         (r = 0 /\ exists x, gb_ok c f w ht x h' /\ (forall y, planes x y -> fresh_low h y) /\ GBok' h (c, f) h' x)))
     s_noexit.

End y.
End NativeWorldImage.
