(* SPDX-License-Identifier: MIT *)
(* decode_frame's contract and its ff_get_buffer sub-contract restated with the frame clause
   [CallKit.hframe_nl] ([FnLang.hframe] without its [layout_le] clause) in place of [FnLang.hframe].  Otherwise
   text-identical to [Y216Spec.S_ff_get_buffer], [Y216Spec.y216_ret] and [Y216Spec.S_y216_decode]; the precondition
   and the cell sets are reused from Y216Spec.
   Difference from [Y216Spec.S_ff_get_buffer] / [FfgbSpec.S_ff_get_buffer_nl] besides the frame clause (2026-11-18):
   the precondition also asks [0 <= w < 2^32] and [0 <= ht < 2^32] for the width / height ARGUMENTS.  Without it the
   success outcome is unprovable: [h4 h (c + 112) w] pins w only modulo 2^32, while [gb_ok] (1 <= w, the plane extents
   with 2 w) needs the actual value.  The caller (decode_frame) has 0 <= w, ht <= 16384 in its precondition.
   [FfgbSpec5.gnl_of_nl] converts a contract in the [FfgbSpec.S_ff_get_buffer_nl] form (the failure exits) into this
   form at the harness's footprint, exempt set and failure post ([FfgbSpec5.S_ff_get_buffer_nr]). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require FfgbSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Export GbFuzzNl.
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

(* ---------- decode_frame: Y216Spec.y216_ret / S_y216_decode with hframe_nl ---------- *)
Definition y216_ret_nl (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  let '(c, f, g, p, sz, w, ht, d) := a in
  (sz < need_bytes w ht /\ bv_swrap 64 r = -22 /\ hsame (fun _ => False) h h') \/
  (need_bytes w ht <= sz /\ bv_swrap 64 r < 0 /\ CallKit.hframe_nl (GBfp (c, f)) (GBX (c, f)) h h' /\ keeps_blocks h h' /\ GBfail h (c, f) h' r) \/
  (need_bytes w ht <= sz /\ r = sz /\ exists hg x,
     CallKit.hframe_nl (GBfp (c, f)) (GBX (c, f)) h hg /\ keeps_blocks h hg /\ gb_ok c f w ht x hg /\
     (forall y, planes x y -> fresh_low h y) /\ GBok' h (c, f) hg x /\
     hsame (fun y => g <= y < g + 4 \/ planes x y) hg h' /\ h4 h' g 1 /\
     hrange h' (gd0 x) (ge0 x - gd0 x) /\ hrange h' (gd1 x) (ge1 x - gd1 x) /\ hrange h' (gd2 x) (ge2 x - gd2 x)).
Definition S_y216_decode_nl : scontract (Z * Z * Z * Z * Z * Z * Z * Z) :=
  SC (80 + Z.max LOGstk GBstk) (fun a => let '(c, f, g, p, _, _, _, _) := a in [c; f; g; p])
     (fun _ a x => let '(c, f, g, p, sz, _, _, d) := a in
        y216_cells c g p x \/ y216_fcells f x \/ d <= x < d + sz \/ GBfp (c, f) x)
     (@y216_pre native_image_ctx LOGpre rc GBpre GBfp GBX) y216_ret_nl s_noexit.
End y.
End NativeWorldImage.
