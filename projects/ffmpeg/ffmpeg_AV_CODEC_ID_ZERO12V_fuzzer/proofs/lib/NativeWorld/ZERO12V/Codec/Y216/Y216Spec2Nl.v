(* SPDX-License-Identifier: MIT *)
(* decode_frame's contract [Y216SpecNl.S_y216_decode_nl] with a stronger return post: on the success outcome
   (r = sz) the four got_frame bytes are also writable in the returned heap view h' ([got_wr]).
   [y216_ret_nl] only says *got_frame = 1 there ([h4 h' g 1]); a caller that writes *got_frame again, or hands it to
   a contract asking for writable cells, needs the writability as well.  Same stack area, arguments, footprint,
   precondition and exit post as [S_y216_decode_nl]; [y216_nl2_nl] weakens the new contract back to the old one. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec Y216SpecNl.
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* the four got_frame bytes are writable in the heap view h *)
Definition got_wr (h : hstate) (g : Z) : Prop := forall i, 0 <= i < 4 -> writable_at zsegs (h_mem h) (g + i).

Variables (LOGstk : Z) (LOGpre : hstate -> Z -> Prop).

Section y. Context {rc : RunCeil}.
Variables (GBstk : Z) (GBpre : hstate -> Z * Z -> Prop) (GBfp GBX : Z * Z -> Z -> Prop)
          (GBfail : hstate -> Z * Z -> hstate -> Z -> Prop) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop).

Definition y216_ret_nl2 (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  @y216_ret_nl native_image_ctx rc GBfp GBX GBfail GBok' h a h' r /\
  (let '(c, f, g, p, sz, w, ht, d) := a in r = sz -> got_wr h' g).
Definition S_y216_decode_nl2 : scontract (Z * Z * Z * Z * Z * Z * Z * Z) :=
  SC (80 + Z.max LOGstk GBstk) (fun a => let '(c, f, g, p, _, _, _, _) := a in [c; f; g; p])
     (fun _ a x => let '(c, f, g, p, sz, _, _, d) := a in
        y216_cells c g p x \/ y216_fcells f x \/ d <= x < d + sz \/ GBfp (c, f) x)
     (@y216_pre native_image_ctx LOGpre rc GBpre GBfp GBX) y216_ret_nl2 s_noexit.

(* the new contract only strengthens the return post *)
Lemma y216_nl2_nl : forall (API : AllocAPI B) pc,
  s_holds API S_y216_decode_nl2 pc ->
  s_holds API (@S_y216_decode_nl native_image_ctx LOGstk LOGpre rc GBstk GBpre GBfp GBX GBfail GBok') pc.
Proof.
intros API pc H s a Hp. apply (SR_mono _ _ _ _ (H s a Hp)).
intros c' [s' [(Hc & Hstd & Hscr & h' & Hoff & Hr) | Hx]].
- exists s'. left. exact (conj Hc (conj Hstd (conj Hscr (ex_intro _ h' (conj Hoff (proj1 Hr)))))).
- exists s'. right. exact Hx.
Qed.
End y.
End NativeWorldImage.
