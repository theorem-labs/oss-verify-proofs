(* Experiment 9: call_site_k, the call-site lemma with the callee's ABI precondition taken at the call state.
   Exp8.CallSite.call_site derives that precondition from the caller's entry and requires the caller to have
   written only its own frame so far; fuzz_get_buffer2 writes the alloc_pixels global between its calls, so its
   later calls use this form (call_site is the special case).  Generic in the callee. *)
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
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.

Theorem call_site_k {Args} (S : scontract Args) (pc : Z) (a : Args) (Q : config -> Prop) :
  forall (fx : FPState) L A md (regs1 : bvmap 5 word) (mem1 : word -> option byte),
  s_holds API S pc ->
  call_pre_k B MR (sc_stk S) L A regs1 mem1 md -> frm_zero (@fp_csr fx) -> arg_regs regs1 (sc_a S a) ->
  (forall h h' x, ~ sc_exit S h a h' x) ->
  sc_pre S (HS L A mem1 md) a ->
  (forall x, sc_fp S (HS L A mem1 md) a x -> ~ scratch_k B (sc_stk S) regs1 x) ->
  (forall (fx2 : FPState) L2 A2 (regs2 : bvmap 5 word) (mem2 : word -> option byte) md2 (h' : hstate),
     frm_zero (@fp_csr fx2) -> (forall r, reg_get (@fp_regs fx2) r = reg_get (@fp_regs fx) r) ->
     (forall r, callee_saved r -> getr regs2 (Z_to_bv 5 r) = getr regs1 (Z_to_bv 5 r)) ->
     MR L2 A2 mem2 md2 ->
     (forall x, scratch_k B (sc_stk S) regs1 x -> writable_at zsegs mem2 x) ->
     h_L h' = L2 -> h_A h' = A2 -> h_md h' = md2 ->
     (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B (sc_stk S) regs1 x ->
        mbyte zsegs (h_mem h') x = mbyte zsegs mem2 x /\ (writable_at zsegs (h_mem h') x <-> writable_at zsegs mem2 x)) ->
     sc_ret S (HS L A mem1 md) a h' (bv_unsigned (getr regs2 10)) ->
     SR zsegs (mkCfg (@mkst fx2 regs2 (getr regs1 1) mem2 (seg_rom zsegs)) md2) Q) ->
  SR zsegs (mkCfg (@mkst fx regs1 (Z_to_bv 64 pc) mem1 (seg_rom zsegs)) md) Q.
Proof.
intros fx L A md regs1 mem1 GS Hcp Hfrm Harg Hnx Hpre Hfp K.
set (s1 := FS fx L A regs1 mem1 md).
assert (Hpre1 : fc_pre (to_fc API S) s1 a)
  by (split; [split; [exact Hfrm | split; [exact Harg | exact Hcp]] | split; [exact Hfp | exact Hpre]]).
change (mkCfg (@mkst fx regs1 (Z_to_bv 64 pc) mem1 (seg_rom zsegs)) md) with (f_entry pc s1).
eapply SR_bind; [exact (GS s1 a Hpre1)|].
intros c' (s2 & [(-> & (Hstd & Hscr & (h' & Hoff & Hr))) | (xpc & _ & _ & (h' & _ & Hex))]); [|destruct (Hnx _ _ _ Hex)].
destruct s2 as [fx2 L2 A2 regs2 mem2 md2]. destruct Hstd as ((Hfrm2 & Hfx2) & Hpres2 & HMR2).
destruct Hoff as (OL & OA & Omd & Om).
exact (K fx2 L2 A2 regs2 mem2 md2 h' Hfrm2 Hfx2 Hpres2 HMR2 Hscr OL OA Omd Om Hr).
Qed.
End c.
End NativeWorldImage.
