From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
(* Rea port: copied from omx-clap-core/fuzz_state/proofs/lib/Reusable/Q/YV00.v for ANULL, module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YP0n YM06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaW0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
Import ListNotations.
Open Scope Z_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Record arr_ok (E : env) (r : rcase) (mem0 : word -> option byte) (regs4 : bvmap 5 word) (mem4 : word -> option byte) : Prop := ARR {
ar_ra : getr regs4 1 = Z_to_bv 64 RA_MALLOC;
ar_sp : getr regs4 2 = sv_denot E (SOff aSP (-64));
ar_s0 : getr regs4 8 = sv_denot E (SOff aN 0);
ar_s1 : getr regs4 9 = sv_denot E (SOff aP 0);
ar_a0 : getr regs4 10 = sv_denot E (SOff aN 0);
ar_s2 : getr regs4 18 = sv_denot E (ENDR r);
ar_keep : forall i, In i [3; 4; 23; 24; 25; 26; 27]%nat -> getr regs4 (nat_to_reg i) = sv_denot E (SOff i 0);
ar_frame : Forall (chunk_ok src0segs E mem4 (base_val E (Some aSP))) frame_chunks;
ar_stk : forall o, -8256 <= o < 0 -> writable_at src0segs mem4 (base_val E (Some aSP) + o);
ar_err : forall o, -164 <= o < -160 -> writable_at src0segs mem4 (base_val E (Some aTP) + o);
ar_raw : forall x, ~ in_wrange E (entry_mem r) (bv_unsigned x) -> mem4 x = mem0 x }.
Definition arrives (E : env) (r : rcase) (mem0 : word -> option byte) (md : Model) (c : config) : Prop :=
exists regs4 mem4, c = mkCfg (mkst regs4 (Z_to_bv 64 src0_A_libc_malloc_impl) mem4 (seg_rom src0segs)) md /\
arr_ok E r mem0 regs4 mem4.
End a.

End NativeWorldImage.
