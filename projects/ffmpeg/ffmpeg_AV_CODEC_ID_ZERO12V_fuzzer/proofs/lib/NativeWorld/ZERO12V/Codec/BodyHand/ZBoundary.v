(* SCRATCH, runtime receipt pending. Exact PostGB interface from zero12v-body/INTERFACE.md with sixth ro_below conjunct at 03:00. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Fpu.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0i YP0m YP0e YP09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtBSnd.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZInv ZRow ZLoop ZSpec ZCld ZFirst.
Open Scope Z_scope.
Section s. Context {fx : FPState}.
Variable segs : list Segment.
Definition PostGB (E : env) (ms : machine_state) : Prop := ZFirst.PostGB segs E ms.
End s.
