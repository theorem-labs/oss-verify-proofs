(* Decoder-neutral engine conventions shared by the library chain and the decode-function walks.
   Split out of Y216Nest (runs/split-neutral/split.py). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBHint ExtBNe.
Import ListNotations.
Open Scope Z_scope.

Definition nsegs := Plain.M.loaded_segments.
Definition rA (i : nat) : nat := (20 + i)%nat.
Definition FL := 200%nat.
(* the FP registers: atoms 100..131 (carried unchanged; y216 executes no FP instruction) *)
Definition frs : list sv := map (fun i => SOff (100 + i) 0) (seq 0 32).
Definition PTR : afact := mkAF 4096 (2 ^ 47) 0.
