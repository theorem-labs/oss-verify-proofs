(* SPDX-License-Identifier: MIT *)
(* Rule 8 lean interface (runs/zero12v-split, B155; SCRATCH world): the short-runner walk boolean short_ok.
   Text moved verbatim from ZERO12VShortPiece.v, which now Require Export this module, so every name is the same constant.
   No proof module, no rule-table soundness, no decode-function proof, no composition in its closure. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvUDefs DrvJ2Defs DrvJ2LDefs DrvJCDefs DrvJCGDefs DrvLRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel Require Import ZERO12VShortRunnerDefs.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Definition short_ok {fx : FPState} (lin : bool) (leaf_chk : nat -> list (nat * sv) -> sstate -> bool) (thr thrc N : Z)
  (xs : list Z) (d : nat) (rules : list (list srule2)) (Mg : nat) (ts : list targetU) (c : certC) (ss0 : sstate) (k : nat)
  (gs : list (nat * sv)) : bool :=
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU.driveU_ok (run_stopsU lin) (short_run (run_stopsU lin)) leaf_chk thr thrc N xs d
    (call_chk rules N Mg) (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.goto_chkR d) ts c ss0 k gs.
End NativeWorldImage.
