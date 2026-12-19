(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvJCDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
Import ListNotations. Open Scope Z_scope.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require ZeroedEntryFirst ZB30Data ZB31Data ZB32Data.
(* The three heads are the trimmed zeroed-body heads themselves; the entry certificate was generated pinned to them. *)
Definition ZP30 : sstate := ZB30Data.ZBodyP.
Definition ZG30 : list (nat * sv) := ZB30Data.ZBodyG.
Definition ZP31 : sstate := ZB31Data.ZBodyP.
Definition ZG31 : list (nat * sv) := ZB31Data.ZBodyG.
Definition ZP32 : sstate := ZB32Data.ZBodyP.
Definition ZG32 : list (nat * sv) := ZB32Data.ZBodyG.
Definition ZF3 : certC := nth 3 ZeroedEntryFirst.C_FIRST CCLeaf.
