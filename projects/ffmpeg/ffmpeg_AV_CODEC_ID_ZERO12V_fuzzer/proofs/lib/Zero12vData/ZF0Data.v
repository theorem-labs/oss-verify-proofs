(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvJCDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
Import ListNotations. Open Scope Z_scope.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require ZeroedEntryFirst ZB00Data ZB01Data ZB02Data.
(* The three heads are the trimmed zeroed-body heads themselves; the entry certificate was generated pinned to them. *)
Definition ZP00 : sstate := ZB00Data.ZBodyP.
Definition ZG00 : list (nat * sv) := ZB00Data.ZBodyG.
Definition ZP01 : sstate := ZB01Data.ZBodyP.
Definition ZG01 : list (nat * sv) := ZB01Data.ZBodyG.
Definition ZP02 : sstate := ZB02Data.ZBodyP.
Definition ZG02 : list (nat * sv) := ZB02Data.ZBodyG.
Definition ZF0 : certC := nth 0 ZeroedEntryFirst.C_FIRST CCLeaf.
