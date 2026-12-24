(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvJCDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
Import ListNotations. Open Scope Z_scope.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require ZeroedEntryFirst ZB20Data ZB21Data ZB22Data.
(* The three heads are the trimmed zeroed-body heads themselves; the entry certificate was generated pinned to them. *)
Definition ZP20 : sstate := ZB20Data.ZBodyP.
Definition ZG20 : list (nat * sv) := ZB20Data.ZBodyG.
Definition ZP21 : sstate := ZB21Data.ZBodyP.
Definition ZG21 : list (nat * sv) := ZB21Data.ZBodyG.
Definition ZP22 : sstate := ZB22Data.ZBodyP.
Definition ZG22 : list (nat * sv) := ZB22Data.ZBodyG.
Definition ZF2 : certC := nth 2 ZeroedEntryFirst.C_FIRST CCLeaf.
