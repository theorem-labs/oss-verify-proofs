(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvJCDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
Import ListNotations. Open Scope Z_scope.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require ZeroedEntryFirst ZB10Data ZB11Data ZB12Data.
(* The three heads are the trimmed zeroed-body heads themselves; the entry certificate was generated pinned to them. *)
Definition ZP10 : sstate := ZB10Data.ZBodyP.
Definition ZG10 : list (nat * sv) := ZB10Data.ZBodyG.
Definition ZP11 : sstate := ZB11Data.ZBodyP.
Definition ZG11 : list (nat * sv) := ZB11Data.ZBodyG.
Definition ZP12 : sstate := ZB12Data.ZBodyP.
Definition ZG12 : list (nat * sv) := ZB12Data.ZBodyG.
Definition ZF1 : certC := nth 1 ZeroedEntryFirst.C_FIRST CCLeaf.
