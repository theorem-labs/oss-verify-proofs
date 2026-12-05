(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopX LoopCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvJCDefs.
Import ListNotations. Open Scope Z_scope.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require Import ZeroedLoopCertificate.
Definition CZeroedInlineBody : certC :=
ZeroedLoopCertificate.cg_bundle_walk_0 ZeroedLoopCertificate.CgCase11.
Definition ZBodyP : sstate :=
ZeroedLoopCertificate.cg_bundle_walk_1 ZeroedLoopCertificate.CgCase11.
Definition ZBodyK : nat :=
ZeroedLoopCertificate.cg_bundle_walk_2 ZeroedLoopCertificate.CgCase11.
Definition ZBodyG : list (nat * sv) :=
ZeroedLoopCertificate.cg_bundle_walk_3 ZeroedLoopCertificate.CgCase11.
