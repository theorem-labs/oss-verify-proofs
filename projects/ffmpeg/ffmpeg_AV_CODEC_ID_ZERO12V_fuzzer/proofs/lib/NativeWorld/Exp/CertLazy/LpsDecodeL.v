(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for LinuxProcessSemantics.Riscv.Decode. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require LinuxProcessSemantics.Riscv.Decode.
Set Default Proof Mode "Classic".

Definition decodeL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Decode.decode)
  []).
Lemma decodeL_eq : @decodeL = @LinuxProcessSemantics.Riscv.Decode.decode.
Proof. reflexivity. Qed.
