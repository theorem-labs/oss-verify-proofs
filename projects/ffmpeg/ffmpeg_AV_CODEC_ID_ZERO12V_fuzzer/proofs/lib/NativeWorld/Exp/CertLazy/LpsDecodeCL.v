(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for LinuxProcessSemantics.Riscv.DecodeC. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require LinuxProcessSemantics.Riscv.DecodeC.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require LpsDecodeL.

Definition decode_anyL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.DecodeC.decode_any)
  [('(@LinuxProcessSemantics.Riscv.Decode.decode), '(@LpsDecodeL.decodeL))]).
Lemma decode_anyL_eq : @decode_anyL = @LinuxProcessSemantics.Riscv.DecodeC.decode_any.
Proof. unfold decode_anyL.
  try rewrite LpsDecodeL.decodeL_eq.
  reflexivity. Qed.
