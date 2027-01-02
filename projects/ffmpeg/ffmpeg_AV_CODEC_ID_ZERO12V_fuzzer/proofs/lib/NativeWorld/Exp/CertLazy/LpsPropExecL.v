(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for LinuxProcessSemantics.Common.PropExec. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require LinuxProcessSemantics.Common.PropExec.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require LpsRiscvSemanticsL.

Definition seg_romL := ltac2:(sibling '(@LinuxProcessSemantics.Common.PropExec.seg_rom)
  [('(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.memory_read), '(@LpsRiscvSemanticsL.memory_readL))]).
Lemma seg_romL_eq : @seg_romL = @LinuxProcessSemantics.Common.PropExec.seg_rom.
Proof. unfold seg_romL.
  try rewrite LpsRiscvSemanticsL.memory_readL_eq.
  reflexivity. Qed.
