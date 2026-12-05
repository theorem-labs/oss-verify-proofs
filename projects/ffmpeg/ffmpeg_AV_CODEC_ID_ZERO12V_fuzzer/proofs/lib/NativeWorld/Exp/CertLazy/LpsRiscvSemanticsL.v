(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.
Set Default Proof Mode "Classic".

Definition find_segmentL := ltac2:(sibling '(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.find_segment)
  []).
Lemma find_segmentL_eq : @find_segmentL = @LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.find_segment.
Proof. reflexivity. Qed.

Definition hex_nybbleL := ltac2:(sibling '(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.hex_nybble)
  []).
Lemma hex_nybbleL_eq : @hex_nybbleL = @LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.hex_nybble.
Proof. reflexivity. Qed.

Definition hex_byte_atL := ltac2:(sibling '(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.hex_byte_at)
  [('(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.hex_nybble), '(@hex_nybbleL))]).
Lemma hex_byte_atL_eq : @hex_byte_atL = @LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.hex_byte_at.
Proof. unfold hex_byte_atL.
  try rewrite hex_nybbleL_eq.
  reflexivity. Qed.

Definition segment_byte_atL := ltac2:(sibling '(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.segment_byte_at)
  [('(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.hex_byte_at), '(@hex_byte_atL))]).
Lemma segment_byte_atL_eq : @segment_byte_atL = @LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.segment_byte_at.
Proof. unfold segment_byte_atL.
  try rewrite hex_byte_atL_eq.
  reflexivity. Qed.

Definition segment_read_bytesL := ltac2:(sibling '(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.segment_read_bytes)
  [('(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.segment_byte_at), '(@segment_byte_atL))]).
Lemma segment_read_bytesL_eq : @segment_read_bytesL = @LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.segment_read_bytes.
Proof. unfold segment_read_bytesL.
  try rewrite segment_byte_atL_eq.
  reflexivity. Qed.

Definition memory_readL := ltac2:(sibling '(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.memory_read)
  [('(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.find_segment), '(@find_segmentL));
   ('(@LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.segment_read_bytes), '(@segment_read_bytesL))]).
Lemma memory_readL_eq : @memory_readL = @LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.memory_read.
Proof. unfold memory_readL.
  try rewrite find_segmentL_eq.
  try rewrite segment_read_bytesL_eq.
  reflexivity. Qed.
