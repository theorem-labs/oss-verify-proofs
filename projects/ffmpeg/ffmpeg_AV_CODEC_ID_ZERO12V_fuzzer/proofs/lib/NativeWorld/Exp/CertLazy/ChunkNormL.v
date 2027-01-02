(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require LpsDecodeCL YP09L YP0eL.

Definition add_chunksL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.add_chunks)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.chunk_inside), '(@YP09L.chunk_insideL))]).
Lemma add_chunksL_eq : @add_chunksL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.add_chunks.
Proof. unfold add_chunksL.
  try rewrite YP09L.chunk_insideL_eq.
  reflexivity. Qed.

Definition hitsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.hits)
  []).
Lemma hitsL_eq : @hitsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.hits.
Proof. reflexivity. Qed.

Definition byte_atL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.byte_at)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.find_chunk), '(@YP09L.find_chunkL))]).
Lemma byte_atL_eq : @byte_atL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.byte_at.
Proof. unfold byte_atL.
  try rewrite YP09L.find_chunkL_eq.
  reflexivity. Qed.

Definition bytes_valL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.bytes_val)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.byte_at), '(@byte_atL))]).
Lemma bytes_valL_eq : @bytes_valL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.bytes_val.
Proof. unfold bytes_valL.
  try rewrite byte_atL_eq.
  reflexivity. Qed.

Definition lit_chunkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.lit_chunk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.bytes_val), '(@bytes_valL))]).
Lemma lit_chunkL_eq : @lit_chunkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.lit_chunk.
Proof. unfold lit_chunkL.
  try rewrite bytes_valL_eq.
  reflexivity. Qed.

Definition split_newL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.split_new)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.lit_chunk), '(@lit_chunkL))]).
Lemma split_newL_eq : @split_newL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.split_new.
Proof. unfold split_newL.
  try rewrite lit_chunkL_eq.
  reflexivity. Qed.

Definition merge_newL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.merge_new)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.find_chunk), '(@YP09L.find_chunkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.lit_chunk), '(@lit_chunkL))]).
Lemma merge_newL_eq : @merge_newL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.merge_new.
Proof. unfold merge_newL.
  try rewrite YP09L.find_chunkL_eq.
  try rewrite lit_chunkL_eq.
  reflexivity. Qed.

Definition new_chunksL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.new_chunks)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.hits), '(@hitsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.split_new), '(@split_newL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.merge_new), '(@merge_newL))]).
Lemma new_chunksL_eq : @new_chunksL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.new_chunks.
Proof. unfold new_chunksL.
  try rewrite hitsL_eq.
  try rewrite split_newL_eq.
  try rewrite merge_newL_eq.
  reflexivity. Qed.

Definition mem_normL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.mem_norm)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.add_chunks), '(@add_chunksL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.new_chunks), '(@new_chunksL))]).
Lemma mem_normL_eq : @mem_normL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.mem_norm.
Proof. unfold mem_normL.
  try rewrite add_chunksL_eq.
  try rewrite new_chunksL_eq.
  reflexivity. Qed.

Definition acc_ofL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.acc_of)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.s_alu2), '(@YP0eL.s_alu2L));
   ('(@LinuxProcessSemantics.Riscv.DecodeC.decode_any), '(@LpsDecodeCL.decode_anyL))]).
Lemma acc_ofL_eq : @acc_ofL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.acc_of.
Proof. unfold acc_ofL.
  try rewrite YP0eL.s_alu2L_eq.
  try rewrite LpsDecodeCL.decode_anyL_eq.
  reflexivity. Qed.

Definition norm_ssL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.norm_ss)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.mem_norm), '(@mem_normL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.acc_of), '(@acc_ofL))]).
Lemma norm_ssL_eq : @norm_ssL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ChunkNorm.norm_ss.
Proof. unfold norm_ssL.
  try rewrite mem_normL_eq.
  try rewrite acc_ofL_eq.
  reflexivity. Qed.
