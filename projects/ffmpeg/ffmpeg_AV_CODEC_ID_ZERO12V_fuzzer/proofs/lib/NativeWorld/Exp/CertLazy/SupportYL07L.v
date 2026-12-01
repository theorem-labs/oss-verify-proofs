(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require YP09L YP0mL.

Definition sub_ivlL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.sub_ivl)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma sub_ivlL_eq : @sub_ivlL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.sub_ivl.
Proof. unfold sub_ivlL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition clip_chunkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.clip_chunk)
  []).
Lemma clip_chunkL_eq : @clip_chunkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.clip_chunk.
Proof. reflexivity. Qed.

Definition cut_chunkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.cut_chunk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.clip_chunk), '(@clip_chunkL))]).
Lemma cut_chunkL_eq : @cut_chunkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.cut_chunk.
Proof. unfold cut_chunkL.
  try rewrite clip_chunkL_eq.
  reflexivity. Qed.

Definition cut_chunksL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.cut_chunks)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.cut_chunk), '(@cut_chunkL))]).
Lemma cut_chunksL_eq : @cut_chunksL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.cut_chunks.
Proof. unfold cut_chunksL.
  try rewrite cut_chunkL_eq.
  reflexivity. Qed.

Definition clip_chunksL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.clip_chunks)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.clip_chunk), '(@clip_chunkL))]).
Lemma clip_chunksL_eq : @clip_chunksL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.clip_chunks.
Proof. unfold clip_chunksL.
  try rewrite clip_chunkL_eq.
  reflexivity. Qed.

Definition keep_chunks_ivlL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.keep_chunks_ivl)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.clip_chunks), '(@clip_chunksL))]).
Lemma keep_chunks_ivlL_eq : @keep_chunks_ivlL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.keep_chunks_ivl.
Proof. unfold keep_chunks_ivlL.
  try rewrite clip_chunksL_eq.
  reflexivity. Qed.

Definition carveL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.carve)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.clip_chunks), '(@clip_chunksL))]).
Lemma carveL_eq : @carveL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.carve.
Proof. unfold carveL.
  try rewrite clip_chunksL_eq.
  reflexivity. Qed.

Definition img_litL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.img_lit)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.img_byte), '(@YP09L.img_byteL))]).
Lemma img_litL_eq : @img_litL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.img_lit.
Proof. unfold img_litL.
  try rewrite YP09L.img_byteL_eq.
  reflexivity. Qed.

Definition subchunk_ofL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.subchunk_of)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.img_lit), '(@img_litL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL))]).
Lemma subchunk_ofL_eq : @subchunk_ofL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.subchunk_of.
Proof. unfold subchunk_ofL.
  try rewrite img_litL_eq.
  try rewrite YP0mL.sv_eqbL_eq.
  reflexivity. Qed.

Definition derived_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.derived_ok)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.chunk_inside), '(@YP09L.chunk_insideL));
   ('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.subchunk_of), '(@subchunk_ofL))]).
Lemma derived_okL_eq : @derived_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.derived_ok.
Proof. unfold derived_okL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite YP09L.chunk_insideL_eq.
  try rewrite LazyBody.existsbL_eq.
  try rewrite subchunk_ofL_eq.
  reflexivity. Qed.

Definition parents_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.parents_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.derived_ok), '(@derived_okL))]).
Lemma parents_okL_eq : @parents_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.parents_ok.
Proof. unfold parents_okL.
  try rewrite derived_okL_eq.
  reflexivity. Qed.

Definition dpair_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.dpair_ok)
  []).
Lemma dpair_okL_eq : @dpair_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.dpair_ok.
Proof. reflexivity. Qed.

Definition dpairwise_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.dpairwise_ok)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.dpair_ok), '(@dpair_okL))]).
Lemma dpairwise_okL_eq : @dpairwise_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.dpairwise_ok.
Proof. unfold dpairwise_okL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite dpair_okL_eq.
  reflexivity. Qed.

Definition relayout_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.relayout_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.parents_ok), '(@parents_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.dpairwise_ok), '(@dpairwise_okL))]).
Lemma relayout_okL_eq : @relayout_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.relayout_ok.
Proof. unfold relayout_okL.
  try rewrite parents_okL_eq.
  try rewrite dpairwise_okL_eq.
  reflexivity. Qed.

Definition scratch_homeL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.scratch_home)
  []).
Lemma scratch_homeL_eq : @scratch_homeL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.scratch_home.
Proof. reflexivity. Qed.

Definition chunk_outL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.chunk_out)
  []).
Lemma chunk_outL_eq : @chunk_outL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.chunk_out.
Proof. reflexivity. Qed.

Definition region_call_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.region_call_ok)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.sub_ivl), '(@sub_ivlL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.chunk_out), '(@chunk_outL))]).
Lemma region_call_okL_eq : @region_call_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.region_call_ok.
Proof. unfold region_call_okL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite sub_ivlL_eq.
  try rewrite chunk_outL_eq.
  reflexivity. Qed.

Definition call_frame_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.call_frame_check)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.scratch_home), '(@scratch_homeL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.region_call_ok), '(@region_call_okL))]).
Lemma call_frame_checkL_eq : @call_frame_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.call_frame_check.
Proof. unfold call_frame_checkL.
  try rewrite LazyBody.existsbL_eq.
  try rewrite scratch_homeL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite region_call_okL_eq.
  reflexivity. Qed.
