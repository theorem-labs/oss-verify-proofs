(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require SupportYL07L YP09L YP0mL.

Definition ivl_disjointL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.ivl_disjoint)
  []).
Lemma ivl_disjointL_eq : @ivl_disjointL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.ivl_disjoint.
Proof. reflexivity. Qed.

Definition keep_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.keep_check)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.ivl_disjoint), '(@ivl_disjointL))]).
Lemma keep_checkL_eq : @keep_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.keep_check.
Proof. unfold keep_checkL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite LazyBody.existsbL_eq.
  try rewrite ivl_disjointL_eq.
  reflexivity. Qed.

Definition errno_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.errno_check)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.ivl_disjoint), '(@ivl_disjointL))]).
Lemma errno_checkL_eq : @errno_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.errno_check.
Proof. unfold errno_checkL.
  try rewrite LazyBody.existsbL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite ivl_disjointL_eq.
  reflexivity. Qed.

Definition wr_region_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.wr_region_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.sub_ivl), '(@SupportYL07L.sub_ivlL))]).
Lemma wr_region_okL_eq : @wr_region_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.wr_region_ok.
Proof. unfold wr_region_okL.
  try rewrite SupportYL07L.sub_ivlL_eq.
  reflexivity. Qed.

Definition ivl_sub1L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.ivl_sub1)
  []).
Lemma ivl_sub1L_eq : @ivl_sub1L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.ivl_sub1.
Proof. reflexivity. Qed.

Definition ivl_subL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.ivl_sub)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.ivl_sub1), '(@ivl_sub1L))]).
Lemma ivl_subL_eq : @ivl_subL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.ivl_sub.
Proof. unfold ivl_subL.
  try rewrite ivl_sub1L_eq.
  reflexivity. Qed.

Definition drv_keepL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.drv_keep)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.ivl_sub), '(@ivl_subL))]).
Lemma drv_keepL_eq : @drv_keepL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.drv_keep.
Proof. unfold drv_keepL.
  try rewrite ivl_subL_eq.
  reflexivity. Qed.

Definition precall_regionL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.precall_region)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.cut_chunks), '(@SupportYL07L.cut_chunksL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.keep_chunks_ivl), '(@SupportYL07L.keep_chunks_ivlL))]).
Lemma precall_regionL_eq : @precall_regionL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.precall_region.
Proof. unfold precall_regionL.
  try rewrite SupportYL07L.cut_chunksL_eq.
  try rewrite SupportYL07L.keep_chunks_ivlL_eq.
  reflexivity. Qed.

Definition precallL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.precall)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.precall_region), '(@precall_regionL))]).
Lemma precallL_eq : @precallL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.precall.
Proof. unfold precallL.
  try rewrite precall_regionL_eq.
  reflexivity. Qed.

Definition in_rangeL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.in_range)
  []).
Lemma in_rangeL_eq : @in_rangeL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.in_range.
Proof. reflexivity. Qed.

Definition abs_region_indexL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.abs_region_index)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.in_range), '(@in_rangeL))]).
Lemma abs_region_indexL_eq : @abs_region_indexL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.abs_region_index.
Proof. unfold abs_region_indexL.
  try rewrite in_rangeL_eq.
  reflexivity. Qed.

Definition add_chunk_atL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.add_chunk_at)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.chunk_inside), '(@YP09L.chunk_insideL))]).
Lemma add_chunk_atL_eq : @add_chunk_atL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.add_chunk_at.
Proof. unfold add_chunk_atL.
  try rewrite YP09L.chunk_insideL_eq.
  reflexivity. Qed.

Definition add_staticsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.add_statics)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.add_chunk_at), '(@add_chunk_atL))]).
Lemma add_staticsL_eq : @add_staticsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.add_statics.
Proof. unfold add_staticsL.
  try rewrite add_chunk_atL_eq.
  reflexivity. Qed.

Definition drv_add_staticsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.drv_add_statics)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.abs_region_index), '(@abs_region_indexL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.add_statics), '(@add_staticsL))]).
Lemma drv_add_staticsL_eq : @drv_add_staticsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.drv_add_statics.
Proof. unfold drv_add_staticsL.
  try rewrite abs_region_indexL_eq.
  try rewrite add_staticsL_eq.
  reflexivity. Qed.

Definition block_sep_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.block_sep_check)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma block_sep_checkL_eq : @block_sep_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.block_sep_check.
Proof. unfold block_sep_checkL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition call_pre_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.call_pre_check)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL));
   ('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma call_pre_checkL_eq : @call_pre_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.call_pre_check.
Proof. unfold call_pre_checkL.
  try rewrite YP0mL.sv_eqbL_eq.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.
