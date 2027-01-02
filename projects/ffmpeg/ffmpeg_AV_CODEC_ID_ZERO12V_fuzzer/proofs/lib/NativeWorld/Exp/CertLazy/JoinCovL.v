(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require LoopCovL YP09L.

Definition chunk_cov3L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.chunk_cov3)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.sv_eqv), '(@LoopCovL.sv_eqvL))]).
Lemma chunk_cov3L_eq : @chunk_cov3L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.chunk_cov3.
Proof. unfold chunk_cov3L.
  try rewrite LoopCovL.sv_eqvL_eq.
  reflexivity. Qed.

Definition ex_cov3L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.ex_cov3)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.chunk_cov3), '(@chunk_cov3L))]).
Lemma ex_cov3L_eq : @ex_cov3L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.ex_cov3.
Proof. unfold ex_cov3L.
  try rewrite chunk_cov3L_eq.
  reflexivity. Qed.

Definition region_cov3L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.region_cov3)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.ex_cov3), '(@ex_cov3L))]).
Lemma region_cov3L_eq : @region_cov3L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.region_cov3.
Proof. unfold region_cov3L.
  try rewrite LazyBody.forallbL_eq.
  try rewrite ex_cov3L_eq.
  reflexivity. Qed.

Definition mem_cov3L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.mem_cov3)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.region_cov3), '(@region_cov3L))]).
Lemma mem_cov3L_eq : @mem_cov3L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.mem_cov3.
Proof. unfold mem_cov3L.
  try rewrite region_cov3L_eq.
  reflexivity. Qed.

Definition ss_covers3L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.ss_covers3)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.lst_cov), '(@LoopCovL.lst_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.resv_cov), '(@LoopCovL.resv_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.regions_wf), '(@YP09L.regions_wfL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.mem_cov3), '(@mem_cov3L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.atom_cov), '(@LoopCovL.atom_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.cond_cov), '(@LoopCovL.cond_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.alias_cov), '(@LoopCovL.alias_covL))]).
Lemma ss_covers3L_eq : @ss_covers3L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.ss_covers3.
Proof. unfold ss_covers3L.
  try rewrite LazyBody.forallbL_eq.
  try rewrite LoopCovL.lst_covL_eq.
  try rewrite LoopCovL.resv_covL_eq.
  try rewrite YP09L.regions_wfL_eq.
  try rewrite mem_cov3L_eq.
  try rewrite LoopCovL.atom_covL_eq.
  try rewrite LoopCovL.cond_covL_eq.
  try rewrite LoopCovL.alias_covL_eq.
  reflexivity. Qed.
