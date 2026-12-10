(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require YP09L YP0eL YP0mL.

Definition mk_ren_lL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.mk_ren_l)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma mk_ren_lL_eq : @mk_ren_lL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.mk_ren_l.
Proof. unfold mk_ren_lL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition mk_renL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.mk_ren)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.mk_ren_l), '(@mk_ren_lL))]).
Lemma mk_renL_eq : @mk_renL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.mk_ren.
Proof. unfold mk_renL.
  try rewrite mk_ren_lL_eq.
  reflexivity. Qed.

Definition sv_eqvL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.sv_eqv)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL))]).
Lemma sv_eqvL_eq : @sv_eqvL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.sv_eqv.
Proof. unfold sv_eqvL.
  try rewrite YP0mL.sv_eqbL_eq.
  reflexivity. Qed.

Definition lst_covL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.lst_cov)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.sv_eqv), '(@sv_eqvL))]).
Lemma lst_covL_eq : @lst_covL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.lst_cov.
Proof. unfold lst_covL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite sv_eqvL_eq.
  reflexivity. Qed.

Definition resv_covL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.resv_cov)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.sv_eqv), '(@sv_eqvL))]).
Lemma resv_covL_eq : @resv_covL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.resv_cov.
Proof. unfold resv_covL.
  try rewrite sv_eqvL_eq.
  reflexivity. Qed.

Definition cv_covL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.cv_cov)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.sv_eqv), '(@sv_eqvL))]).
Lemma cv_covL_eq : @cv_covL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.cv_cov.
Proof. unfold cv_covL.
  try rewrite sv_eqvL_eq.
  reflexivity. Qed.

Definition chunk_covL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.chunk_cov)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.cv_cov), '(@cv_covL))]).
Lemma chunk_covL_eq : @chunk_covL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.chunk_cov.
Proof. unfold chunk_covL.
  try rewrite cv_covL_eq.
  reflexivity. Qed.

Definition region_covL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.region_cov)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.chunk_cov), '(@chunk_covL))]).
Lemma region_covL_eq : @region_covL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.region_cov.
Proof. unfold region_covL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite LazyBody.existsbL_eq.
  try rewrite chunk_covL_eq.
  reflexivity. Qed.

Definition mem_covL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.mem_cov)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.region_cov), '(@region_covL))]).
Lemma mem_covL_eq : @mem_covL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.mem_cov.
Proof. unfold mem_covL.
  try rewrite region_covL_eq.
  reflexivity. Qed.

Definition range_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.range_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_range), '(@YP0mL.sv_rangeL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L))]).
Lemma range_okL_eq : @range_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.range_ok.
Proof. unfold range_okL.
  try rewrite YP0mL.sv_rangeL_eq.
  try rewrite YP0eL.decide_cond2L_eq.
  reflexivity. Qed.

Definition atom_covL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.atom_cov)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.range_ok), '(@range_okL))]).
Lemma atom_covL_eq : @atom_covL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.atom_cov.
Proof. unfold atom_covL.
  try rewrite range_okL_eq.
  reflexivity. Qed.

Definition cond_covL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.cond_cov)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L))]).
Lemma cond_covL_eq : @cond_covL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.cond_cov.
Proof. unfold cond_covL.
  try rewrite YP0eL.decide_cond2L_eq.
  reflexivity. Qed.

Definition alias_covL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.alias_cov)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.sv_eqv), '(@sv_eqvL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L))]).
Lemma alias_covL_eq : @alias_covL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.alias_cov.
Proof. unfold alias_covL.
  try rewrite sv_eqvL_eq.
  try rewrite YP0eL.decide_cond2L_eq.
  reflexivity. Qed.

Definition ss_coversL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.ss_covers)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.lst_cov), '(@lst_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.resv_cov), '(@resv_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.regions_wf), '(@YP09L.regions_wfL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.mem_cov), '(@mem_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.atom_cov), '(@atom_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.cond_cov), '(@cond_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.alias_cov), '(@alias_covL))]).
Lemma ss_coversL_eq : @ss_coversL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.ss_covers.
Proof. unfold ss_coversL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite lst_covL_eq.
  try rewrite resv_covL_eq.
  try rewrite YP09L.regions_wfL_eq.
  try rewrite mem_covL_eq.
  try rewrite atom_covL_eq.
  try rewrite cond_covL_eq.
  try rewrite alias_covL_eq.
  reflexivity. Qed.
