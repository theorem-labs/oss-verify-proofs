(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.
Set Default Proof Mode "Classic".

Definition sv_atoms_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.sv_atoms_lt)
  []).
Lemma sv_atoms_ltL_eq : @sv_atoms_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.sv_atoms_lt.
Proof. reflexivity. Qed.

Definition regs_atoms_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.regs_atoms_lt)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.sv_atoms_lt), '(@sv_atoms_ltL))]).
Lemma regs_atoms_ltL_eq : @regs_atoms_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.regs_atoms_lt.
Proof. unfold regs_atoms_ltL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite sv_atoms_ltL_eq.
  reflexivity. Qed.

Definition cval_atoms_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.cval_atoms_lt)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.sv_atoms_lt), '(@sv_atoms_ltL))]).
Lemma cval_atoms_ltL_eq : @cval_atoms_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.cval_atoms_lt.
Proof. unfold cval_atoms_ltL.
  try rewrite sv_atoms_ltL_eq.
  reflexivity. Qed.

Definition region_atoms_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.region_atoms_lt)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.cval_atoms_lt), '(@cval_atoms_ltL))]).
Lemma region_atoms_ltL_eq : @region_atoms_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.region_atoms_lt.
Proof. unfold region_atoms_ltL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite cval_atoms_ltL_eq.
  reflexivity. Qed.

Definition mem_atoms_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.mem_atoms_lt)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.region_atoms_lt), '(@region_atoms_ltL))]).
Lemma mem_atoms_ltL_eq : @mem_atoms_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.mem_atoms_lt.
Proof. unfold mem_atoms_ltL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite region_atoms_ltL_eq.
  reflexivity. Qed.

Definition cond_atoms_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.cond_atoms_lt)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.sv_atoms_lt), '(@sv_atoms_ltL))]).
Lemma cond_atoms_ltL_eq : @cond_atoms_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.cond_atoms_lt.
Proof. unfold cond_atoms_ltL.
  try rewrite sv_atoms_ltL_eq.
  reflexivity. Qed.

Definition facts_atoms_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.facts_atoms_lt)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.cond_atoms_lt), '(@cond_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.sv_atoms_lt), '(@sv_atoms_ltL))]).
Lemma facts_atoms_ltL_eq : @facts_atoms_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.facts_atoms_lt.
Proof. unfold facts_atoms_ltL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite cond_atoms_ltL_eq.
  try rewrite sv_atoms_ltL_eq.
  reflexivity. Qed.

Definition ss_atoms_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.ss_atoms_lt)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.regs_atoms_lt), '(@regs_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.mem_atoms_lt), '(@mem_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.facts_atoms_lt), '(@facts_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.sv_atoms_lt), '(@sv_atoms_ltL))]).
Lemma ss_atoms_ltL_eq : @ss_atoms_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.ss_atoms_lt.
Proof. unfold ss_atoms_ltL.
  try rewrite regs_atoms_ltL_eq.
  try rewrite mem_atoms_ltL_eq.
  try rewrite facts_atoms_ltL_eq.
  try rewrite sv_atoms_ltL_eq.
  reflexivity. Qed.

Definition ss_atoms_ltFL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.ss_atoms_ltF)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.ss_atoms_lt), '(@ss_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.regs_atoms_lt), '(@regs_atoms_ltL))]).
Lemma ss_atoms_ltFL_eq : @ss_atoms_ltFL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.ss_atoms_ltF.
Proof. unfold ss_atoms_ltFL.
  try rewrite ss_atoms_ltL_eq.
  try rewrite regs_atoms_ltL_eq.
  reflexivity. Qed.
