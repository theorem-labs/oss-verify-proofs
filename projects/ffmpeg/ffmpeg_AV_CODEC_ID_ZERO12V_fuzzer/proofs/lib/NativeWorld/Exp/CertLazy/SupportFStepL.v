(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require LpsDecodeCL YP09L YP0eL YP0lL YP0mL.

Definition s_f1L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.s_f1)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop1_denot), '(@YP0mL.fpop1_denotL))]).
Lemma s_f1L_eq : @s_f1L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.s_f1.
Proof. unfold s_f1L.
  try rewrite YP0mL.fpop1_denotL_eq.
  reflexivity. Qed.

Definition s_f2L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.s_f2)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop2_denot), '(@YP0mL.fpop2_denotL))]).
Lemma s_f2L_eq : @s_f2L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.s_f2.
Proof. unfold s_f2L.
  try rewrite YP0mL.fpop2_denotL_eq.
  reflexivity. Qed.

Definition s_f3L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.s_f3)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop3_denot), '(@YP0mL.fpop3_denotL))]).
Lemma s_f3L_eq : @s_f3L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.s_f3.
Proof. unfold s_f3L.
  try rewrite YP0mL.fpop3_denotL_eq.
  reflexivity. Qed.

Definition fp_execL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.fp_exec)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.s_alu2), '(@YP0eL.s_alu2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.sload), '(@YP09L.sloadL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.s_f1), '(@s_f1L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.sstore), '(@YP09L.sstoreL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.s_f2), '(@s_f2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.s_f3), '(@s_f3L))]).
Lemma fp_execL_eq : @fp_execL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.fp_exec.
Proof. unfold fp_execL.
  try rewrite YP0eL.s_alu2L_eq.
  try rewrite YP09L.sloadL_eq.
  try rewrite s_f1L_eq.
  try rewrite YP09L.sstoreL_eq.
  try rewrite s_f2L_eq.
  try rewrite s_f3L_eq.
  reflexivity. Qed.

Definition sym_stepFL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.sym_stepF)
  [('(@LinuxProcessSemantics.Riscv.DecodeC.decode_any), '(@LpsDecodeCL.decode_anyL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.fp_exec), '(@fp_execL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0l.sym_step), '(@YP0lL.sym_stepL))]).
Lemma sym_stepFL_eq : @sym_stepFL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.FStep.sym_stepF.
Proof. unfold sym_stepFL.
  try rewrite LpsDecodeCL.decode_anyL_eq.
  try rewrite fp_execL_eq.
  try rewrite YP0lL.sym_stepL_eq.
  reflexivity. Qed.
