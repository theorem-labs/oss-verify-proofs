(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.
Set Default Proof Mode "Classic".

Definition in_shapeL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.in_shape)
  []).
Lemma in_shapeL_eq : @in_shapeL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.in_shape.
Proof. reflexivity. Qed.

Definition pickL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.pick)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.in_shape), '(@in_shapeL))]).
Lemma pickL_eq : @pickL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.pick.
Proof. unfold pickL.
  try rewrite in_shapeL_eq.
  reflexivity. Qed.

Definition ext_enterL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.ext_enter)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.pick), '(@pickL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.in_shape), '(@in_shapeL))]).
Lemma ext_enterL_eq : @ext_enterL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.ext_enter.
Proof. unfold ext_enterL.
  try rewrite pickL_eq.
  try rewrite in_shapeL_eq.
  reflexivity. Qed.

Definition ext_enterFL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.ext_enterF)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.ext_enter), '(@ext_enterL))]).
Lemma ext_enterFL_eq : @ext_enterFL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.ext_enterF.
Proof. unfold ext_enterFL.
  try rewrite ext_enterL_eq.
  reflexivity. Qed.

Definition xd_shapeL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.xd_shape)
  []).
Lemma xd_shapeL_eq : @xd_shapeL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.xd_shape.
Proof. reflexivity. Qed.

Definition xd_findL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.xd_find)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.xd_shape), '(@xd_shapeL))]).
Lemma xd_findL_eq : @xd_findL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.xd_find.
Proof. unfold xd_findL.
  try rewrite xd_shapeL_eq.
  reflexivity. Qed.

Definition ext_exitL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.ext_exit)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.xd_find), '(@xd_findL))]).
Lemma ext_exitL_eq : @ext_exitL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.ext_exit.
Proof. unfold ext_exitL.
  try rewrite xd_findL_eq.
  reflexivity. Qed.

Definition ext_posL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.ext_pos)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.pick), '(@pickL))]).
Lemma ext_posL_eq : @ext_posL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.ext_pos.
Proof. unfold ext_posL.
  try rewrite pickL_eq.
  reflexivity. Qed.
