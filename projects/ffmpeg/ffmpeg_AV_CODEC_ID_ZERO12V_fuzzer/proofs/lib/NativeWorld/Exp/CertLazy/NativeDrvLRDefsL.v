(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.
Set Default Proof Mode "Classic".

Definition is_savL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.is_sav)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma is_savL_eq : @is_savL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.is_sav.
Proof. unfold is_savL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition ren_savL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.ren_sav)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.is_sav), '(@is_savL))]).
Lemma ren_savL_eq : @ren_savL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.ren_sav.
Proof. unfold ren_savL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite is_savL_eq.
  reflexivity. Qed.

Definition certLR_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.certLR_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.ren_sav), '(@ren_savL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL))]).
Lemma certLR_okL_eq : @certLR_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.certLR_ok.
Proof. unfold certLR_okL.
  try rewrite ren_savL_eq.
  try rewrite LazyBody.forallbL_eq.
  reflexivity. Qed.
