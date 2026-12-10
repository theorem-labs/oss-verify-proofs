(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.
Set Default Proof Mode "Classic".

Definition anch_subL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma anch_subL_eq : @anch_subL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub.
Proof. unfold anch_subL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.
