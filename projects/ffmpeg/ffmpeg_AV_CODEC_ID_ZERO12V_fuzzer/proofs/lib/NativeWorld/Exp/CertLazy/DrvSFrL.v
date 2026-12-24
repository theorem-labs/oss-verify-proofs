(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.DrvSFr. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.DrvSFr.
Set Default Proof Mode "Classic".

Definition bases_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.DrvSFr.bases_lt)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL))]).
Lemma bases_ltL_eq : @bases_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.DrvSFr.bases_lt.
Proof. unfold bases_ltL.
  try rewrite LazyBody.forallbL_eq.
  reflexivity. Qed.
