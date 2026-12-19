(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortRunnerDefs. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortRunnerDefs.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeDrvDefsL.

Definition runSL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortRunnerDefs.runS)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.anch_eqb), '(@NativeDrvDefsL.anch_eqbL))]).
Lemma runSL_eq : @runSL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortRunnerDefs.runS.
Proof. unfold runSL.
  try rewrite NativeDrvDefsL.anch_eqbL_eq.
  reflexivity. Qed.

Definition short_runL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortRunnerDefs.short_run)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortRunnerDefs.runS), '(@runSL))]).
Lemma short_runL_eq : @short_runL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortRunnerDefs.short_run.
Proof. unfold short_runL.
  try rewrite runSL_eq.
  reflexivity. Qed.
