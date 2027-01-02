(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortCheck. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortCheck.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeZERO12VShortRunnerDefsL NativeDrvJCDefsL NativeDrvUDefsL DrvUL GhostRenL.

Definition short_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortCheck.short_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU.driveU_ok), '(@DrvUL.driveUL_ok));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.goto_chkR), '(@GhostRenL.goto_chkRL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.call_chk), '(@NativeDrvJCDefsL.call_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortRunnerDefs.short_run), '(@NativeZERO12VShortRunnerDefsL.short_runL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.run_stopsU), '(@NativeDrvUDefsL.run_stopsUL))]).
Lemma short_okL_eq : @short_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortCheck.short_ok.
Proof. unfold short_okL.
  try rewrite DrvUL.driveUL_ok_eq.
  try rewrite GhostRenL.goto_chkRL_eq.
  try rewrite NativeDrvJCDefsL.call_chkL_eq.
  try rewrite NativeZERO12VShortRunnerDefsL.short_runL_eq.
  try rewrite NativeDrvUDefsL.run_stopsUL_eq.
  reflexivity. Qed.
