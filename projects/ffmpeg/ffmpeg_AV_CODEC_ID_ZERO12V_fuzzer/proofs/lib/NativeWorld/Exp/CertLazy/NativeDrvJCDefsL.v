(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeDrvLRDefsL.

Definition req_okbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.req_okb)
  []).
Lemma req_okbL_eq : @req_okbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.req_okb.
Proof. reflexivity. Qed.

Definition out_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.out_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.req_okb), '(@req_okbL))]).
Lemma out_okL_eq : @out_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.out_ok.
Proof. unfold out_okL.
  try rewrite req_okbL_eq.
  reflexivity. Qed.

Definition call_chkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.call_chk)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.out_ok), '(@out_okL))]).
Lemma call_chkL_eq : @call_chkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.call_chk.
Proof. unfold call_chkL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite out_okL_eq.
  reflexivity. Qed.

Definition certLRC_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.certLRC_ok)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.ren_sav), '(@NativeDrvLRDefsL.ren_savL))]).
Lemma certLRC_okL_eq : @certLRC_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.certLRC_ok.
Proof. unfold certLRC_okL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite NativeDrvLRDefsL.ren_savL_eq.
  reflexivity. Qed.
