(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeDrv6DefsL NativeDrvDefsL NativeSiteZeroL SupportYL07L.

Definition in_gsbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree.in_gsb)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma in_gsbL_eq : @in_gsbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree.in_gsb.
Proof. unfold in_gsbL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition fcheckL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree.fcheck)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.zcheck), '(@NativeSiteZeroL.zcheckL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree.in_gsb), '(@in_gsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.call_frame_check), '(@SupportYL07L.call_frame_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.z_l1), '(@NativeSiteZeroL.z_l1L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.gbL), '(@NativeDrv6DefsL.gbLL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@NativeDrvDefsL.DKEEPL))]).
Lemma fcheckL_eq : @fcheckL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree.fcheck.
Proof. unfold fcheckL.
  try rewrite NativeSiteZeroL.zcheckL_eq.
  try rewrite in_gsbL_eq.
  try rewrite SupportYL07L.call_frame_checkL_eq.
  try rewrite NativeSiteZeroL.z_l1L_eq.
  try rewrite NativeDrv6DefsL.gbLL_eq.
  try rewrite NativeDrvDefsL.DKEEPL_eq.
  reflexivity. Qed.

Definition fruleL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree.frule)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree.fcheck), '(@fcheckL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.zstate), '(@NativeSiteZeroL.zstateL))]).
Lemma fruleL_eq : @fruleL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree.frule.
Proof. unfold fruleL.
  try rewrite fcheckL_eq.
  try rewrite NativeSiteZeroL.zstateL_eq.
  reflexivity. Qed.
