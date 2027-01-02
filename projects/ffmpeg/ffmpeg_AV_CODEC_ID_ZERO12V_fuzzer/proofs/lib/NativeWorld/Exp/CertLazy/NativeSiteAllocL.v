(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeDrv6S1L NativeSiteZeroL YP06L.

Definition acheckL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.acheck)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.zcheck), '(@NativeSiteZeroL.zcheckL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.regs_atoms_lt), '(@YP06L.regs_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.zstate), '(@NativeSiteZeroL.zstateL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S1.gs_atoms_lt), '(@NativeDrv6S1L.gs_atoms_ltL))]).
Lemma acheckL_eq : @acheckL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.acheck.
Proof. unfold acheckL.
  try rewrite NativeSiteZeroL.zcheckL_eq.
  try rewrite YP06L.regs_atoms_ltL_eq.
  try rewrite NativeSiteZeroL.zstateL_eq.
  try rewrite NativeDrv6S1L.gs_atoms_ltL_eq.
  reflexivity. Qed.

Definition arstateL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.arstate)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.zstate), '(@NativeSiteZeroL.zstateL))]).
Lemma arstateL_eq : @arstateL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.arstate.
Proof. unfold arstateL.
  try rewrite NativeSiteZeroL.zstateL_eq.
  reflexivity. Qed.

Definition aruleL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.arule)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.acheck), '(@acheckL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.arstate), '(@arstateL))]).
Lemma aruleL_eq : @aruleL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.arule.
Proof. unfold aruleL.
  try rewrite acheckL_eq.
  try rewrite arstateL_eq.
  reflexivity. Qed.
