(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeDecCanonL NativeLinkLibL NativeSiteAllocL.

Definition guard_condsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.guard_conds)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL))]).
Lemma guard_condsL_eq : @guard_condsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.guard_conds.
Proof. unfold guard_condsL.
  try rewrite NativeLinkLibL.cval_atL_eq.
  reflexivity. Qed.

Definition guardApL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.guardAp)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_chk), '(@NativeDecCanonL.dimg_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.guard_conds), '(@guard_condsL))]).
Lemma guardApL_eq : @guardApL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.guardAp.
Proof. unfold guardApL.
  try rewrite NativeDecCanonL.dimg_chkL_eq.
  try rewrite guard_condsL_eq.
  reflexivity. Qed.

Definition DEC_CANON_GpL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.DEC_CANON_Gp)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.CR_clean), '(@NativeDecCanonL.CR_cleanL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.CR_buf), '(@NativeDecCanonL.CR_bufL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteAlloc.arule), '(@NativeSiteAllocL.aruleL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.guardAp), '(@guardApL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_hugeK), '(@NativeDecCanonL.NC_hugeKL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.NC_tokK), '(@NativeDecCanonL.NC_tokKL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.wchk2), '(@NativeDecCanonL.wchk2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cdec_chk), '(@NativeDecCanonL.cdec_chkL))]).
Lemma DEC_CANON_GpL_eq : @DEC_CANON_GpL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.DEC_CANON_Gp.
Proof. unfold DEC_CANON_GpL.
  try rewrite NativeDecCanonL.CR_cleanL_eq.
  try rewrite NativeDecCanonL.CR_bufL_eq.
  try rewrite NativeSiteAllocL.aruleL_eq.
  try rewrite guardApL_eq.
  try rewrite NativeDecCanonL.NC_hugeKL_eq.
  try rewrite NativeDecCanonL.NC_tokKL_eq.
  try rewrite NativeDecCanonL.wchk2L_eq.
  try rewrite NativeDecCanonL.cdec_chkL_eq.
  reflexivity. Qed.
