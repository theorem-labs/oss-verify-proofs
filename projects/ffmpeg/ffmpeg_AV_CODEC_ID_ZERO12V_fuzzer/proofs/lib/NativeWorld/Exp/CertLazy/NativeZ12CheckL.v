(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeDecCanonL NativeDecCanonLibUL NativeDecCanonXL.

Definition p_z12L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.p_z12)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_ok), '(@NativeDecCanonL.dimg_okL))]).
Lemma p_z12L_eq : @p_z12L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.p_z12.
Proof. unfold p_z12L.
  try rewrite NativeDecCanonL.dimg_okL_eq.
  reflexivity. Qed.

Definition x_zL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.x_z)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.cdec_chk), '(@NativeDecCanonL.cdec_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.p_z12), '(@p_z12L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.img_chk), '(@NativeDecCanonL.img_chkL))]).
Lemma x_zL_eq : @x_zL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.x_z.
Proof. unfold x_zL.
  try rewrite NativeDecCanonL.cdec_chkL_eq.
  try rewrite p_z12L_eq.
  try rewrite NativeDecCanonL.img_chkL_eq.
  reflexivity. Qed.

Definition DEC_Z12XL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.DEC_Z12X)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonX.DEC_CANONX_Gp), '(@NativeDecCanonXL.DEC_CANONX_GpL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.p_z12), '(@p_z12L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.x_z), '(@x_zL))]).
Lemma DEC_Z12XL_eq : @DEC_Z12XL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.DEC_Z12X.
Proof. unfold DEC_Z12XL.
  try rewrite NativeDecCanonXL.DEC_CANONX_GpL_eq.
  try rewrite p_z12L_eq.
  try rewrite x_zL_eq.
  reflexivity. Qed.

Definition RULES_Z12XL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.RULES_Z12X)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.DEC_Z12X), '(@DEC_Z12XL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.RULES_CANON_Gp), '(@NativeDecCanonLibUL.RULES_CANON_GpL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.p_z12), '(@p_z12L))]).
Lemma RULES_Z12XL_eq : @RULES_Z12XL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.RULES_Z12X.
Proof. unfold RULES_Z12XL.
  try rewrite DEC_Z12XL_eq.
  try rewrite NativeDecCanonLibUL.RULES_CANON_GpL_eq.
  try rewrite p_z12L_eq.
  reflexivity. Qed.
