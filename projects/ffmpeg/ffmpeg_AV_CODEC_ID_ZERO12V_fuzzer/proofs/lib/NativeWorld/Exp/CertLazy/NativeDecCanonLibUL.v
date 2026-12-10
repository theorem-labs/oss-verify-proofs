(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeZERO12VRulesBaseL NativeZERO12VRulesL NativeDecCanonGpL NativeDecCanonL NativeLinkLibL NativeSiteFreeL NativeSiteZeroL YP09L YP0eL.

Definition rsu_isnullL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_isnull)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.zero8), '(@NativeZERO12VRulesL.zero8L))]).
Lemma rsu_isnullL_eq : @rsu_isnullL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_isnull.
Proof. unfold rsu_isnullL.
  try rewrite NativeZERO12VRulesL.zero8L_eq.
  reflexivity. Qed.

Definition rsu_partsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_parts)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.val_at), '(@NativeZERO12VRulesBaseL.val_atL))]).
Lemma rsu_partsL_eq : @rsu_partsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_parts.
Proof. unfold rsu_partsL.
  try rewrite NativeZERO12VRulesBaseL.val_atL_eq.
  reflexivity. Qed.

Definition rsu_chk5L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_chk5)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_parts), '(@rsu_partsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.lit_at), '(@NativeDecCanonL.lit_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.sstore), '(@YP09L.sstoreL))]).
Lemma rsu_chk5L_eq : @rsu_chk5L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_chk5.
Proof. unfold rsu_chk5L.
  try rewrite rsu_partsL_eq.
  try rewrite NativeLinkLibL.cval_atL_eq.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  try rewrite NativeDecCanonL.lit_atL_eq.
  try rewrite YP09L.sstoreL_eq.
  reflexivity. Qed.

Definition rsu_mem5L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_mem5)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_parts), '(@rsu_partsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.sstore), '(@YP09L.sstoreL))]).
Lemma rsu_mem5L_eq : @rsu_mem5L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_mem5.
Proof. unfold rsu_mem5L.
  try rewrite rsu_partsL_eq.
  try rewrite YP09L.sstoreL_eq.
  reflexivity. Qed.

Definition N5_rsuL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N5_rsu)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_chk5), '(@rsu_chk5L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_mem5), '(@rsu_mem5L))]).
Lemma N5_rsuL_eq : @N5_rsuL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N5_rsu.
Proof. unfold N5_rsuL.
  try rewrite rsu_chk5L_eq.
  try rewrite rsu_mem5L_eq.
  reflexivity. Qed.

Definition rsu_fbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_fb)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_parts), '(@rsu_partsL))]).
Lemma rsu_fbL_eq : @rsu_fbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_fb.
Proof. unfold rsu_fbL.
  try rewrite rsu_partsL_eq.
  reflexivity. Qed.

Definition R5_rsuL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R5_rsu)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteFree.frule), '(@NativeSiteFreeL.fruleL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N5_rsu), '(@N5_rsuL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_fb), '(@rsu_fbL))]).
Lemma R5_rsuL_eq : @R5_rsuL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R5_rsu.
Proof. unfold R5_rsuL.
  try rewrite NativeSiteFreeL.fruleL_eq.
  try rewrite N5_rsuL_eq.
  try rewrite rsu_fbL_eq.
  reflexivity. Qed.

Definition N3_rsu_nullL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N3_rsu_null)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.zero8), '(@NativeZERO12VRulesL.zero8L))]).
Lemma N3_rsu_nullL_eq : @N3_rsu_nullL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N3_rsu_null.
Proof. unfold N3_rsu_nullL.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  try rewrite NativeZERO12VRulesL.zero8L_eq.
  reflexivity. Qed.

Definition R3_rsu_nullL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R3_rsu_null)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.zrule), '(@NativeSiteZeroL.zruleL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N3_rsu_null), '(@N3_rsu_nullL))]).
Lemma R3_rsu_nullL_eq : @R3_rsu_nullL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R3_rsu_null.
Proof. unfold R3_rsu_nullL.
  try rewrite NativeSiteZeroL.zruleL_eq.
  try rewrite N3_rsu_nullL_eq.
  reflexivity. Qed.

Definition R4_rsuL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R4_rsu)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.rsu_check2), '(@NativeZERO12VRulesL.rsu_check2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_isnull), '(@rsu_isnullL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R5_rsu), '(@R5_rsuL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R3_rsu_null), '(@R3_rsu_nullL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.rsu_fb), '(@rsu_fbL))]).
Lemma R4_rsuL_eq : @R4_rsuL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R4_rsu.
Proof. unfold R4_rsuL.
  try rewrite NativeZERO12VRulesL.rsu_check2L_eq.
  try rewrite rsu_isnullL_eq.
  try rewrite R5_rsuL_eq.
  try rewrite R3_rsu_nullL_eq.
  try rewrite rsu_fbL_eq.
  reflexivity. Qed.

Definition mv_memL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.mv_mem)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.covers), '(@NativeZERO12VRulesL.coversL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.in_struct), '(@NativeZERO12VRulesL.in_structL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.val_at), '(@NativeZERO12VRulesBaseL.val_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.cut_chunks), '(@YP09L.cut_chunksL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.sstore), '(@YP09L.sstoreL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.stores), '(@NativeZERO12VRulesBaseL.storesL))]).
Lemma mv_memL_eq : @mv_memL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.mv_mem.
Proof. unfold mv_memL.
  try rewrite NativeZERO12VRulesL.coversL_eq.
  try rewrite NativeZERO12VRulesL.in_structL_eq.
  try rewrite NativeZERO12VRulesBaseL.val_atL_eq.
  try rewrite YP09L.cut_chunksL_eq.
  try rewrite YP09L.sstoreL_eq.
  try rewrite NativeZERO12VRulesBaseL.storesL_eq.
  reflexivity. Qed.

Definition selfpL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.selfp)
  []).
Lemma selfpL_eq : @selfpL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.selfp.
Proof. reflexivity. Qed.

Definition noimg_chkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.noimg_chk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.covers), '(@NativeZERO12VRulesL.coversL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.in_struct), '(@NativeZERO12VRulesL.in_structL))]).
Lemma noimg_chkL_eq : @noimg_chkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.noimg_chk.
Proof. unfold noimg_chkL.
  try rewrite NativeZERO12VRulesL.coversL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite NativeZERO12VRulesL.in_structL_eq.
  reflexivity. Qed.

Definition mv3_chkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.mv3_chk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.mv_mem), '(@mv_memL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.selfp), '(@selfpL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.val_at), '(@NativeZERO12VRulesBaseL.val_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.noimg_chk), '(@noimg_chkL))]).
Lemma mv3_chkL_eq : @mv3_chkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.mv3_chk.
Proof. unfold mv3_chkL.
  try rewrite mv_memL_eq.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  try rewrite selfpL_eq.
  try rewrite NativeLinkLibL.cval_atL_eq.
  try rewrite NativeZERO12VRulesBaseL.val_atL_eq.
  try rewrite noimg_chkL_eq.
  reflexivity. Qed.

Definition N3_mvrefL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N3_mvref)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.mv3_chk), '(@mv3_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.mv_mem), '(@mv_memL))]).
Lemma N3_mvrefL_eq : @N3_mvrefL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N3_mvref.
Proof. unfold N3_mvrefL.
  try rewrite mv3_chkL_eq.
  try rewrite mv_memL_eq.
  reflexivity. Qed.

Definition R3_mvrefL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R3_mvref)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.zrule), '(@NativeSiteZeroL.zruleL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N3_mvref), '(@N3_mvrefL))]).
Lemma R3_mvrefL_eq : @R3_mvrefL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R3_mvref.
Proof. unfold R3_mvrefL.
  try rewrite NativeSiteZeroL.zruleL_eq.
  try rewrite N3_mvrefL_eq.
  reflexivity. Qed.

Definition plane_chkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.plane_chk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL))]).
Lemma plane_chkL_eq : @plane_chkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.plane_chk.
Proof. unfold plane_chkL.
  try rewrite NativeLinkLibL.cval_atL_eq.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  reflexivity. Qed.

Definition pos31L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.pos31)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.ltu31), '(@NativeLinkLibL.ltu31L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L))]).
Lemma pos31L_eq : @pos31L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.pos31.
Proof. unfold pos31L.
  try rewrite NativeLinkLibL.ltu31L_eq.
  try rewrite YP0eL.decide_cond2L_eq.
  reflexivity. Qed.

Definition crop_chk3L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.crop_chk3)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.crop_post), '(@NativeZERO12VRulesL.crop_postL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.in_blk_chk), '(@NativeLinkLibL.in_blk_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.plane_chk), '(@plane_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.zero8), '(@NativeZERO12VRulesL.zero8L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.LinkLib.cval_at), '(@NativeLinkLibL.cval_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.pos31), '(@pos31L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.img_chk), '(@NativeDecCanonL.img_chkL))]).
Lemma crop_chk3L_eq : @crop_chk3L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.crop_chk3.
Proof. unfold crop_chk3L.
  try rewrite NativeZERO12VRulesL.crop_postL_eq.
  try rewrite NativeLinkLibL.in_blk_chkL_eq.
  try rewrite plane_chkL_eq.
  try rewrite NativeZERO12VRulesL.zero8L_eq.
  try rewrite NativeLinkLibL.cval_atL_eq.
  try rewrite pos31L_eq.
  try rewrite NativeDecCanonL.img_chkL_eq.
  reflexivity. Qed.

Definition N3_cropL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N3_crop)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.crop_chk3), '(@crop_chk3L))]).
Lemma N3_cropL_eq : @N3_cropL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N3_crop.
Proof. unfold N3_cropL.
  try rewrite crop_chk3L_eq.
  reflexivity. Qed.

Definition R3_cropL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R3_crop)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Link.SiteZero.zrule), '(@NativeSiteZeroL.zruleL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.N3_crop), '(@N3_cropL))]).
Lemma R3_cropL_eq : @R3_cropL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R3_crop.
Proof. unfold R3_cropL.
  try rewrite NativeSiteZeroL.zruleL_eq.
  try rewrite N3_cropL_eq.
  reflexivity. Qed.

Definition RULES_CANON_GpL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.RULES_CANON_Gp)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonGp.DEC_CANON_Gp), '(@NativeDecCanonGpL.DEC_CANON_GpL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R4_rsu), '(@R4_rsuL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R3_mvref), '(@R3_mvrefL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.R3_crop), '(@R3_cropL))]).
Lemma RULES_CANON_GpL_eq : @RULES_CANON_GpL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.RULES_CANON_Gp.
Proof. unfold RULES_CANON_GpL.
  try rewrite NativeDecCanonGpL.DEC_CANON_GpL_eq.
  try rewrite R4_rsuL_eq.
  try rewrite R3_mvrefL_eq.
  try rewrite R3_cropL_eq.
  reflexivity. Qed.
