(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeZERO12VRulesBaseL NativeDrvDefsL SupportYL01L YP09L.

Definition val_at4zL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_at4z)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma val_at4zL_eq : @val_at4zL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_at4z.
Proof. unfold val_at4zL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition is_valnL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.is_valn)
  []).
Lemma is_valnL_eq : @is_valnL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.is_valn.
Proof. reflexivity. Qed.

Definition val_atnL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_atn)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.is_valn), '(@is_valnL))]).
Lemma val_atnL_eq : @val_atnL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_atn.
Proof. unfold val_atnL.
  try rewrite is_valnL_eq.
  reflexivity. Qed.

Definition in_gsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.in_gs)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma in_gsL_eq : @in_gsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.in_gs.
Proof. unfold in_gsL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition y216_adapter_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.y216_adapter_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.in_gs), '(@in_gsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_atn), '(@val_atnL))]).
Lemma y216_adapter_okL_eq : @y216_adapter_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.y216_adapter_ok.
Proof. unfold y216_adapter_okL.
  try rewrite in_gsL_eq.
  try rewrite val_atnL_eq.
  reflexivity. Qed.

Definition lookupsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.lookups)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_atn), '(@val_atnL))]).
Lemma lookupsL_eq : @lookupsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.lookups.
Proof. unfold lookupsL.
  try rewrite val_atnL_eq.
  reflexivity. Qed.

Definition zero_atL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.zero_at)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma zero_atL_eq : @zero_atL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.zero_at.
Proof. unfold zero_atL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition zero8L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.zero8)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.zero_at), '(@zero_atL))]).
Lemma zero8L_eq : @zero8L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.zero8.
Proof. unfold zero8L.
  try rewrite zero_atL_eq.
  reflexivity. Qed.

Definition rsu_post2L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.rsu_post2)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.zero8), '(@zero8L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.val_at), '(@NativeZERO12VRulesBaseL.val_atL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.precall), '(@SupportYL01L.precallL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@NativeDrvDefsL.DKEEPL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRulesBase.rsu_hdr_ok), '(@NativeZERO12VRulesBaseL.rsu_hdr_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.sstore), '(@YP09L.sstoreL))]).
Lemma rsu_post2L_eq : @rsu_post2L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.rsu_post2.
Proof. unfold rsu_post2L.
  try rewrite zero8L_eq.
  try rewrite NativeZERO12VRulesBaseL.val_atL_eq.
  try rewrite SupportYL01L.precallL_eq.
  try rewrite NativeDrvDefsL.DKEEPL_eq.
  try rewrite NativeZERO12VRulesBaseL.rsu_hdr_okL_eq.
  try rewrite YP09L.sstoreL_eq.
  reflexivity. Qed.

Definition rsu_check2L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.rsu_check2)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.rsu_post2), '(@rsu_post2L))]).
Lemma rsu_check2L_eq : @rsu_check2L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.rsu_check2.
Proof. unfold rsu_check2L.
  try rewrite rsu_post2L_eq.
  reflexivity. Qed.

Definition coversL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.covers)
  []).
Lemma coversL_eq : @coversL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.covers.
Proof. reflexivity. Qed.

Definition in_structL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.in_struct)
  []).
Lemma in_structL_eq : @in_structL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.in_struct.
Proof. reflexivity. Qed.

Definition pos_valL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.pos_val)
  []).
Lemma pos_valL_eq : @pos_valL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.pos_val.
Proof. reflexivity. Qed.

Definition crop_postL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.crop_post)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.zero8), '(@zero8L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.val_atn), '(@val_atnL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.pos_val), '(@pos_valL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.precall), '(@SupportYL01L.precallL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@NativeDrvDefsL.DKEEPL))]).
Lemma crop_postL_eq : @crop_postL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ZERO12VRules.crop_post.
Proof. unfold crop_postL.
  try rewrite zero8L_eq.
  try rewrite val_atnL_eq.
  try rewrite pos_valL_eq.
  try rewrite SupportYL01L.precallL_eq.
  try rewrite NativeDrvDefsL.DKEEPL_eq.
  reflexivity. Qed.
