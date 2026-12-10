(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require JoinCovL LinCovL LinFML NativeDrvUDefsL NativeDrvWDefsL NativeJoinDefsL YP0eL.

Definition strengthen3XL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.strengthen3X)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.has_atom), '(@LinFML.has_atomL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.strengthen3), '(@NativeDrvWDefsL.strengthen3L))]).
Lemma strengthen3XL_eq : @strengthen3XL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.strengthen3X.
Proof. unfold strengthen3XL.
  try rewrite LinFML.has_atomL_eq.
  try rewrite YP0eL.decide_cond2L_eq.
  try rewrite NativeDrvWDefsL.strengthen3L_eq.
  reflexivity. Qed.

Definition ss_covers3XL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.ss_covers3X)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.ss_covers3), '(@JoinCovL.ss_covers3L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.strengthen3X), '(@strengthen3XL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.lin_unsat), '(@LinFML.lin_unsatL))]).
Lemma ss_covers3XL_eq : @ss_covers3XL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.ss_covers3X.
Proof. unfold ss_covers3XL.
  try rewrite JoinCovL.ss_covers3L_eq.
  try rewrite strengthen3XL_eq.
  try rewrite LinFML.lin_unsatL_eq.
  reflexivity. Qed.

Definition gotoX_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.gotoX_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.ss_covers3X), '(@ss_covers3XL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.reord), '(@NativeDrvWDefsL.reordL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub), '(@NativeJoinDefsL.anch_subL))]).
Lemma gotoX_okL_eq : @gotoX_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.gotoX_ok.
Proof. unfold gotoX_okL.
  try rewrite ss_covers3XL_eq.
  try rewrite NativeDrvWDefsL.reordL_eq.
  try rewrite NativeJoinDefsL.anch_subL_eq.
  reflexivity. Qed.

Definition meas_decDXL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.meas_decDX)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le), '(@NativeDrvWDefsL.lin_sum_leL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.meas_decL), '(@LinCovL.meas_decLL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.lin_ub), '(@LinFML.lin_ubL))]).
Lemma meas_decDXL_eq : @meas_decDXL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.meas_decDX.
Proof. unfold meas_decDXL.
  try rewrite NativeDrvWDefsL.lin_sum_leL_eq.
  try rewrite LinCovL.meas_decLL_eq.
  try rewrite LinFML.lin_ubL_eq.
  reflexivity. Qed.

Definition goto_chkXL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.goto_chkX)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.gs_lt), '(@NativeDrvUDefsL.gs_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.gs_eqb), '(@NativeDrvUDefsL.gs_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.gotoX_ok), '(@gotoX_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.meas_decDX), '(@meas_decDXL))]).
Lemma goto_chkXL_eq : @goto_chkXL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.goto_chkX.
Proof. unfold goto_chkXL.
  try rewrite NativeDrvUDefsL.gs_ltL_eq.
  try rewrite NativeDrvUDefsL.gs_eqbL_eq.
  try rewrite gotoX_okL_eq.
  try rewrite meas_decDXL_eq.
  reflexivity. Qed.
