(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require JoinCovL LinFML LoopCovL LoopXL YP0eL.

Definition narrowL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.narrow)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.ctx_lb), '(@LinFML.ctx_lbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.ctx_ub), '(@LinFML.ctx_ubL))]).
Lemma narrowL_eq : @narrowL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.narrow.
Proof. unfold narrowL.
  try rewrite LinFML.ctx_lbL_eq.
  try rewrite LinFML.ctx_ubL_eq.
  reflexivity. Qed.

Definition add_decL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.add_dec)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.ctx_decide), '(@LinFML.ctx_decideL))]).
Lemma add_decL_eq : @add_decL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.add_dec.
Proof. unfold add_decL.
  try rewrite LinFML.ctx_decideL_eq.
  reflexivity. Qed.

Definition meas_decLL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.meas_decL)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopX.meas_dec), '(@LoopXL.meas_decL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.lin_unsat), '(@LinFML.lin_unsatL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.decideL), '(@LinFML.decideLL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.lin_ub), '(@LinFML.lin_ubL))]).
Lemma meas_decLL_eq : @meas_decLL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.meas_decL.
Proof. unfold meas_decLL.
  try rewrite LoopXL.meas_decL_eq.
  try rewrite LinFML.lin_unsatL_eq.
  try rewrite LinFML.decideLL_eq.
  try rewrite LinFML.lin_ubL_eq.
  reflexivity. Qed.

Definition strengthenL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.strengthen)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.has_atom), '(@LinFML.has_atomL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.mkctx), '(@LinFML.mkctxL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.narrow), '(@narrowL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.add_dec), '(@add_decL))]).
Lemma strengthenL_eq : @strengthenL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.strengthen.
Proof. unfold strengthenL.
  try rewrite LinFML.has_atomL_eq.
  try rewrite YP0eL.decide_cond2L_eq.
  try rewrite LinFML.mkctxL_eq.
  try rewrite narrowL_eq.
  try rewrite add_decL_eq.
  reflexivity. Qed.

Definition ss_coversLL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.ss_coversL)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.lin_unsat), '(@LinFML.lin_unsatL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.ss_covers), '(@LoopCovL.ss_coversL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.strengthen), '(@strengthenL))]).
Lemma ss_coversLL_eq : @ss_coversLL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.ss_coversL.
Proof. unfold ss_coversLL.
  try rewrite LinFML.lin_unsatL_eq.
  try rewrite LoopCovL.ss_coversL_eq.
  try rewrite strengthenL_eq.
  reflexivity. Qed.

Definition ss_covers3LL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.ss_covers3L)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.lin_unsat), '(@LinFML.lin_unsatL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.ss_covers3), '(@JoinCovL.ss_covers3L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.strengthen), '(@strengthenL))]).
Lemma ss_covers3LL_eq : @ss_covers3LL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.ss_covers3L.
Proof. unfold ss_covers3LL.
  try rewrite LinFML.lin_unsatL_eq.
  try rewrite JoinCovL.ss_covers3L_eq.
  try rewrite strengthenL_eq.
  reflexivity. Qed.
