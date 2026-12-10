(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require JoinCovL LinFML LoopCovL DrvJCXL NativeDrvSDefsL NativeDrvUDefsL NativeJoinDefsL YP09L YP0mL.

Definition atom_renL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.atom_ren)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL))]).
Lemma atom_renL_eq : @atom_renL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.atom_ren.
Proof. unfold atom_renL.
  try rewrite YP0mL.sv_eqbL_eq.
  reflexivity. Qed.

Definition gs_ren1L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.gs_ren1)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.atom_ren), '(@atom_renL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.sv_eqv), '(@LoopCovL.sv_eqvL))]).
Lemma gs_ren1L_eq : @gs_ren1L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.gs_ren1.
Proof. unfold gs_ren1L.
  try rewrite atom_renL_eq.
  try rewrite LoopCovL.sv_eqvL_eq.
  reflexivity. Qed.

Definition gs_renbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.gs_renb)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.all2), '(@NativeDrvSDefsL.all2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.gs_ren1), '(@gs_ren1L))]).
Lemma gs_renbL_eq : @gs_renbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.gs_renb.
Proof. unfold gs_renbL.
  try rewrite NativeDrvSDefsL.all2L_eq.
  try rewrite gs_ren1L_eq.
  reflexivity. Qed.

Definition base_renL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.base_ren)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.atom_ren), '(@atom_renL))]).
Lemma base_renL_eq : @base_renL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.base_ren.
Proof. unfold base_renL.
  try rewrite atom_renL_eq.
  reflexivity. Qed.

Definition region_cov3RL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.region_cov3R)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.base_ren), '(@base_renL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.ex_cov3), '(@JoinCovL.ex_cov3L))]).
Lemma region_cov3RL_eq : @region_cov3RL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.region_cov3R.
Proof. unfold region_cov3RL.
  try rewrite base_renL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite JoinCovL.ex_cov3L_eq.
  reflexivity. Qed.

Definition mem_cov3RL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.mem_cov3R)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.region_cov3R), '(@region_cov3RL))]).
Lemma mem_cov3RL_eq : @mem_cov3RL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.mem_cov3R.
Proof. unfold mem_cov3RL.
  try rewrite region_cov3RL_eq.
  reflexivity. Qed.

Definition atom_fact_leL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.atom_fact_le)
  []).
Lemma atom_fact_leL_eq : @atom_fact_leL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.atom_fact_le.
Proof. reflexivity. Qed.

Definition atom_covRL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.atom_covR)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.atom_cov), '(@LoopCovL.atom_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.atom_fact_le), '(@atom_fact_leL))]).
Lemma atom_covRL_eq : @atom_covRL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.atom_covR.
Proof. unfold atom_covRL.
  try rewrite LoopCovL.atom_covL_eq.
  try rewrite atom_fact_leL_eq.
  reflexivity. Qed.

Definition ss_covers3RL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.ss_covers3R)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.lst_cov), '(@LoopCovL.lst_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.resv_cov), '(@LoopCovL.resv_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.regions_wf), '(@YP09L.regions_wfL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.mem_cov3R), '(@mem_cov3RL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.atom_covR), '(@atom_covRL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.cond_cov), '(@LoopCovL.cond_covL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.alias_cov), '(@LoopCovL.alias_covL))]).
Lemma ss_covers3RL_eq : @ss_covers3RL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.ss_covers3R.
Proof. unfold ss_covers3RL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite LoopCovL.lst_covL_eq.
  try rewrite LoopCovL.resv_covL_eq.
  try rewrite YP09L.regions_wfL_eq.
  try rewrite mem_cov3RL_eq.
  try rewrite atom_covRL_eq.
  try rewrite LoopCovL.cond_covL_eq.
  try rewrite LoopCovL.alias_covL_eq.
  reflexivity. Qed.

Definition ss_covers3RXL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.ss_covers3RX)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.ss_covers3R), '(@ss_covers3RL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.strengthen3X), '(@DrvJCXL.strengthen3XL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.lin_unsat), '(@LinFML.lin_unsatL))]).
Lemma ss_covers3RXL_eq : @ss_covers3RXL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.ss_covers3RX.
Proof. unfold ss_covers3RXL.
  try rewrite ss_covers3RL_eq.
  try rewrite DrvJCXL.strengthen3XL_eq.
  try rewrite LinFML.lin_unsatL_eq.
  reflexivity. Qed.

Definition rkeyRL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.rkeyR)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.base_ren), '(@base_renL))]).
Lemma rkeyRL_eq : @rkeyRL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.rkeyR.
Proof. unfold rkeyRL.
  try rewrite base_renL_eq.
  reflexivity. Qed.

Definition reordRL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.reordR)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.rkeyR), '(@rkeyRL))]).
Lemma reordRL_eq : @reordRL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.reordR.
Proof. unfold reordRL.
  try rewrite rkeyRL_eq.
  reflexivity. Qed.

Definition gotoR_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.gotoR_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.ss_covers3RX), '(@ss_covers3RXL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.reordR), '(@reordRL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub), '(@NativeJoinDefsL.anch_subL))]).
Lemma gotoR_okL_eq : @gotoR_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.gotoR_ok.
Proof. unfold gotoR_okL.
  try rewrite ss_covers3RXL_eq.
  try rewrite reordRL_eq.
  try rewrite NativeJoinDefsL.anch_subL_eq.
  reflexivity. Qed.

Definition goto_chkRnL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.goto_chkRn)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.gs_lt), '(@NativeDrvUDefsL.gs_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.gs_renb), '(@gs_renbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.gotoR_ok), '(@gotoR_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.meas_decDX), '(@DrvJCXL.meas_decDXL))]).
Lemma goto_chkRnL_eq : @goto_chkRnL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.goto_chkRn.
Proof. unfold goto_chkRnL.
  try rewrite NativeDrvUDefsL.gs_ltL_eq.
  try rewrite gs_renbL_eq.
  try rewrite gotoR_okL_eq.
  try rewrite DrvJCXL.meas_decDXL_eq.
  reflexivity. Qed.

Definition goto_chkRL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.goto_chkR)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCX.goto_chkX), '(@DrvJCXL.goto_chkXL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.goto_chkRn), '(@goto_chkRnL))]).
Lemma goto_chkRL_eq : @goto_chkRL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.goto_chkR.
Proof. unfold goto_chkRL.
  try rewrite DrvJCXL.goto_chkXL_eq.
  try rewrite goto_chkRnL_eq.
  reflexivity. Qed.
