(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require DrvSFrL ExtBDefL ExtD0L ExtLinL JoinCovL LinCovL LinFML LoopCovL NativeDrv5DefsL NativeDrv6DefsL NativeDrv6S2L NativeDrv6SDefsL NativeDrvDefsL NativeDrvLDefsL NativeDrvRDefsL NativeDrvSDefsL NativeDrvUDefsL NativeJoinDefsL NativeMset1L NativeYL0oL YP06L YP0eL YP0mL.

Definition stopVL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.stopV)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL))]).
Lemma stopVL_eq : @stopVL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.stopV.
Proof. unfold stopVL.
  try rewrite LazyBody.existsbL_eq.
  reflexivity. Qed.

Definition ent3L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.ent3)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.unsat_g), '(@LinFML.unsat_gL))]).
Lemma ent3L_eq : @ent3L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.ent3.
Proof. unfold ent3L.
  try rewrite LinFML.unsat_gL_eq.
  reflexivity. Qed.

Definition mkctx3L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mkctx3)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.mkvs), '(@LinFML.mkvsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.vb), '(@LinFML.vbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.base1), '(@LinFML.base1L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.base2), '(@LinFML.base2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.ent3), '(@ent3L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.lconds), '(@LinFML.lcondsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.cond_cs), '(@LinFML.cond_csL))]).
Lemma mkctx3L_eq : @mkctx3L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mkctx3.
Proof. unfold mkctx3L.
  try rewrite LinFML.mkvsL_eq.
  try rewrite LinFML.vbL_eq.
  try rewrite LinFML.base1L_eq.
  try rewrite LinFML.base2L_eq.
  try rewrite ent3L_eq.
  try rewrite LinFML.lcondsL_eq.
  try rewrite LinFML.cond_csL_eq.
  reflexivity. Qed.

Definition trsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.trs)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.tr), '(@LinFML.trL))]).
Lemma trsL_eq : @trsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.trs.
Proof. unfold trsL.
  try rewrite LinFML.trL_eq.
  reflexivity. Qed.

Definition lin_sum_le_fL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le_f)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mkctx3), '(@mkctx3L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.trs), '(@trsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.unsat_g), '(@LinFML.unsat_gL))]).
Lemma lin_sum_le_fL_eq : @lin_sum_le_fL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le_f.
Proof. unfold lin_sum_le_fL.
  try rewrite mkctx3L_eq.
  try rewrite trsL_eq.
  try rewrite LinFML.unsat_gL_eq.
  reflexivity. Qed.

Definition lin_sum_leL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le_f), '(@lin_sum_le_fL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL))]).
Lemma lin_sum_leL_eq : @lin_sum_leL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le.
Proof. unfold lin_sum_leL.
  try rewrite lin_sum_le_fL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite YP0mL.sv_eqbL_eq.
  reflexivity. Qed.

Definition rngVL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rngV)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rng6), '(@NativeDrv6DefsL.rng6L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le), '(@lin_sum_leL))]).
Lemma rngVL_eq : @rngVL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rngV.
Proof. unfold rngVL.
  try rewrite NativeDrv6DefsL.rng6L_eq.
  try rewrite lin_sum_leL_eq.
  reflexivity. Qed.

Definition pmV_hintsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pmV_hints)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rngV), '(@rngVL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints), '(@NativeDrvDefsL.pm_hintsL))]).
Lemma pmV_hintsL_eq : @pmV_hintsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pmV_hints.
Proof. unfold pmV_hintsL.
  try rewrite rngVL_eq.
  try rewrite NativeDrvDefsL.pm_hintsL_eq.
  reflexivity. Qed.

Definition rnV_hintsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rnV_hints)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rngV), '(@rngVL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints), '(@NativeDrvRDefsL.rn_hintsL))]).
Lemma rnV_hintsL_eq : @rnV_hintsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rnV_hints.
Proof. unfold rnV_hintsL.
  try rewrite rngVL_eq.
  try rewrite NativeDrvRDefsL.rn_hintsL_eq.
  reflexivity. Qed.

Definition msV_hintsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.msV_hints)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rngV), '(@rngVL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.addr_blk6), '(@NativeDrv6DefsL.addr_blk6L))]).
Lemma msV_hintsL_eq : @msV_hintsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.msV_hints.
Proof. unfold msV_hintsL.
  try rewrite rngVL_eq.
  try rewrite NativeDrv6DefsL.addr_blk6L_eq.
  reflexivity. Qed.

Definition fitsVL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.fitsV)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.fits), '(@NativeDrv6DefsL.fitsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le), '(@lin_sum_leL))]).
Lemma fitsVL_eq : @fitsVL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.fitsV.
Proof. unfold fitsVL.
  try rewrite NativeDrv6DefsL.fitsL_eq.
  try rewrite lin_sum_leL_eq.
  reflexivity. Qed.

Definition msV_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.msV_check)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.ms6_mi), '(@NativeDrv6DefsL.ms6_miL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.memset_check0), '(@NativeMset1L.memset_check0L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre), '(@NativeDrv5DefsL.wpreL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.fitsV), '(@fitsVL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost_check), '(@NativeDrv5DefsL.wpost_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.gbL), '(@NativeDrv6DefsL.gbLL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.ms_chunks), '(@NativeDrv5DefsL.ms_chunksL))]).
Lemma msV_checkL_eq : @msV_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.msV_check.
Proof. unfold msV_checkL.
  try rewrite NativeDrv6DefsL.ms6_miL_eq.
  try rewrite NativeMset1L.memset_check0L_eq.
  try rewrite NativeDrv5DefsL.wpreL_eq.
  try rewrite fitsVL_eq.
  try rewrite NativeDrv5DefsL.wpost_checkL_eq.
  try rewrite NativeDrv6DefsL.gbLL_eq.
  try rewrite NativeDrv5DefsL.ms_chunksL_eq.
  reflexivity. Qed.

Definition src_blkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.src_blk)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rng6), '(@NativeDrv6DefsL.rng6L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le), '(@lin_sum_leL))]).
Lemma src_blkL_eq : @src_blkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.src_blk.
Proof. unfold src_blkL.
  try rewrite NativeDrv6DefsL.rng6L_eq.
  try rewrite lin_sum_leL_eq.
  reflexivity. Qed.

Definition src_findL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.src_find)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.src_blk), '(@src_blkL))]).
Lemma src_findL_eq : @src_findL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.src_find.
Proof. unfold src_findL.
  try rewrite src_blkL_eq.
  reflexivity. Qed.

Definition addr_srcL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.addr_src)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.addr_blk6), '(@NativeDrv6DefsL.addr_blk6L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.src_find), '(@src_findL))]).
Lemma addr_srcL_eq : @addr_srcL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.addr_src.
Proof. unfold addr_srcL.
  try rewrite NativeDrv6DefsL.addr_blk6L_eq.
  try rewrite src_findL_eq.
  reflexivity. Qed.

Definition mcV_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mcV_check)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.mc6_ci), '(@NativeDrv6DefsL.mc6_ciL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.fitsV), '(@fitsVL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost_check), '(@NativeDrv5DefsL.wpost_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.gbL), '(@NativeDrv6DefsL.gbLL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.mc_chunks), '(@NativeDrv5DefsL.mc_chunksL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check), '(@NativeYL0oL.memcpy_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre), '(@NativeDrv5DefsL.wpreL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check0), '(@NativeYL0oL.memcpy_check0L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.abs_src_ok), '(@NativeDrv5DefsL.abs_src_okL))]).
Lemma mcV_checkL_eq : @mcV_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mcV_check.
Proof. unfold mcV_checkL.
  try rewrite NativeDrv6DefsL.mc6_ciL_eq.
  try rewrite fitsVL_eq.
  try rewrite NativeDrv5DefsL.wpost_checkL_eq.
  try rewrite NativeDrv6DefsL.gbLL_eq.
  try rewrite NativeDrv5DefsL.mc_chunksL_eq.
  try rewrite NativeYL0oL.memcpy_checkL_eq.
  try rewrite NativeDrv5DefsL.wpreL_eq.
  try rewrite NativeYL0oL.memcpy_check0L_eq.
  try rewrite NativeDrv5DefsL.abs_src_okL_eq.
  reflexivity. Qed.

Definition lf_subL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lf_sub)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLin.lsubst), '(@ExtLinL.lsubstL))]).
Lemma lf_subL_eq : @lf_subL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lf_sub.
Proof. unfold lf_subL.
  try rewrite ExtLinL.lsubstL_eq.
  reflexivity. Qed.

Definition lf_linL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lf_lin)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le), '(@lin_sum_leL))]).
Lemma lf_linL_eq : @lf_linL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lf_lin.
Proof. unfold lf_linL.
  try rewrite lin_sum_leL_eq.
  reflexivity. Qed.

Definition scan_fxL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.scan_fx)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lf_sub), '(@lf_subL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lf_all), '(@ExtBDefL.lf_allL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lf_lin), '(@lf_linL))]).
Lemma scan_fxL_eq : @scan_fxL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.scan_fx.
Proof. unfold scan_fxL.
  try rewrite lf_subL_eq.
  try rewrite ExtBDefL.lf_allL_eq.
  try rewrite lf_linL_eq.
  reflexivity. Qed.

Definition strengthen3L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.strengthen3)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.has_atom), '(@LinFML.has_atomL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.decide_cond2), '(@YP0eL.decide_cond2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mkctx3), '(@mkctx3L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.narrow), '(@LinCovL.narrowL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.add_dec), '(@LinCovL.add_decL))]).
Lemma strengthen3L_eq : @strengthen3L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.strengthen3.
Proof. unfold strengthen3L.
  try rewrite LinFML.has_atomL_eq.
  try rewrite YP0eL.decide_cond2L_eq.
  try rewrite mkctx3L_eq.
  try rewrite LinCovL.narrowL_eq.
  try rewrite LinCovL.add_decL_eq.
  reflexivity. Qed.

Definition rkey_eqbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rkey_eqb)
  []).
Lemma rkey_eqbL_eq : @rkey_eqbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rkey_eqb.
Proof. reflexivity. Qed.

Definition pickL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pick)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rkey_eqb), '(@rkey_eqbL))]).
Lemma pickL_eq : @pickL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pick.
Proof. unfold pickL.
  try rewrite rkey_eqbL_eq.
  reflexivity. Qed.

Definition reord_mL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.reord_m)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pick), '(@pickL))]).
Lemma reord_mL_eq : @reord_mL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.reord_m.
Proof. unfold reord_mL.
  try rewrite pickL_eq.
  reflexivity. Qed.

Definition reordL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.reord)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.reord_m), '(@reord_mL))]).
Lemma reordL_eq : @reordL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.reord.
Proof. unfold reordL.
  try rewrite reord_mL_eq.
  reflexivity. Qed.

Definition cond_refutedL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.cond_refuted)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le), '(@lin_sum_leL))]).
Lemma cond_refutedL_eq : @cond_refutedL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.cond_refuted.
Proof. unfold cond_refutedL.
  try rewrite lin_sum_leL_eq.
  reflexivity. Qed.

Definition src_ofL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.src_of)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.addr_src), '(@addr_srcL))]).
Lemma src_ofL_eq : @src_ofL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.src_of.
Proof. unfold src_ofL.
  try rewrite addr_srcL_eq.
  reflexivity. Qed.

Definition mcV_hintsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mcV_hints)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.src_of), '(@src_ofL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rngV), '(@rngVL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.addr_blk6), '(@NativeDrv6DefsL.addr_blk6L))]).
Lemma mcV_hintsL_eq : @mcV_hintsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mcV_hints.
Proof. unfold mcV_hintsL.
  try rewrite src_ofL_eq.
  try rewrite rngVL_eq.
  try rewrite NativeDrv6DefsL.addr_blk6L_eq.
  reflexivity. Qed.

Definition ss_covers3WL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.ss_covers3W)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.lin_unsat), '(@LinFML.lin_unsatL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.JoinCov.ss_covers3), '(@JoinCovL.ss_covers3L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.strengthen3), '(@strengthen3L))]).
Lemma ss_covers3WL_eq : @ss_covers3WL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.ss_covers3W.
Proof. unfold ss_covers3WL.
  try rewrite LinFML.lin_unsatL_eq.
  try rewrite JoinCovL.ss_covers3L_eq.
  try rewrite strengthen3L_eq.
  reflexivity. Qed.

Definition gotoW_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.gotoW_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.ss_covers3W), '(@ss_covers3WL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.reord), '(@reordL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub), '(@NativeJoinDefsL.anch_subL))]).
Lemma gotoW_okL_eq : @gotoW_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.gotoW_ok.
Proof. unfold gotoW_okL.
  try rewrite ss_covers3WL_eq.
  try rewrite reordL_eq.
  try rewrite NativeJoinDefsL.anch_subL_eq.
  reflexivity. Qed.

Definition meas_decDL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.meas_decD)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinCov.meas_decL), '(@LinCovL.meas_decLL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.lin_sum_le), '(@lin_sum_leL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LinFM.lin_ub), '(@LinFML.lin_ubL))]).
Lemma meas_decDL_eq : @meas_decDL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.meas_decD.
Proof. unfold meas_decDL.
  try rewrite LinCovL.meas_decLL_eq.
  try rewrite lin_sum_leL_eq.
  try rewrite LinFML.lin_ubL_eq.
  reflexivity. Qed.

Definition goto_chkWL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.goto_chkW)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.gs_lt), '(@NativeDrvUDefsL.gs_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.gs_eqb), '(@NativeDrvUDefsL.gs_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.gotoW_ok), '(@gotoW_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.meas_decD), '(@meas_decDL))]).
Lemma goto_chkWL_eq : @goto_chkWL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.goto_chkW.
Proof. unfold goto_chkWL.
  try rewrite NativeDrvUDefsL.gs_ltL_eq.
  try rewrite NativeDrvUDefsL.gs_eqbL_eq.
  try rewrite gotoW_okL_eq.
  try rewrite meas_decDL_eq.
  reflexivity. Qed.

Definition scan_preVL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.scan_preV)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtD0.ext_enterF), '(@ExtD0L.ext_enterFL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.mk_ren), '(@LoopCovL.mk_renL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.bcovers), '(@ExtBDefL.bcoversL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.scan_fx), '(@scan_fxL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.ss_atoms_ltF), '(@YP06L.ss_atoms_ltFL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb), '(@NativeDrvDefsL.wr_checkbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@NativeDrvDefsL.DKEEPL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.skl_eqb), '(@NativeDrvSDefsL.skl_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.DrvSFr.bases_lt), '(@DrvSFrL.bases_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.loop_check_b), '(@ExtBDefL.loop_check_bL))]).
Lemma scan_preVL_eq : @scan_preVL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.scan_preV.
Proof. unfold scan_preVL.
  try rewrite ExtD0L.ext_enterFL_eq.
  try rewrite LoopCovL.mk_renL_eq.
  try rewrite ExtBDefL.bcoversL_eq.
  try rewrite scan_fxL_eq.
  try rewrite YP06L.ss_atoms_ltFL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite NativeDrvDefsL.wr_checkbL_eq.
  try rewrite NativeDrvDefsL.DKEEPL_eq.
  try rewrite NativeDrvSDefsL.skl_eqbL_eq.
  try rewrite DrvSFrL.bases_ltL_eq.
  try rewrite ExtBDefL.loop_check_bL_eq.
  reflexivity. Qed.

Definition driveW_okL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.driveW_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.fz_lt), '(@NativeDrvLDefsL.fz_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.coalesce_ss), '(@NativeDrvDefsL.coalesce_ssL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.run_stopsU), '(@NativeDrvUDefsL.run_stopsUL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.meas_bndU), '(@NativeDrvUDefsL.meas_bndUL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb), '(@NativeDrvDefsL.wr_checkbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@NativeDrvDefsL.DKEEPL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.gbL), '(@NativeDrv6DefsL.gbLL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.anch_eqb), '(@NativeDrvDefsL.anch_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.stopV), '(@stopVL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.sv_atoms_lt), '(@YP06L.sv_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pmV_hints), '(@pmV_hintsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check), '(@NativeDrv6DefsL.pm6_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints), '(@NativeDrvDefsL.free_hintsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check), '(@NativeDrvDefsL.free_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.fnull_check), '(@NativeDrvDefsL.fnull_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rnV_hints), '(@rnV_hintsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check), '(@NativeDrv6DefsL.rn6_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.msV_hints), '(@msV_hintsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.ms6_mi), '(@NativeDrv6DefsL.ms6_miL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.msV_check), '(@msV_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost), '(@NativeDrv5DefsL.wpostL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.ms_chunks), '(@NativeDrv5DefsL.ms_chunksL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mcV_hints), '(@mcV_hintsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.mc6_ci), '(@NativeDrv6DefsL.mc6_ciL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mcV_check), '(@mcV_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.mc_chunks), '(@NativeDrv5DefsL.mc_chunksL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.memcpy0_check), '(@NativeDrv6S2L.memcpy0_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6SDefs.is_zero_rng), '(@NativeDrv6SDefsL.is_zero_rngL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rng6), '(@NativeDrv6DefsL.rng6L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.regs_atoms_lt), '(@YP06L.regs_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.goto_chkW), '(@goto_chkWL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.scan_preV), '(@scan_preVL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.all2), '(@NativeDrvSDefsL.all2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.scan_exit), '(@NativeDrvSDefsL.scan_exitL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.exit_ok), '(@NativeDrvSDefsL.exit_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.exit_stateU), '(@NativeDrvUDefsL.exit_stateUL))]).
Lemma driveW_okL_eq : @driveW_okL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.driveW_ok.
Proof. unfold driveW_okL.
  try rewrite NativeDrvLDefsL.fz_ltL_eq.
  try rewrite NativeDrvDefsL.coalesce_ssL_eq.
  try rewrite NativeDrvUDefsL.run_stopsUL_eq.
  try rewrite NativeDrvUDefsL.meas_bndUL_eq.
  try rewrite NativeDrvDefsL.wr_checkbL_eq.
  try rewrite NativeDrvDefsL.DKEEPL_eq.
  try rewrite NativeDrv6DefsL.gbLL_eq.
  try rewrite NativeDrvDefsL.anch_eqbL_eq.
  try rewrite stopVL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite YP06L.sv_atoms_ltL_eq.
  try rewrite pmV_hintsL_eq.
  try rewrite NativeDrv6DefsL.pm6_checkL_eq.
  try rewrite NativeDrvDefsL.free_hintsL_eq.
  try rewrite NativeDrvDefsL.free_checkL_eq.
  try rewrite NativeDrvDefsL.fnull_checkL_eq.
  try rewrite rnV_hintsL_eq.
  try rewrite NativeDrv6DefsL.rn6_checkL_eq.
  try rewrite msV_hintsL_eq.
  try rewrite NativeDrv6DefsL.ms6_miL_eq.
  try rewrite msV_checkL_eq.
  try rewrite NativeDrv5DefsL.wpostL_eq.
  try rewrite NativeDrv5DefsL.ms_chunksL_eq.
  try rewrite mcV_hintsL_eq.
  try rewrite NativeDrv6DefsL.mc6_ciL_eq.
  try rewrite mcV_checkL_eq.
  try rewrite NativeDrv5DefsL.mc_chunksL_eq.
  try rewrite NativeDrv6S2L.memcpy0_checkL_eq.
  try rewrite NativeDrv6SDefsL.is_zero_rngL_eq.
  try rewrite NativeDrv6DefsL.rng6L_eq.
  try rewrite YP06L.regs_atoms_ltL_eq.
  try rewrite goto_chkWL_eq.
  try rewrite scan_preVL_eq.
  try rewrite NativeDrvSDefsL.all2L_eq.
  try rewrite NativeDrvSDefsL.scan_exitL_eq.
  try rewrite NativeDrvSDefsL.exit_okL_eq.
  try rewrite NativeDrvUDefsL.exit_stateUL_eq.
  reflexivity. Qed.
