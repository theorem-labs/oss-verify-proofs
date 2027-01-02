(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeDrv5DefsL NativeDrv6DefsL NativeDrv6S2L NativeDrv6SDefsL NativeDrvDefsL NativeDrvLDefsL NativeDrvPDefsL NativeDrvSDefsL NativeDrvUDefsL NativeDrvWDefsL YP06L.

Definition driveUL_ok := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU.driveU_ok)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.fz_lt), '(@NativeDrvLDefsL.fz_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.coalesce_ss), '(@NativeDrvDefsL.coalesce_ssL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb), '(@NativeDrvDefsL.wr_checkbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@NativeDrvDefsL.DKEEPL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.gbL), '(@NativeDrv6DefsL.gbLL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.anch_eqb), '(@NativeDrvDefsL.anch_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.stopV), '(@NativeDrvWDefsL.stopVL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.sv_atoms_lt), '(@YP06L.sv_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pmV_hints), '(@NativeDrvWDefsL.pmV_hintsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check), '(@NativeDrv6DefsL.pm6_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints), '(@NativeDrvDefsL.free_hintsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check), '(@NativeDrvDefsL.free_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.fnull_check), '(@NativeDrvDefsL.fnull_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rnV_hints), '(@NativeDrvWDefsL.rnV_hintsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check), '(@NativeDrv6DefsL.rn6_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.msV_hints), '(@NativeDrvWDefsL.msV_hintsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.ms6_mi), '(@NativeDrv6DefsL.ms6_miL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.msV_check), '(@NativeDrvWDefsL.msV_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost), '(@NativeDrv5DefsL.wpostL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.ms_chunks), '(@NativeDrv5DefsL.ms_chunksL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.mcP_hints), '(@NativeDrvPDefsL.mcP_hintsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.mc6_ci), '(@NativeDrv6DefsL.mc6_ciL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.mcP_check), '(@NativeDrvPDefsL.mcP_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.mc_chunks), '(@NativeDrv5DefsL.mc_chunksL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.memcpy0_check), '(@NativeDrv6S2L.memcpy0_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6SDefs.is_zero_rng), '(@NativeDrv6SDefsL.is_zero_rngL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rng6), '(@NativeDrv6DefsL.rng6L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.regs_atoms_lt), '(@YP06L.regs_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.pl_fixed), '(@NativeDrvPDefsL.pl_fixedL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.scan_preP), '(@NativeDrvPDefsL.scan_prePL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.all2), '(@NativeDrvSDefsL.all2L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.exit_ok), '(@NativeDrvSDefsL.exit_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.exit_stateU), '(@NativeDrvUDefsL.exit_stateUL))]).
Lemma driveUL_ok_eq : @driveUL_ok = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU.driveU_ok.
Proof. unfold driveUL_ok.
  try rewrite NativeDrvLDefsL.fz_ltL_eq.
  try rewrite NativeDrvDefsL.coalesce_ssL_eq.
  try rewrite NativeDrvDefsL.wr_checkbL_eq.
  try rewrite NativeDrvDefsL.DKEEPL_eq.
  try rewrite NativeDrv6DefsL.gbLL_eq.
  try rewrite NativeDrvDefsL.anch_eqbL_eq.
  try rewrite NativeDrvWDefsL.stopVL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite YP06L.sv_atoms_ltL_eq.
  try rewrite NativeDrvWDefsL.pmV_hintsL_eq.
  try rewrite NativeDrv6DefsL.pm6_checkL_eq.
  try rewrite NativeDrvDefsL.free_hintsL_eq.
  try rewrite NativeDrvDefsL.free_checkL_eq.
  try rewrite NativeDrvDefsL.fnull_checkL_eq.
  try rewrite NativeDrvWDefsL.rnV_hintsL_eq.
  try rewrite NativeDrv6DefsL.rn6_checkL_eq.
  try rewrite NativeDrvWDefsL.msV_hintsL_eq.
  try rewrite NativeDrv6DefsL.ms6_miL_eq.
  try rewrite NativeDrvWDefsL.msV_checkL_eq.
  try rewrite NativeDrv5DefsL.wpostL_eq.
  try rewrite NativeDrv5DefsL.ms_chunksL_eq.
  try rewrite NativeDrvPDefsL.mcP_hintsL_eq.
  try rewrite NativeDrv6DefsL.mc6_ciL_eq.
  try rewrite NativeDrvPDefsL.mcP_checkL_eq.
  try rewrite NativeDrv5DefsL.mc_chunksL_eq.
  try rewrite NativeDrv6S2L.memcpy0_checkL_eq.
  try rewrite NativeDrv6SDefsL.is_zero_rngL_eq.
  try rewrite NativeDrv6DefsL.rng6L_eq.
  try rewrite YP06L.regs_atoms_ltL_eq.
  try rewrite NativeDrvPDefsL.pl_fixedL_eq.
  try rewrite NativeDrvPDefsL.scan_prePL_eq.
  try rewrite NativeDrvSDefsL.all2L_eq.
  try rewrite NativeDrvSDefsL.exit_okL_eq.
  try rewrite NativeDrvUDefsL.exit_stateUL_eq.
  reflexivity. Qed.
