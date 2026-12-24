(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeAvSiteL NativeDrv5DefsL NativeDrvDefsL NativePmSiteBL SupportYL01L SupportYL08L YP06L YP0mL.

Definition cond_rngL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.cond_rng)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL))]).
Lemma cond_rngL_eq : @cond_rngL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.cond_rng.
Proof. unfold cond_rngL.
  try rewrite YP0mL.sv_eqbL_eq.
  reflexivity. Qed.

Definition conds_rngL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.conds_rng)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.cond_rng), '(@cond_rngL))]).
Lemma conds_rngL_eq : @conds_rngL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.conds_rng.
Proof. unfold conds_rngL.
  try rewrite cond_rngL_eq.
  reflexivity. Qed.

Definition knock1L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.knock1)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL))]).
Lemma knock1L_eq : @knock1L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.knock1.
Proof. unfold knock1L.
  try rewrite YP0mL.sv_eqbL_eq.
  reflexivity. Qed.

Definition knock_neL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.knock_ne)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.knock1), '(@knock1L))]).
Lemma knock_neL_eq : @knock_neL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.knock_ne.
Proof. unfold knock_neL.
  try rewrite knock1L_eq.
  reflexivity. Qed.

Definition rng6L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rng6)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.len_itv), '(@NativeDrv5DefsL.len_itvL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.conds_rng), '(@conds_rngL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.knock_ne), '(@knock_neL))]).
Lemma rng6L_eq : @rng6L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rng6.
Proof. unfold rng6L.
  try rewrite NativeDrv5DefsL.len_itvL_eq.
  try rewrite conds_rngL_eq.
  try rewrite knock_neL_eq.
  reflexivity. Qed.

Definition lo_ofL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.lo_of)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rng6), '(@rng6L))]).
Lemma lo_ofL_eq : @lo_ofL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.lo_of.
Proof. unfold lo_ofL.
  try rewrite rng6L_eq.
  reflexivity. Qed.

Definition gbLL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.gbL)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.lo_of), '(@lo_ofL))]).
Lemma gbLL_eq : @gbLL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.gbL.
Proof. unfold gbLL.
  try rewrite lo_ofL_eq.
  reflexivity. Qed.

Definition pm6_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.site_check_ks), '(@NativePmSiteBL.site_check_ksL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@NativeDrvDefsL.DKEEPL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.ss_atoms_lt), '(@YP06L.ss_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL08.zero_check), '(@SupportYL08L.zero_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.regs_atoms_lt), '(@YP06L.regs_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.block_sep_check), '(@SupportYL01L.block_sep_checkL))]).
Lemma pm6_checkL_eq : @pm6_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check.
Proof. unfold pm6_checkL.
  try rewrite NativePmSiteBL.site_check_ksL_eq.
  try rewrite NativeDrvDefsL.DKEEPL_eq.
  try rewrite YP06L.ss_atoms_ltL_eq.
  try rewrite SupportYL08L.zero_checkL_eq.
  try rewrite YP06L.regs_atoms_ltL_eq.
  try rewrite SupportYL01L.block_sep_checkL_eq.
  reflexivity. Qed.

Definition rn6_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.site_check_k), '(@NativeAvSiteL.site_check_kL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@NativeDrvDefsL.DKEEPL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.regs_atoms_lt), '(@YP06L.regs_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.block_sep_check), '(@SupportYL01L.block_sep_checkL))]).
Lemma rn6_checkL_eq : @rn6_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check.
Proof. unfold rn6_checkL.
  try rewrite NativeAvSiteL.site_check_kL_eq.
  try rewrite NativeDrvDefsL.DKEEPL_eq.
  try rewrite YP06L.regs_atoms_ltL_eq.
  try rewrite SupportYL01L.block_sep_checkL_eq.
  reflexivity. Qed.

Definition addr_blk6L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.addr_blk6)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rng6), '(@rng6L))]).
Lemma addr_blk6L_eq : @addr_blk6L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.addr_blk6.
Proof. unfold addr_blk6L.
  try rewrite rng6L_eq.
  reflexivity. Qed.

Definition ms6_miL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.ms6_mi)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.lo_of), '(@lo_ofL))]).
Lemma ms6_miL_eq : @ms6_miL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.ms6_mi.
Proof. unfold ms6_miL.
  try rewrite lo_ofL_eq.
  reflexivity. Qed.

Definition same_baseL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.same_base)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rng6), '(@rng6L))]).
Lemma same_baseL_eq : @same_baseL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.same_base.
Proof. unfold same_baseL.
  try rewrite YP0mL.sv_eqbL_eq.
  try rewrite rng6L_eq.
  reflexivity. Qed.

Definition lin_exactL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.lin_exact)
  []).
Lemma lin_exactL_eq : @lin_exactL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.lin_exact.
Proof. reflexivity. Qed.

Definition fitsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.fits)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.same_base), '(@same_baseL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rng6), '(@rng6L));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.lo_of), '(@lo_ofL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.lin_exact), '(@lin_exactL))]).
Lemma fitsL_eq : @fitsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.fits.
Proof. unfold fitsL.
  try rewrite same_baseL_eq.
  try rewrite rng6L_eq.
  try rewrite lo_ofL_eq.
  try rewrite lin_exactL_eq.
  reflexivity. Qed.

Definition mc6_ciL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.mc6_ci)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.lo_of), '(@lo_ofL))]).
Lemma mc6_ciL_eq : @mc6_ciL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.mc6_ci.
Proof. unfold mc6_ciL.
  try rewrite lo_ofL_eq.
  reflexivity. Qed.
