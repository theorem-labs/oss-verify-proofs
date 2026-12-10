(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require DrvDefsL FoldBytesL NativeYL1bL SupportYL01L SupportYL07L YP06L YP0mL.

Definition full0L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.full0)
  []).
Lemma full0L_eq : @full0L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.full0.
Proof. reflexivity. Qed.

Definition coalesceL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.coalesce)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.full0), '(@full0L))]).
Lemma coalesceL_eq : @coalesceL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.coalesce.
Proof. unfold coalesceL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite full0L_eq.
  reflexivity. Qed.

Definition coalesce_ssL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.coalesce_ss)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.coalesce), '(@coalesceL))]).
Lemma coalesce_ssL_eq : @coalesce_ssL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.coalesce_ss.
Proof. unfold coalesce_ssL.
  try rewrite coalesceL_eq.
  reflexivity. Qed.

Definition wr_region_okbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_region_okb)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.wr_region_ok), '(@SupportYL01L.wr_region_okL))]).
Lemma wr_region_okbL_eq : @wr_region_okbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_region_okb.
Proof. unfold wr_region_okbL.
  try rewrite SupportYL01L.wr_region_okL_eq.
  reflexivity. Qed.

Definition wr_checkbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.keep_check), '(@SupportYL01L.keep_checkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.errno_check), '(@SupportYL01L.errno_checkL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_region_okb), '(@wr_region_okbL))]).
Lemma wr_checkbL_eq : @wr_checkbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb.
Proof. unfold wr_checkbL.
  try rewrite SupportYL01L.keep_checkL_eq.
  try rewrite SupportYL01L.errno_checkL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite wr_region_okbL_eq.
  reflexivity. Qed.

Definition DKEEPL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.DrvDefs.DKEEP), '(@DrvDefsL.DKEEPL))]).
Lemma DKEEPL_eq : @DKEEPL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP.
Proof. unfold DKEEPL.
  try rewrite DrvDefsL.DKEEPL_eq.
  reflexivity. Qed.

Definition nzl_eqbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.nzl_eqb)
  []).
Lemma nzl_eqbL_eq : @nzl_eqbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.nzl_eqb.
Proof. reflexivity. Qed.

Definition anch_eqbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.anch_eqb)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.nzl_eqb), '(@nzl_eqbL))]).
Lemma anch_eqbL_eq : @anch_eqbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.anch_eqb.
Proof. unfold anch_eqbL.
  try rewrite nzl_eqbL_eq.
  reflexivity. Qed.

Definition split_slotL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.split_slot)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL07.carve), '(@SupportYL07L.carveL))]).
Lemma split_slotL_eq : @split_slotL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.split_slot.
Proof. unfold split_slotL.
  try rewrite SupportYL07L.carveL_eq.
  reflexivity. Qed.

Definition add_tabsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.add_tabs)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.abs_region_index), '(@SupportYL01L.abs_region_indexL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.add_chunk_at), '(@SupportYL01L.add_chunk_atL))]).
Lemma add_tabsL_eq : @add_tabsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.add_tabs.
Proof. unfold add_tabsL.
  try rewrite SupportYL01L.abs_region_indexL_eq.
  try rewrite SupportYL01L.add_chunk_atL_eq.
  reflexivity. Qed.

Definition pm_hintsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.precall), '(@SupportYL01L.precallL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@DKEEPL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.split_slot), '(@split_slotL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.drv_add_statics), '(@SupportYL01L.drv_add_staticsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.add_tabs), '(@add_tabsL))]).
Lemma pm_hintsL_eq : @pm_hintsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints.
Proof. unfold pm_hintsL.
  try rewrite SupportYL01L.precallL_eq.
  try rewrite DKEEPL_eq.
  try rewrite split_slotL_eq.
  try rewrite SupportYL01L.drv_add_staticsL_eq.
  try rewrite add_tabsL_eq.
  reflexivity. Qed.

Definition free_hintsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.FoldBytes.fold_bytes), '(@FoldBytesL.fold_bytesL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.precall), '(@SupportYL01L.precallL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@DKEEPL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable.YL01.drv_add_statics), '(@SupportYL01L.drv_add_staticsL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.add_tabs), '(@add_tabsL))]).
Lemma free_hintsL_eq : @free_hintsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints.
Proof. unfold free_hintsL.
  try rewrite FoldBytesL.fold_bytesL_eq.
  try rewrite SupportYL01L.precallL_eq.
  try rewrite DKEEPL_eq.
  try rewrite SupportYL01L.drv_add_staticsL_eq.
  try rewrite add_tabsL_eq.
  reflexivity. Qed.

Definition free_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.site_check_hw), '(@NativeYL1bL.site_check_hwL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.DKEEP), '(@DKEEPL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.regs_atoms_lt), '(@YP06L.regs_atoms_ltL))]).
Lemma free_checkL_eq : @free_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check.
Proof. unfold free_checkL.
  try rewrite NativeYL1bL.site_check_hwL_eq.
  try rewrite DKEEPL_eq.
  try rewrite YP06L.regs_atoms_ltL_eq.
  reflexivity. Qed.

Definition fnull_checkL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.fnull_check)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@YP0mL.sv_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.FoldBytes.fold_bytes), '(@FoldBytesL.fold_bytesL))]).
Lemma fnull_checkL_eq : @fnull_checkL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.fnull_check.
Proof. unfold fnull_checkL.
  try rewrite YP0mL.sv_eqbL_eq.
  try rewrite FoldBytesL.fold_bytesL_eq.
  reflexivity. Qed.
