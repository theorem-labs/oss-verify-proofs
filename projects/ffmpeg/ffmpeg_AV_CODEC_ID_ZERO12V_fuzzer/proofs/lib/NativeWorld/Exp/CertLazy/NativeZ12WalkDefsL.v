(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeZERO12VShortCheckL NativeDrvJ2DefsL NativeDrvJ2EntL NativeDrvJ2LDefsL NativeDrvJCDefsL NativeDrvLRDefsL NativeDrvPDefsL NativeDrvUDefsL DrvUL NativeDrvWDefsL GhostRenL NativeZ12CheckL.

Definition z12_drvL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_drv)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU.driveU_ok), '(@DrvUL.driveUL_ok));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.goto_chkR), '(@GhostRenL.goto_chkRL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.call_chk), '(@NativeDrvJCDefsL.call_chkL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.RULES_Z12X), '(@NativeZ12CheckL.RULES_Z12XL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2LDefs.leafJ), '(@NativeDrvJ2LDefsL.leafJL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Defs.runJ), '(@NativeDrvJ2DefsL.runJL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.run_stopsU), '(@NativeDrvUDefsL.run_stopsUL))]).
Lemma z12_drvL_eq : @z12_drvL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_drv.
Proof. unfold z12_drvL.
  try rewrite DrvUL.driveUL_ok_eq.
  try rewrite GhostRenL.goto_chkRL_eq.
  try rewrite NativeDrvJCDefsL.call_chkL_eq.
  try rewrite NativeZ12CheckL.RULES_Z12XL_eq.
  try rewrite NativeDrvJ2LDefsL.leafJL_eq.
  try rewrite NativeDrvJ2DefsL.runJL_eq.
  try rewrite NativeDrvUDefsL.run_stopsUL_eq.
  reflexivity. Qed.

Definition z12_walk_onL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_walk_on)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_drv), '(@z12_drvL))]).
Lemma z12_walk_onL_eq : @z12_walk_onL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_walk_on.
Proof. unfold z12_walk_onL.
  try rewrite z12_drvL_eq.
  reflexivity. Qed.

Definition entry_onAL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.entry_onA)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_walk_on), '(@z12_walk_onL))]).
Lemma entry_onAL_eq : @entry_onAL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.entry_onA.
Proof. unfold entry_onAL.
  try rewrite z12_walk_onL_eq.
  reflexivity. Qed.

Definition z12_growL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_grow)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.p_z12), '(@NativeZ12CheckL.p_z12L))]).
Lemma z12_growL_eq : @z12_growL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_grow.
Proof. unfold z12_growL.
  try rewrite NativeZ12CheckL.p_z12L_eq.
  reflexivity. Qed.

Definition sideAL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.sideA)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJCDefs.certLRC_ok), '(@NativeDrvJCDefsL.certLRC_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_grow), '(@z12_growL))]).
Lemma sideAL_eq : @sideAL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.sideA.
Proof. unfold sideAL.
  try rewrite NativeDrvJCDefsL.certLRC_okL_eq.
  try rewrite z12_growL_eq.
  reflexivity. Qed.

Definition z12_short_onL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_short_on)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortCheck.short_ok), '(@NativeZERO12VShortCheckL.short_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2LDefs.leafJ), '(@NativeDrvJ2LDefsL.leafJL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.RULES_Z12X), '(@NativeZ12CheckL.RULES_Z12XL))]).
Lemma z12_short_onL_eq : @z12_short_onL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_short_on.
Proof. unfold z12_short_onL.
  try rewrite NativeZERO12VShortCheckL.short_okL_eq.
  try rewrite NativeDrvJ2LDefsL.leafJL_eq.
  try rewrite NativeZ12CheckL.RULES_Z12XL_eq.
  reflexivity. Qed.

Definition z12_empty_onL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_empty_on)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.driveW_ok), '(@NativeDrvWDefsL.driveW_okL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.leafP), '(@NativeDrvPDefsL.leafPL))]).
Lemma z12_empty_onL_eq : @z12_empty_onL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_empty_on.
Proof. unfold z12_empty_onL.
  try rewrite NativeDrvWDefsL.driveW_okL_eq.
  try rewrite NativeDrvPDefsL.leafPL_eq.
  reflexivity. Qed.

Definition z12_zero_sideL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_zero_side)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLRDefs.certLR_ok), '(@NativeDrvLRDefsL.certLR_okL))]).
Lemma z12_zero_sideL_eq : @z12_zero_sideL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_zero_side.
Proof. unfold z12_zero_sideL.
  try rewrite NativeDrvLRDefsL.certLR_okL_eq.
  reflexivity. Qed.

Definition first_startAL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.first_startA)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Ent.p_entryJ), '(@NativeDrvJ2EntL.p_entryJL))]).
Lemma first_startAL_eq : @first_startAL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.first_startA.
Proof. unfold first_startAL.
  try rewrite NativeDrvJ2EntL.p_entryJL_eq.
  reflexivity. Qed.

Definition later_startAL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.later_startA)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Ent.p_entryJ), '(@NativeDrvJ2EntL.p_entryJL))]).
Lemma later_startAL_eq : @later_startAL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.later_startA.
Proof. unfold later_startAL.
  try rewrite NativeDrvJ2EntL.p_entryJL_eq.
  reflexivity. Qed.

Definition heads_onAL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.heads_onA)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_walk_on), '(@z12_walk_onL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.sideA), '(@sideAL))]).
Lemma heads_onAL_eq : @heads_onAL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.heads_onA.
Proof. unfold heads_onAL.
  try rewrite z12_walk_onL_eq.
  try rewrite sideAL_eq.
  reflexivity. Qed.
