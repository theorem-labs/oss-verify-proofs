(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require NativeZ12WalkDefsL.

Definition v_entryL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.v_entry)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.entry_onA), '(@NativeZ12WalkDefsL.entry_onAL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.sideA), '(@NativeZ12WalkDefsL.sideAL))]).
Lemma v_entryL_eq : @v_entryL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.v_entry.
Proof. unfold v_entryL.
  try rewrite NativeZ12WalkDefsL.entry_onAL_eq.
  try rewrite NativeZ12WalkDefsL.sideAL_eq.
  reflexivity. Qed.

Definition v_heldL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.v_held)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_walk_on), '(@NativeZ12WalkDefsL.z12_walk_onL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.sideA), '(@NativeZ12WalkDefsL.sideAL))]).
Lemma v_heldL_eq : @v_heldL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.v_held.
Proof. unfold v_heldL.
  try rewrite NativeZ12WalkDefsL.z12_walk_onL_eq.
  try rewrite NativeZ12WalkDefsL.sideAL_eq.
  reflexivity. Qed.

Definition v_short_entryL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.v_short_entry)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_short_on), '(@NativeZ12WalkDefsL.z12_short_onL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.sideA), '(@NativeZ12WalkDefsL.sideAL))]).
Lemma v_short_entryL_eq : @v_short_entryL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.v_short_entry.
Proof. unfold v_short_entryL.
  try rewrite NativeZ12WalkDefsL.z12_short_onL_eq.
  try rewrite NativeZ12WalkDefsL.sideAL_eq.
  reflexivity. Qed.

Definition v_short_bodyL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.v_short_body)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_short_on), '(@NativeZ12WalkDefsL.z12_short_onL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.sideA), '(@NativeZ12WalkDefsL.sideAL))]).
Lemma v_short_bodyL_eq : @v_short_bodyL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.v_short_body.
Proof. unfold v_short_bodyL.
  try rewrite NativeZ12WalkDefsL.z12_short_onL_eq.
  try rewrite NativeZ12WalkDefsL.sideAL_eq.
  reflexivity. Qed.

Definition v_emptyL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.v_empty)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_empty_on), '(@NativeZ12WalkDefsL.z12_empty_onL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.Z12WalkDefs.z12_zero_side), '(@NativeZ12WalkDefsL.z12_zero_sideL))]).
Lemma v_emptyL_eq : @v_emptyL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition.ZERO12VVerdictDefs.v_empty.
Proof. unfold v_emptyL.
  try rewrite NativeZ12WalkDefsL.z12_empty_onL_eq.
  try rewrite NativeZ12WalkDefsL.z12_zero_sideL_eq.
  reflexivity. Qed.
