(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for LinuxProcessSemantics.Riscv.Fpu. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require LinuxProcessSemantics.Riscv.Fpu.
Set Default Proof Mode "Classic".

Definition fp_is_nanL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_is_nan)
  []).
Lemma fp_is_nanL_eq : @fp_is_nanL = @LinuxProcessSemantics.Riscv.Fpu.fp_is_nan.
Proof. reflexivity. Qed.

Definition fp_is_snanL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_is_snan)
  []).
Lemma fp_is_snanL_eq : @fp_is_snanL = @LinuxProcessSemantics.Riscv.Fpu.fp_is_snan.
Proof. reflexivity. Qed.

Definition nan_pass1L := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.nan_pass1)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_nan), '(@fp_is_nanL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_snan), '(@fp_is_snanL))]).
Lemma nan_pass1L_eq : @nan_pass1L = @LinuxProcessSemantics.Riscv.Fpu.nan_pass1.
Proof. unfold nan_pass1L.
  try rewrite fp_is_nanL_eq.
  try rewrite fp_is_snanL_eq.
  reflexivity. Qed.

Definition round_auxL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.round_aux)
  []).
Lemma round_auxL_eq : @round_auxL = @LinuxProcessSemantics.Riscv.Fpu.round_aux.
Proof. reflexivity. Qed.

Definition fp_sqrtL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_sqrt)
  [('(@LinuxProcessSemantics.Riscv.Fpu.nan_pass1), '(@nan_pass1L));
   ('(@LinuxProcessSemantics.Riscv.Fpu.round_aux), '(@round_auxL))]).
Lemma fp_sqrtL_eq : @fp_sqrtL = @LinuxProcessSemantics.Riscv.Fpu.fp_sqrt.
Proof. unfold fp_sqrtL.
  try rewrite nan_pass1L_eq.
  try rewrite round_auxL_eq.
  reflexivity. Qed.

Definition fp_classL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_class)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_snan), '(@fp_is_snanL))]).
Lemma fp_classL_eq : @fp_classL = @LinuxProcessSemantics.Riscv.Fpu.fp_class.
Proof. unfold fp_classL.
  try rewrite fp_is_snanL_eq.
  reflexivity. Qed.

Definition round_exactL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.round_exact)
  [('(@LinuxProcessSemantics.Riscv.Fpu.round_aux), '(@round_auxL))]).
Lemma round_exactL_eq : @round_exactL = @LinuxProcessSemantics.Riscv.Fpu.round_exact.
Proof. unfold round_exactL.
  try rewrite round_auxL_eq.
  reflexivity. Qed.

Definition fp_convertL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_convert)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_nan), '(@fp_is_nanL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.round_exact), '(@round_exactL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_snan), '(@fp_is_snanL))]).
Lemma fp_convertL_eq : @fp_convertL = @LinuxProcessSemantics.Riscv.Fpu.fp_convert.
Proof. unfold fp_convertL.
  try rewrite fp_is_nanL_eq.
  try rewrite round_exactL_eq.
  try rewrite fp_is_snanL_eq.
  reflexivity. Qed.

Definition fp_to_intL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_to_int)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_nan), '(@fp_is_nanL))]).
Lemma fp_to_intL_eq : @fp_to_intL = @LinuxProcessSemantics.Riscv.Fpu.fp_to_int.
Proof. unfold fp_to_intL.
  try rewrite fp_is_nanL_eq.
  reflexivity. Qed.

Definition round_scaledL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.round_scaled)
  [('(@LinuxProcessSemantics.Riscv.Fpu.round_exact), '(@round_exactL))]).
Lemma round_scaledL_eq : @round_scaledL = @LinuxProcessSemantics.Riscv.Fpu.round_scaled.
Proof. unfold round_scaledL.
  try rewrite round_exactL_eq.
  reflexivity. Qed.

Definition fp_of_intL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_of_int)
  [('(@LinuxProcessSemantics.Riscv.Fpu.round_scaled), '(@round_scaledL))]).
Lemma fp_of_intL_eq : @fp_of_intL = @LinuxProcessSemantics.Riscv.Fpu.fp_of_int.
Proof. unfold fp_of_intL.
  try rewrite round_scaledL_eq.
  reflexivity. Qed.

Definition nan_pass2L := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.nan_pass2)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_nan), '(@fp_is_nanL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_snan), '(@fp_is_snanL))]).
Lemma nan_pass2L_eq : @nan_pass2L = @LinuxProcessSemantics.Riscv.Fpu.nan_pass2.
Proof. unfold nan_pass2L.
  try rewrite fp_is_nanL_eq.
  try rewrite fp_is_snanL_eq.
  reflexivity. Qed.

Definition fp_addL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_add)
  [('(@LinuxProcessSemantics.Riscv.Fpu.nan_pass2), '(@nan_pass2L));
   ('(@LinuxProcessSemantics.Riscv.Fpu.round_scaled), '(@round_scaledL))]).
Lemma fp_addL_eq : @fp_addL = @LinuxProcessSemantics.Riscv.Fpu.fp_add.
Proof. unfold fp_addL.
  try rewrite nan_pass2L_eq.
  try rewrite round_scaledL_eq.
  reflexivity. Qed.

Definition fp_subL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_sub)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_add), '(@fp_addL))]).
Lemma fp_subL_eq : @fp_subL = @LinuxProcessSemantics.Riscv.Fpu.fp_sub.
Proof. unfold fp_subL.
  try rewrite fp_addL_eq.
  reflexivity. Qed.

Definition fp_mulL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_mul)
  [('(@LinuxProcessSemantics.Riscv.Fpu.nan_pass2), '(@nan_pass2L));
   ('(@LinuxProcessSemantics.Riscv.Fpu.round_exact), '(@round_exactL))]).
Lemma fp_mulL_eq : @fp_mulL = @LinuxProcessSemantics.Riscv.Fpu.fp_mul.
Proof. unfold fp_mulL.
  try rewrite nan_pass2L_eq.
  try rewrite round_exactL_eq.
  reflexivity. Qed.

Definition fp_divL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_div)
  [('(@LinuxProcessSemantics.Riscv.Fpu.nan_pass2), '(@nan_pass2L));
   ('(@LinuxProcessSemantics.Riscv.Fpu.round_aux), '(@round_auxL))]).
Lemma fp_divL_eq : @fp_divL = @LinuxProcessSemantics.Riscv.Fpu.fp_div.
Proof. unfold fp_divL.
  try rewrite nan_pass2L_eq.
  try rewrite round_auxL_eq.
  reflexivity. Qed.

Definition fp_minmaxL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_minmax)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_snan), '(@fp_is_snanL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_nan), '(@fp_is_nanL))]).
Lemma fp_minmaxL_eq : @fp_minmaxL = @LinuxProcessSemantics.Riscv.Fpu.fp_minmax.
Proof. unfold fp_minmaxL.
  try rewrite fp_is_snanL_eq.
  try rewrite fp_is_nanL_eq.
  reflexivity. Qed.

Definition fp_eqL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_eq)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_snan), '(@fp_is_snanL))]).
Lemma fp_eqL_eq : @fp_eqL = @LinuxProcessSemantics.Riscv.Fpu.fp_eq.
Proof. unfold fp_eqL.
  try rewrite fp_is_snanL_eq.
  reflexivity. Qed.

Definition fp_ltL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_lt)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_nan), '(@fp_is_nanL))]).
Lemma fp_ltL_eq : @fp_ltL = @LinuxProcessSemantics.Riscv.Fpu.fp_lt.
Proof. unfold fp_ltL.
  try rewrite fp_is_nanL_eq.
  reflexivity. Qed.

Definition fp_leL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_le)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_nan), '(@fp_is_nanL))]).
Lemma fp_leL_eq : @fp_leL = @LinuxProcessSemantics.Riscv.Fpu.fp_le.
Proof. unfold fp_leL.
  try rewrite fp_is_nanL_eq.
  reflexivity. Qed.

Definition nan_pass3L := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.nan_pass3)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_nan), '(@fp_is_nanL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_snan), '(@fp_is_snanL))]).
Lemma nan_pass3L_eq : @nan_pass3L = @LinuxProcessSemantics.Riscv.Fpu.nan_pass3.
Proof. unfold nan_pass3L.
  try rewrite fp_is_nanL_eq.
  try rewrite fp_is_snanL_eq.
  reflexivity. Qed.

Definition fp_fmaL := ltac2:(sibling '(@LinuxProcessSemantics.Riscv.Fpu.fp_fma)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_is_nan), '(@fp_is_nanL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.nan_pass3), '(@nan_pass3L));
   ('(@LinuxProcessSemantics.Riscv.Fpu.round_scaled), '(@round_scaledL))]).
Lemma fp_fmaL_eq : @fp_fmaL = @LinuxProcessSemantics.Riscv.Fpu.fp_fma.
Proof. unfold fp_fmaL.
  try rewrite fp_is_nanL_eq.
  try rewrite nan_pass3L_eq.
  try rewrite round_scaledL_eq.
  reflexivity. Qed.
