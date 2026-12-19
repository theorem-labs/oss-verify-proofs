(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require LpsFpuL.

Definition fpop1_beqL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop1_beq)
  []).
Lemma fpop1_beqL_eq : @fpop1_beqL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop1_beq.
Proof. reflexivity. Qed.

Definition fpop2_beqL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop2_beq)
  []).
Lemma fpop2_beqL_eq : @fpop2_beqL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop2_beq.
Proof. reflexivity. Qed.

Definition fpop3_beqL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop3_beq)
  []).
Lemma fpop3_beqL_eq : @fpop3_beqL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop3_beq.
Proof. reflexivity. Qed.

Definition sv_eqbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop1_beq), '(@fpop1_beqL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop2_beq), '(@fpop2_beqL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop3_beq), '(@fpop3_beqL))]).
Lemma sv_eqbL_eq : @sv_eqbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb.
Proof. unfold sv_eqbL.
  try rewrite fpop1_beqL_eq.
  try rewrite fpop2_beqL_eq.
  try rewrite fpop3_beqL_eq.
  reflexivity. Qed.

Definition sv_rangeL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_range)
  []).
Lemma sv_rangeL_eq : @sv_rangeL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_range.
Proof. reflexivity. Qed.

Definition cond_assumedL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.cond_assumed)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@sv_eqbL))]).
Lemma cond_assumedL_eq : @cond_assumedL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.cond_assumed.
Proof. unfold cond_assumedL.
  try rewrite sv_eqbL_eq.
  reflexivity. Qed.

Definition ranges_disjointL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.ranges_disjoint)
  []).
Lemma ranges_disjointL_eq : @ranges_disjointL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.ranges_disjoint.
Proof. reflexivity. Qed.

Definition decide_eqL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.decide_eq)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@sv_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.ranges_disjoint), '(@ranges_disjointL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_range), '(@sv_rangeL))]).
Lemma decide_eqL_eq : @decide_eqL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.decide_eq.
Proof. unfold decide_eqL.
  try rewrite sv_eqbL_eq.
  try rewrite ranges_disjointL_eq.
  try rewrite sv_rangeL_eq.
  reflexivity. Qed.

Definition decide_ltuL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.decide_ltu)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@sv_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_range), '(@sv_rangeL))]).
Lemma decide_ltuL_eq : @decide_ltuL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.decide_ltu.
Proof. unfold decide_ltuL.
  try rewrite sv_eqbL_eq.
  try rewrite sv_rangeL_eq.
  reflexivity. Qed.

Definition decide_ltsL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.decide_lts)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@sv_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_range), '(@sv_rangeL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.decide_ltu), '(@decide_ltuL))]).
Lemma decide_ltsL_eq : @decide_ltsL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.decide_lts.
Proof. unfold decide_ltsL.
  try rewrite sv_eqbL_eq.
  try rewrite sv_rangeL_eq.
  try rewrite decide_ltuL_eq.
  reflexivity. Qed.

Definition fcvt_denotL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fcvt_denot)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_convert), '(@LpsFpuL.fp_convertL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_to_int), '(@LpsFpuL.fp_to_intL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_of_int), '(@LpsFpuL.fp_of_intL))]).
Lemma fcvt_denotL_eq : @fcvt_denotL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fcvt_denot.
Proof. unfold fcvt_denotL.
  try rewrite LpsFpuL.fp_convertL_eq.
  try rewrite LpsFpuL.fp_to_intL_eq.
  try rewrite LpsFpuL.fp_of_intL_eq.
  reflexivity. Qed.

Definition fpop1_denotL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop1_denot)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_sqrt), '(@LpsFpuL.fp_sqrtL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_class), '(@LpsFpuL.fp_classL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fcvt_denot), '(@fcvt_denotL))]).
Lemma fpop1_denotL_eq : @fpop1_denotL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop1_denot.
Proof. unfold fpop1_denotL.
  try rewrite LpsFpuL.fp_sqrtL_eq.
  try rewrite LpsFpuL.fp_classL_eq.
  try rewrite fcvt_denotL_eq.
  reflexivity. Qed.

Definition fari_semL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fari_sem)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_add), '(@LpsFpuL.fp_addL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_sub), '(@LpsFpuL.fp_subL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_mul), '(@LpsFpuL.fp_mulL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_div), '(@LpsFpuL.fp_divL))]).
Lemma fari_semL_eq : @fari_semL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fari_sem.
Proof. unfold fari_semL.
  try rewrite LpsFpuL.fp_addL_eq.
  try rewrite LpsFpuL.fp_subL_eq.
  try rewrite LpsFpuL.fp_mulL_eq.
  try rewrite LpsFpuL.fp_divL_eq.
  reflexivity. Qed.

Definition fcmp_semL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fcmp_sem)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_eq), '(@LpsFpuL.fp_eqL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_lt), '(@LpsFpuL.fp_ltL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_le), '(@LpsFpuL.fp_leL))]).
Lemma fcmp_semL_eq : @fcmp_semL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fcmp_sem.
Proof. unfold fcmp_semL.
  try rewrite LpsFpuL.fp_eqL_eq.
  try rewrite LpsFpuL.fp_ltL_eq.
  try rewrite LpsFpuL.fp_leL_eq.
  reflexivity. Qed.

Definition fpop2_denotL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop2_denot)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fari_sem), '(@fari_semL));
   ('(@LinuxProcessSemantics.Riscv.Fpu.fp_minmax), '(@LpsFpuL.fp_minmaxL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fcmp_sem), '(@fcmp_semL))]).
Lemma fpop2_denotL_eq : @fpop2_denotL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop2_denot.
Proof. unfold fpop2_denotL.
  try rewrite fari_semL_eq.
  try rewrite LpsFpuL.fp_minmaxL_eq.
  try rewrite fcmp_semL_eq.
  reflexivity. Qed.

Definition fpop3_denotL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop3_denot)
  [('(@LinuxProcessSemantics.Riscv.Fpu.fp_fma), '(@LpsFpuL.fp_fmaL))]).
Lemma fpop3_denotL_eq : @fpop3_denotL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop3_denot.
Proof. unfold fpop3_denotL.
  try rewrite LpsFpuL.fp_fmaL_eq.
  reflexivity. Qed.

Definition sv_denotL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_denot)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop1_denot), '(@fpop1_denotL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop2_denot), '(@fpop2_denotL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.fpop3_denot), '(@fpop3_denotL))]).
Lemma sv_denotL_eq : @sv_denotL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_denot.
Proof. unfold sv_denotL.
  try rewrite fpop1_denotL_eq.
  try rewrite fpop2_denotL_eq.
  try rewrite fpop3_denotL_eq.
  reflexivity. Qed.

Definition s_and_ptrL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.s_and_ptr)
  []).
Lemma s_and_ptrL_eq : @s_and_ptrL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.s_and_ptr.
Proof. reflexivity. Qed.

Definition s_aluL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.s_alu)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.s_and_ptr), '(@s_and_ptrL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.decide_ltu), '(@decide_ltuL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.decide_lts), '(@decide_ltsL))]).
Lemma s_aluL_eq : @s_aluL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.s_alu.
Proof. unfold s_aluL.
  try rewrite s_and_ptrL_eq.
  try rewrite decide_ltuL_eq.
  try rewrite decide_ltsL_eq.
  reflexivity. Qed.

Definition alias_lookupL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.alias_lookup)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_eqb), '(@sv_eqbL))]).
Lemma alias_lookupL_eq : @alias_lookupL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.alias_lookup.
Proof. unfold alias_lookupL.
  try rewrite sv_eqbL_eq.
  reflexivity. Qed.
