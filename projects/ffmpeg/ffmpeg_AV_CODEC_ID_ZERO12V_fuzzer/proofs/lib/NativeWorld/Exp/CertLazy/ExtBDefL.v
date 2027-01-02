(* SPDX-License-Identifier: MIT *)
(* Additive short-circuit bodies for OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef. *)
From Ltac2 Require Import Ltac2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require Import LazyBody.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.
Set Default Proof Mode "Classic".
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CertLazy Require ExtLinL ExtLoopL ExtMemL LoopCovL LoopXL LpsDecodeCL StepXL YP06L YP09L YP0eL YP0mL.

Definition nwL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.nw)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLin.lin_le), '(@ExtLinL.lin_leL))]).
Lemma nwL_eq : @nwL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.nw.
Proof. unfold nwL.
  try rewrite ExtLinL.lin_leL_eq.
  reflexivity. Qed.

Definition cond_linL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.cond_lin)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.nw), '(@nwL))]).
Lemma cond_linL_eq : @cond_linL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.cond_lin.
Proof. unfold cond_linL.
  try rewrite nwL_eq.
  reflexivity. Qed.

Definition alias_linL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.alias_lin)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.nw), '(@nwL))]).
Lemma alias_linL_eq : @alias_linL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.alias_lin.
Proof. unfold alias_linL.
  try rewrite nwL_eq.
  reflexivity. Qed.

Definition lf_allL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lf_all)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.cond_lin), '(@cond_linL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.alias_lin), '(@alias_linL))]).
Lemma lf_allL_eq : @lf_allL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lf_all.
Proof. unfold lf_allL.
  try rewrite cond_linL_eq.
  try rewrite alias_linL_eq.
  reflexivity. Qed.

Definition dcovL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.dcov)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLin.lsubst), '(@ExtLinL.lsubstL));
   ('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLin.lin_le), '(@ExtLinL.lin_leL))]).
Lemma dcovL_eq : @dcovL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.dcov.
Proof. unfold dcovL.
  try rewrite ExtLinL.lsubstL_eq.
  try rewrite LazyBody.existsbL_eq.
  try rewrite ExtLinL.lin_leL_eq.
  reflexivity. Qed.

Definition zl_eqbL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.zl_eqb)
  []).
Lemma zl_eqbL_eq : @zl_eqbL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.zl_eqb.
Proof. reflexivity. Qed.

Definition wsub1L := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.wsub1)
  []).
Lemma wsub1L_eq : @wsub1L = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.wsub1.
Proof. reflexivity. Qed.

Definition svcL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.svc)
  []).
Lemma svcL_eq : @svcL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.svc.
Proof. reflexivity. Qed.

Definition cond_falseL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.cond_false)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.svc), '(@svcL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0m.sv_denot), '(@YP0mL.sv_denotL))]).
Lemma cond_falseL_eq : @cond_falseL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.cond_false.
Proof. unfold cond_falseL.
  try rewrite svcL_eq.
  try rewrite YP0mL.sv_denotL_eq.
  reflexivity. Qed.

Definition pt_absL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.pt_abs)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.wsub1), '(@wsub1L));
   ('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.cond_false), '(@cond_falseL))]).
Lemma pt_absL_eq : @pt_absL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.pt_abs.
Proof. unfold pt_absL.
  try rewrite wsub1L_eq.
  try rewrite LazyBody.existsbL_eq.
  try rewrite cond_falseL_eq.
  reflexivity. Qed.

Definition ncoverL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.ncover)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLin.lin_le), '(@ExtLinL.lin_leL));
   ('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.zl_eqb), '(@zl_eqbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.pt_abs), '(@pt_absL))]).
Lemma ncoverL_eq : @ncoverL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.ncover.
Proof. unfold ncoverL.
  try rewrite ExtLinL.lin_leL_eq.
  try rewrite LazyBody.existsbL_eq.
  try rewrite zl_eqbL_eq.
  try rewrite pt_absL_eq.
  reflexivity. Qed.

Definition ncovL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.ncov)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLin.lsubst), '(@ExtLinL.lsubstL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.ncover), '(@ncoverL))]).
Lemma ncovL_eq : @ncovL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.ncov.
Proof. unfold ncovL.
  try rewrite ExtLinL.lsubstL_eq.
  try rewrite ncoverL_eq.
  reflexivity. Qed.

Definition bcoversL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.bcovers)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lf_all), '(@lf_allL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLoop.ss_coversA), '(@ExtLoopL.ss_coversAL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLoop.x_cov), '(@ExtLoopL.x_covL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.dcov), '(@dcovL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.ncov), '(@ncovL))]).
Lemma bcoversL_eq : @bcoversL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.bcovers.
Proof. unfold bcoversL.
  try rewrite lf_allL_eq.
  try rewrite ExtLoopL.ss_coversAL_eq.
  try rewrite ExtLoopL.x_covL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite dcovL_eq.
  try rewrite ncovL_eq.
  reflexivity. Qed.

Definition lin_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lin_lt)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL))]).
Lemma lin_ltL_eq : @lin_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lin_lt.
Proof. unfold lin_ltL.
  try rewrite LazyBody.forallbL_eq.
  reflexivity. Qed.

Definition bmeas_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.bmeas_lt)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.sv_atoms_lt), '(@YP06L.sv_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lin_lt), '(@lin_ltL))]).
Lemma bmeas_ltL_eq : @bmeas_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.bmeas_lt.
Proof. unfold bmeas_ltL.
  try rewrite YP06L.sv_atoms_ltL_eq.
  try rewrite lin_ltL_eq.
  reflexivity. Qed.

Definition predictLL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.predictL)
  [('(@LinuxProcessSemantics.Riscv.DecodeC.decode_any), '(@LpsDecodeCL.decode_anyL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP0e.s_alu2), '(@YP0eL.s_alu2L))]).
Lemma predictLL_eq : @predictLL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.predictL.
Proof. unfold predictLL.
  try rewrite LpsDecodeCL.decode_anyL_eq.
  try rewrite YP0eL.s_alu2L_eq.
  reflexivity. Qed.

Definition plainBL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.plainB)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtMem.sym_stepE), '(@ExtMemL.sym_stepEL))]).
Lemma plainBL_eq : @plainBL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.plainB.
Proof. unfold plainBL.
  try rewrite ExtMemL.sym_stepEL_eq.
  reflexivity. Qed.

Definition dfindL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.dfind)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLin.lin_le), '(@ExtLinL.lin_leL))]).
Lemma dfindL_eq : @dfindL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.dfind.
Proof. unfold dfindL.
  try rewrite ExtLinL.lin_leL_eq.
  reflexivity. Qed.

Definition x_atoms_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.x_atoms_lt)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lin_lt), '(@lin_ltL))]).
Lemma x_atoms_ltL_eq : @x_atoms_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.x_atoms_lt.
Proof. unfold x_atoms_ltL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite lin_ltL_eq.
  reflexivity. Qed.

Definition b_atoms_ltL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.b_atoms_lt)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.x_atoms_lt), '(@x_atoms_ltL));
   ('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lin_lt), '(@lin_ltL))]).
Lemma b_atoms_ltL_eq : @b_atoms_ltL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.b_atoms_lt.
Proof. unfold b_atoms_ltL.
  try rewrite x_atoms_ltL_eq.
  try rewrite LazyBody.forallbL_eq.
  try rewrite lin_ltL_eq.
  reflexivity. Qed.

Definition sym_stepBL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.sym_stepB)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.predictL), '(@predictLL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.plainB), '(@plainBL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP09.find_region), '(@YP09L.find_regionL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.dfind), '(@dfindL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lf_all), '(@lf_allL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.YP06.ss_atoms_ltF), '(@YP06L.ss_atoms_ltFL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.b_atoms_lt), '(@b_atoms_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.StepX.sym_stepX), '(@StepXL.sym_stepXL))]).
Lemma sym_stepBL_eq : @sym_stepBL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.sym_stepB.
Proof. unfold sym_stepBL.
  try rewrite predictLL_eq.
  try rewrite plainBL_eq.
  try rewrite YP09L.find_regionL_eq.
  try rewrite dfindL_eq.
  try rewrite lf_allL_eq.
  try rewrite YP06L.ss_atoms_ltFL_eq.
  try rewrite b_atoms_ltL_eq.
  try rewrite StepXL.sym_stepXL_eq.
  reflexivity. Qed.

Definition run_stopsBL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.run_stopsB)
  [('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.sym_stepB), '(@sym_stepBL))]).
Lemma run_stopsBL_eq : @run_stopsBL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.run_stopsB.
Proof. unfold run_stopsBL.
  try rewrite LazyBody.existsbL_eq.
  try rewrite sym_stepBL_eq.
  reflexivity. Qed.

Definition exploreBL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.exploreB)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.sym_stepB), '(@sym_stepBL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.run_stopsB), '(@run_stopsBL))]).
Lemma exploreBL_eq : @exploreBL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.exploreB.
Proof. unfold exploreBL.
  try rewrite sym_stepBL_eq.
  try rewrite run_stopsBL_eq.
  reflexivity. Qed.

Definition bmeas_decL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.bmeas_dec)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopX.meas_dec), '(@LoopXL.meas_decL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLin.lsubst), '(@ExtLinL.lsubstL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtLin.lin_le), '(@ExtLinL.lin_leL))]).
Lemma bmeas_decL_eq : @bmeas_decL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.bmeas_dec.
Proof. unfold bmeas_decL.
  try rewrite LoopXL.meas_decL_eq.
  try rewrite ExtLinL.lsubstL_eq.
  try rewrite ExtLinL.lin_leL_eq.
  reflexivity. Qed.

Definition back_okBL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.back_okB)
  [('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.LoopCov.mk_ren), '(@LoopCovL.mk_renL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.bcovers), '(@bcoversL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.bmeas_dec), '(@bmeas_decL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.lf_all), '(@lf_allL))]).
Lemma back_okBL_eq : @back_okBL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.back_okB.
Proof. unfold back_okBL.
  try rewrite LoopCovL.mk_renL_eq.
  try rewrite bcoversL_eq.
  try rewrite bmeas_decL_eq.
  try rewrite lf_allL_eq.
  reflexivity. Qed.

Definition loop_check_bL := ltac2:(sibling '(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.loop_check_b)
  [('(@Stdlib.Lists.List.forallb), '(@LazyBody.forallbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.bmeas_lt), '(@bmeas_ltL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.exploreB), '(@exploreBL));
   ('(@Stdlib.Lists.List.existsb), '(@LazyBody.existsbL));
   ('(@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.back_okB), '(@back_okBL))]).
Lemma loop_check_bL_eq : @loop_check_bL = @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ExtBDef.loop_check_b.
Proof. unfold loop_check_bL.
  try rewrite LazyBody.forallbL_eq.
  try rewrite bmeas_ltL_eq.
  try rewrite exploreBL_eq.
  try rewrite LazyBody.existsbL_eq.
  try rewrite back_okBL_eq.
  reflexivity. Qed.
