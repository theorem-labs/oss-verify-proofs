(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec ITree Nodes Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TopLevelGenU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZTopDslA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AssembleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import SanitizerModel CanonicalTraces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import FrozenImages PlainModel.
From OSSVerify.Core Require Shapes.
From OSSVerify.zlib.sysfail_fuzzer Require Images Statements.

Open Scope Z_scope.
#[local] Abbreviation plain_tree := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZTopDsl.tP ZS KD KI KG SD SI SG SF).
#[local] Abbreviation plain_traces := (fun inp en =>
  tree_traces (plain_tree inp en) (mo0 DPSImg.psegsS SanitizerBudgets.lim_source en inp)).

Local Lemma plain_side : side_ok DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs Shapes.Budgets.Asan.lim_source plain_traces.
Proof.
  apply (side_ok_of_tree_ok _ _ _ _ plain_tree (epost (fun (_ : unit) (_ : machine_state) => True))).
  intros en inp He Hi. split; [exact (plain_impl _ _ He Hi)|].
  exact (AssembleP.asm_mok_P SanitizerBudgets.lim_source en inp ZTopDslA.san_lim_source He Hi).
Qed.

Theorem sanitizer_agrees img :
  realizes_start img Shapes.Budgets.Asan.lim_target traces ->
  Shapes.agrees_in Shapes.Env.alloc_forced_only Shapes.Budgets.Asan.lim_source Shapes.Budgets.Asan.lim_target Images.plain img.
Proof.
  intros H. rewrite Shapes.agrees_in_is_lps, image_plain.
  destruct img as [segs pc ph]. apply (ZTopDslA.side_ok_equiv_budgets _ _ _ _ _ _ plain_traces traces _ _).
  - exact plain_side.
  - apply side_ok_of_srealizes_run. exact H.
  - exact (matches (mkImage segs pc ph)).
Qed.

Theorem ubsan_agrees_from_impl
  (U : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZTopDsl.ubsanD_impl_stmt
    (ZArmsModelS.ZSTEPS AddrUS.d_sc_io) KD KI KG SD SI SG SF) : Statements.ubsan_agrees.
Proof.
  unfold Statements.ubsan_agrees. rewrite Shapes.agrees_in_is_lps, image_plain, image_ubsan.
  exact (ubsan_agreement_from_impl U).
Qed.
