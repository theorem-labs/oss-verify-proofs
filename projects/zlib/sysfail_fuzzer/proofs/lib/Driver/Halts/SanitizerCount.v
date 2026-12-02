(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require ScriptedShapes.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import CountTree ExitRange SanitizerModel.
From OSSVerify.Core Require Shapes.

Lemma all_model_exits : model_exits (fun _ => True) ScriptedShapes.Exits.count_status.
Proof.
  intros en inp He Hv _.
  exact (tree_count_status DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs
    DPSImg.PREAD_STAGE SanitizerBudgets.lim_source en inp DPSImgFacts.top_pos_dslP DPSImgFacts.ceil_dslP
    DPSImgFacts.floor_dslP DPSImgFacts.resv_dslP DPSImgFacts.low_dslP
    ltac:(vm_compute; discriminate) He (valid_input_either_of_valid_input _ Hv)).
Qed.

Lemma counting_and_any_from_traces img T :
  matches_plain img T -> realizes_start img Shapes.Budgets.Standard.lim_source T ->
  ScriptedShapes.halts_within_budget_counting Shapes.Budgets.Standard.lim_source ScriptedShapes.Exits.count_status img /\
  Shapes.halts_within_budget Shapes.Budgets.Standard.lim_source Shapes.Exits.any img.
Proof.
  intros Heq Hrun. apply counting_and_any_exit. intros en inp Hv Hi _.
  exact (halts_on_model_exits _ _ _ _ _ all_model_exits Heq Hrun en inp Hv Hi I).
Qed.
