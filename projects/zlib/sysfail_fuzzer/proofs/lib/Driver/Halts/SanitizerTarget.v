(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require ScriptedShapes.
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import
  ExitRange SanitizerModel SanitizerCount CanonicalTraces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Halts.
From OSSVerify.Core Require Shapes.

Theorem target_halts img :
  realizes_start img Shapes.Budgets.Standard.lim_target traces ->
  ScriptedShapes.halts_within_budget_not_counting Shapes.Budgets.Standard.lim_source
    ScriptedShapes.Exits.ok_refused_or_check_failed img /\
  ScriptedShapes.halts_within_budget_counting Shapes.Budgets.Standard.lim_source ScriptedShapes.Exits.count_status img /\
  Shapes.halts_within_budget Shapes.Budgets.Standard.lim_source Shapes.Exits.any img.
Proof.
  intros H. assert (LE : (Shapes.Budgets.Standard.lim_source <= Shapes.Budgets.Standard.lim_target)%Z)
    by (vm_compute; discriminate).
  split.
  - intros en inp He Hi Hnc Hno. apply (must_exit_at_smaller_budget _ _ _ _ _ _ _ LE Hno).
    exact (halts_on_model_exits _ _ _ _ _ noncounting_model_exits (matches _) H en inp He Hi Hnc).
  - apply counting_and_any_exit. intros en inp He Hi Hno.
    apply (must_exit_at_smaller_budget _ _ _ _ _ _ _ LE Hno).
    exact (halts_on_model_exits _ _ _ _ _ all_model_exits (matches _) H en inp He Hi I).
Qed.
