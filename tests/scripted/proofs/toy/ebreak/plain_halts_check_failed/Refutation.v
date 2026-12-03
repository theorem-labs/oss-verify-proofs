(** Refutation of OSSVerify.Tests.toy.ebreak.Statements.plain_halts_check_failed:
    on lps's demo input and entry, which do not ask for counting mode, the run is never refused memory and errors at its first instruction, so it never exits (EbreakSplitRun.v). *)
From Stdlib Require Import ZArith.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.Tests.toy.ebreak Require Statements ScriptedShapes.
From OSSVerify.Tests.proofs.lib Require EbreakSplitRun.

Theorem plain_halts_check_failed_refuted : ~ Statements.plain_halts_check_failed.
Proof.
  exact (EbreakSplitRun.ebreak_refutes_halts_within_budget_not_counting Budgets.Standard.lim_source
           ScriptedShapes.Exits.ok_refused_or_check_failed).
Qed.
