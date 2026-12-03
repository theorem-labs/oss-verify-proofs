(** Refutation of OSSVerify.Tests.toy.ebreak.Statements.plain_halts_count:
    on lps's demo input with a second argument naming a two-byte file whose counting bit is set, an input that asks for counting mode, the run is never refused memory and errors at its first instruction, so it never exits (EbreakSplitRun.v). *)
From Stdlib Require Import ZArith.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.Tests.toy.ebreak Require Statements ScriptedShapes.
From OSSVerify.Tests.proofs.lib Require EbreakSplitRun.

Theorem plain_halts_count_refuted : ~ Statements.plain_halts_count.
Proof.
  exact (EbreakSplitRun.ebreak_refutes_halts_within_budget_counting Budgets.Standard.lim_source
           ScriptedShapes.Exits.count_status).
Qed.
