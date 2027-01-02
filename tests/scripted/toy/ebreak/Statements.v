(** * toy / ebreak: the halts statements split at the counting bit, and the falsifiability controls on them

    SUBJECT.  [Images.plain] faults on its first instruction (Images.v).  Below are the two halts statements the
    generator writes for a scripted driver, split at the driver's counting bit: [halts_within_budget_not_counting]
    with the statuses 0, 2 and 3, and [halts_within_budget_counting] with the counting-mode statuses, both of the
    toy's ScriptedShapes.v (the template's own rendering), which this file imports after Shapes, as a scripted
    driver's Statements.v does. The split suite compiles this file and its two refutations in the checker
    whose process model supplies the driver's native path walk.

    Each statement is a control: it is false for [Images.plain], and the Refutation.v under its name in the
    toy's proofs folder proves so. *)

From Stdlib Require Import QArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.Tests.toy.ebreak Require Images.
From OSSVerify.Tests.toy.ebreak Require Import ScriptedShapes.

Definition plain_halts_check_failed : Prop :=
  halts_within_budget_not_counting Budgets.Standard.lim_source Exits.ok_refused_or_check_failed Images.plain.
Definition plain_halts_count : Prop :=
  halts_within_budget_counting Budgets.Standard.lim_source Exits.count_status Images.plain.
