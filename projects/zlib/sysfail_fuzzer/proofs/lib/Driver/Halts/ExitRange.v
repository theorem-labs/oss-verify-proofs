(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require ScriptedShapes.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit HaltsAllowed.
From OSSVerify.Core Require Import Shapes.



Lemma counting_and_any_exit lim img :
  halts_within_budget lim ScriptedShapes.Exits.count_status img ->
  ScriptedShapes.halts_within_budget_counting lim ScriptedShapes.Exits.count_status img /\
  halts_within_budget lim Shapes.Exits.any img.
Proof.
  intros H. split.
  - intros en inp Hv Hi _ Hr. exact (H en inp Hv Hi Hr).
  - eapply halts_within_budget_mono; [|exact H].
    unfold ScriptedShapes.Exits.count_status. intros code Hcode.
    apply in_map_iff in Hcode as (n & <- & Hn).
    apply in_byte_codes. apply in_seq in Hn. lia.
Qed.
