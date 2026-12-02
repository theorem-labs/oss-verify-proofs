(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Open Scope Z_scope.

Definition GZ_RHEAP_WORD (psegs : list Segment) (RHEAP : PState -> list block -> (word -> option byte) -> Prop) : Prop :=
  forall (st : PState) (LB : list block) (m : word -> option byte) (k : block) (y x : Z),
    RHEAP st LB m -> In k LB -> blk_addr k <= y < blk_addr k + blk_size k -> y - y mod 8 <= x < y - y mod 8 + 8 ->
    (exists b, mrd psegs m (Mem.wa x) = Some b)
    /\ (forall k', In k' LB -> blk_id k' <> blk_id k -> ~ (blk_addr k' <= x < blk_addr k' + blk_size k')).

Section GzStaticWord.
  Context {rc : runConstT}.

  Definition GZ_STATIC_WORD (psegs : list Segment) (RHEAP : PState -> list block -> (word -> option byte) -> Prop)
      (rclientS : list block -> Z -> Z -> Prop) : Prop :=
    forall (st : PState) (LB LB0 : list block) (m : word -> option byte) (SP y x : Z),
      RHEAP st LB m -> ATOP <= SP -> rclientS LB0 SP y -> y < ATOP ->
      ~ (exists k, In k LB0 /\ blk_addr k <= y < blk_addr k + blk_size k) -> y - y mod 8 <= x < y - y mod 8 + 8 ->
      (exists b, mrd psegs m (Mem.wa x) = Some b)
      /\ ~ (exists k, In k LB /\ blk_addr k <= x < blk_addr k + blk_size k).
End GzStaticWord.
