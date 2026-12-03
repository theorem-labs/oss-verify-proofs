(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Definition GZ_RHEAP_IMG (ilo ihi : Z) (RHEAP : PState -> list block -> mem -> Prop) : Prop :=
  forall (st : PState) (LB : list block) (m : mem) (k : block),
    RHEAP st LB m -> In k LB -> blk_addr k + blk_size k <= ilo \/ ihi <= blk_addr k.
