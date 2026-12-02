(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapApart.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Definition GZ_RHEAP_IMG_S (ilo ihi : Z) (RHEAP : PState -> list block -> mem -> Prop) : Prop :=
  forall (st : PState) (LB : list block) (m : mem) (k : block),
    RHEAP st LB m -> In k LB -> blk_addr k + blk_size k <= ilo \/ ihi < blk_addr k.

 
Lemma gz_rheap_img_of_S : forall ilo ihi R, GZ_RHEAP_IMG_S ilo ihi R -> GzRheapApart.GZ_RHEAP_IMG ilo ihi R.
Proof.
  intros ilo ihi R H st LB m k HR Ik. destruct (H st LB m k HR Ik) as [A|A]; [left; exact A | right; lia].
Qed.
