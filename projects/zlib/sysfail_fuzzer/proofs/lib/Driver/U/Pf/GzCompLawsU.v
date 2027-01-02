(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU RMallocRep RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_ERRNO_NONNULL_lawSU.
Import ListNotations.
Open Scope Z_scope.

Section GzCompLawsU.
Context {rc : runConstT}.

Lemma gz_rheap_align_U : forall (st : PState) (LB : list block) (m : word -> option byte) (k : block),
  GzCallConcU.gzc_RHEAPU st LB m -> In k LB -> blk_addr k mod 16 = 0.
Proof.
  intros st LB m k H I.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st LB m k H I)
    as (_ & A16 & _).
  exact A16.
Qed.

Lemma gz_errno_align_U : (bv_unsigned (Z_to_bv 64 GzCallConcU.gzc_RATPU) + -164) mod 4 = 0.
Proof. unfold GzCallConcU.gzc_RATPU, RMallocRep.RATP. rewrite unsigned_lit by lia. reflexivity. Qed.

 
Fail Check (eq_refl : (bv_unsigned (Z_to_bv 64 GzCallConcU.gzc_RATPU) + -163) mod 4 = 0).

Lemma gz_errno_nonnull_U' : GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL GzCallConcU.gzc_RATPU.
Proof. exact GZ_ERRNO_NONNULL_lawSU.gz_errno_nonnull_U. Qed.
End GzCompLawsU.
