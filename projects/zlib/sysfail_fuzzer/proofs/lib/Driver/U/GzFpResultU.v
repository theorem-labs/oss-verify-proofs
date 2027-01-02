(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP GzFpResultP GzFpResultInstP.

Section InstU.
  Context {rc : runConstT}.

   
  Lemma gz_fp_keepU : GzFpResultP.GZ_FP_KEEP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
  Proof.
    exact (GzFpResultInstP.gz_fp_keep_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP
             GzCallConcU.gzc_rheap_disjU GzBmapLawsInstP.rheap_nodup_U).
  Qed.
End InstU.
