(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_free_spec RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU ZcHookUE ZcHkStmtUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInit2ZcUEW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHkStmtUEW.

Theorem init2_zc_closed_e : forall rc : runConstT,
  @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rmalloc_stmt_e rc ->
  @ZcHkStmtUEW.deflateInit2_zcU_eW rc.
Proof.
  intros rc MALLOC. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInit2ZcUEW.init2_zc_ok_e.
  - intros F fc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck.CkLibDU.ck_libDU_all _).
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc.ZcHookUE.zc_zalloc_denied_e_proof.
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc.ZcHookUE.zc_zalloc_granted_e_ok MALLOC).
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc.ZcHookU.zc_zfree_raw_ok.
    exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_malloc.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_free.
Qed.

 
Theorem init2_zc_closed_e_full : forall rc : runConstT, @ZcHkStmtUEW.deflateInit2_zcU_eW rc.
Proof.
  intros rc. exact (init2_zc_closed_e rc (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e rc)).
Qed.
