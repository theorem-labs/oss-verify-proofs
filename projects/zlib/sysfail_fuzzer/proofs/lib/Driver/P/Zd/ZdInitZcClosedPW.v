(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_mallocE RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcHookP ZcHookZaP ZcHkStmtP ZcHkStmtPW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInit2ZcPW.

Theorem init2_zc_closed : forall rc : runConstT, @ZcHkStmtPW.deflateInit2_zcPW rc.
Proof.
  intros rc. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInit2ZcPW.init2_zc_ok.
  - intros F fc. exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck.CkLibP.ck_libP _).
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc.ZcHookZaP.zc_zalloc_denied_ok.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc.ZcHookZaP.zc_zalloc_granted_ok.
    exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc.ZcHookP.zc_zfree_raw_ok.
    exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_malloc.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_free.
Qed.
