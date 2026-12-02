(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_malloc_spec RF_free_spec RF_mallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUProof HookRawUEProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInit2UE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeepMalloc.

Theorem init2_closedUE : forall rc : runConstT, @ZdStmtDUE.deflateInit2_stmtUE rc ZdRepU.srep_def.
Proof.
  intros rc. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInit2UE.init2_okUE.
  all: first
    [ intros F fc; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck.CkLibDU.ck_libDU_all _)
    | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUEProof.zalloc_hook_grantedE_ok
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e)
    | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUProof.zalloc_hook_denied_ok;
         first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
               | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof ])
    | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUProof.zfree_hook_raw_ok;
         first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
               | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof ])
    | (intros n; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_malloc n))
    | (intros p; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_free p)) ].
Qed.
