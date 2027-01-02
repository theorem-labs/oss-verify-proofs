(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookRawPProof HookRawPEProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInit2PE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeepMalloc.

Theorem init2_closedPE : forall rc : runConstT, @ZdStmtDPE.deflateInit2_stmtPE rc ZdRepP.srep_def.
Proof.
  intros rc. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInit2PE.init2_okE.
  all: first
    [ intros F fc; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck.CkLibP.ck_libP
    | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPEProof.zalloc_hook_grantedE_closed
    | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPProof.zalloc_hook_denied_ok;
         first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_malloc_spec.rmalloc_spec
               | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ])
    | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPProof.zfree_hook_raw_ok;
         first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_malloc_spec.rmalloc_spec
               | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ])
    | (intros n; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_malloc n))
    | (intros p; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_free p)) ].
Qed.
