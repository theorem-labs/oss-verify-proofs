(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookRawPProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInit2P.

Theorem init2_closedP : forall rc : runConstT, @ZdStmtDP.deflateInit2_stmtP rc ZdRepP.srep_def.
Proof.
  intros rc. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdInit2P.init2_ok.
  - intros F fc. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck.CkLibP.ck_libP.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPProof.zalloc_hook_denied_ok;
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPProof.zalloc_hook_granted_ok;
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPProof.zfree_hook_raw_ok;
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ].
Qed.
