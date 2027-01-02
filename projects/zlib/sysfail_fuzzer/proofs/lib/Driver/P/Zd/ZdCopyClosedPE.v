(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookRawPProof HookRawPEProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdCopyClosedP ZdCopyPE.    
Local Open Scope Z_scope.

Theorem copy_closedP_e : forall rc : runConstT,
  ZdCopyClosedP.DEQ_DC14_row -> ZdCopyClosedP.RDI_DC14_row -> ZdCopyClosedP.PH_DEQ_row ->
  @ZdStmt2DPE.deflateCopy_stmtP_e rc ZdRepP.srep_def.
Proof.
  intros rc DEQ RDI PHD.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdCopyPE.copy_okE;
    [| exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPEProof.zalloc_hook_grantedE_closed
     | | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_malloc
     | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_free
     | exact DEQ | exact RDI | exact PHD].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPProof.zalloc_hook_denied_ok;
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.HookRawPProof.zfree_hook_raw_ok;
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof ].
Qed.
