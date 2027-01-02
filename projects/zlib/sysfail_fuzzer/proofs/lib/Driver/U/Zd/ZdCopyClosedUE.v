(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_malloc_spec RF_free_spec RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUProof HookRawUEProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdCopyClosedU ZdCopyUE.             
Local Open Scope Z_scope.

Theorem copy_closedU_e : forall rc : runConstT,
  @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rmalloc_stmt_e rc ->
  ZdCopyClosedU.DEQ_DC14_row -> ZdCopyClosedU.RDI_DC14_row -> ZdCopyClosedU.PH_DEQ_row ->
  @ZdStmt2DUE.deflateCopy_stmtU_e rc ZdRepU.srep_def.
Proof.
  intros rc MALLOCE DEQ RDI PHD.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdCopyUE.copy_okE;
    [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUEProof.zalloc_hook_grantedE_ok MALLOCE)
     | | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_malloc
     | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.BrkKeepMalloc.brk_keeps_raw_free
     | exact DEQ | exact RDI | exact PHD].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUProof.zalloc_hook_denied_ok;
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof ].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUProof.zfree_hook_raw_ok;
      first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof ].
Qed.
