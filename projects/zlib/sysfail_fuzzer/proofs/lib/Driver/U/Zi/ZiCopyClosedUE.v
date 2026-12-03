(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_free_spec RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiCopyL2U HookRawUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUEProof ZiCopyWalkUEProof ZiCopyL2UE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeepMalloc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 
Theorem zi_copy_U_e_ok {rc : runConstT} : RMallocE.rmalloc_stmt_e -> @ZiStmt2DUE.inflateCopy_stmtU_e rc ZiRepU.srep_inf.
Proof.
  intros MALLOCE.
  apply ZiCopyL2UE.zi_copy_U_e; [| exact ZiCopyL2U.ranges_lt_U].
  apply ZiCopyWalkUEProof.copy_walkU23_e_proof.
  - exact HookRawUProof.zalloc_hook_denied_ok.
  - exact (HookRawUEProof.zalloc_hook_grantedE_ok MALLOCE).
  - exact (HookRawUProof.zfree_hook_raw_ok RF_free_spec.rfree_spec_proof).
  - exact BrkKeepMalloc.brk_keeps_raw_free.
Qed.
