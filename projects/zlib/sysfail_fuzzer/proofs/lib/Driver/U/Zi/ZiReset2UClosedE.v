(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiReset2UProofE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE RF_freeE.

Section ClosedUE.
  Context {rc : runConstT}.

  Theorem zi_reset2U_e : ZiStmt2DUE.inflateReset2_stmtU_e ZiRepU.srep_inf.
  Proof. exact (ZiReset2UProofE.zi_reset2U_e_ok (RMallocE.rfree_stmt_of_e RF_freeE.rfree_spec_e)). Qed.

  Theorem zi_resetHU_e : ZiStmt2DUE.inflateReset_stmtU_e ZiRepU.srep_inf.
  Proof. exact (ZiReset2UProofE.zi_resetHU_e_ok (RMallocE.rfree_stmt_of_e RF_freeE.rfree_spec_e)). Qed.
End ClosedUE.
