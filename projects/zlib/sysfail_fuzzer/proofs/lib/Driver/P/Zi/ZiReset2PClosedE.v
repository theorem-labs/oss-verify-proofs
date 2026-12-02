(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiReset2PProofE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocE RF_freeE.

Section ClosedE.
  Context {rc : runConstT}.

  Theorem zi_reset2P_e : ZiStmt2DPE.inflateReset2_stmtP_e ZiRepP.srep_inf.
  Proof. exact (ZiReset2PProofE.zi_reset2P_e_ok (RMallocE.rfree_stmt_of_e RF_freeE.rfree_spec_e)). Qed.

  Theorem zi_resetH_e : ZiStmt2DPE.inflateReset_stmtP_e ZiRepP.srep_inf.
  Proof. exact (ZiReset2PProofE.zi_resetH_e_ok (RMallocE.rfree_stmt_of_e RF_freeE.rfree_spec_e)). Qed.

  Theorem zi_resetH_cur_e : ZiReset2PProofE.inflateReset_stmtP_cur_e.
  Proof. exact (ZiReset2PProofE.zi_resetH_cur_e_ok (RMallocE.rfree_stmt_of_e RF_freeE.rfree_spec_e)). Qed.
End ClosedE.
