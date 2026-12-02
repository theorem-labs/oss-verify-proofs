(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require I_pcgWalkH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnDiagA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnDiagFpP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnDiagFpS.

Section DiagFpC. Context {rc : runConstT}.
  Theorem afprintf_diag_closedA : A_mnDiagA.afprintf_diag_stmtA.
  Proof. exact (A_mnDiagFpP.afprintf_diag_okA I_pcgWalkH.pcg_proofH A_mnDiagFpS.afdiag_str_argA). Qed.
End DiagFpC.
