(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require AdjustCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmt2A.
Theorem prime {rc : runConstT} : ZdStmt2A.deflatePrime_stmtA.
Proof. exact AdjustCombined.prime. Qed.
