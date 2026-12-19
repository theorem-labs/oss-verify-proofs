(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require AdjustAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdStmt2A.
Theorem prime {rc : runConstT} : ZdStmt2A.deflatePrime_stmtA.
Proof. exact AdjustAsan.prime. Qed.
