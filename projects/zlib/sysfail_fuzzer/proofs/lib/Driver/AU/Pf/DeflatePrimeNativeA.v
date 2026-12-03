(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdPrimeA4 ZdPrimeA5 ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U ZdRdiPostTPU.
Theorem prime {rc:runConstT} : ZdStmt2A.deflatePrime_stmtA.
Proof.
  apply ZdPrimeA5.deflatePrime_stmtA_ok.
  - exact ZdRows14U.deq_prime14_core.
  - exact ZdRows14U.RS_prime14.
  - exact ZdRdiPostTPU.rdi_prime.
Qed.
