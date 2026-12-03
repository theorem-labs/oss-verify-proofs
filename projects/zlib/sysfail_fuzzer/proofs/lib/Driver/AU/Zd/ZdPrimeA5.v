(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TrSmallF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmt2A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdPrimeA4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdRows14U ZdRdiPostTPU.    

Section PR.
Context {rc : runConstT}.
Hypothesis DEQ_P14 : ZdPrimeA4.prime_deq14.
Hypothesis RS_P14 : ZdPrimeA4.prime_rs14.
Hypothesis RDI_P14 : ZdPrimeA4.prime_rdi14.    

Theorem deflatePrime_stmtA_ok : ZdStmt2A.deflatePrime_stmtA.
Proof.
  apply (ZdPrimeA4.deflatePrime_stmtA_of_TFB DEQ_P14 RS_P14 RDI_P14). intros fx.
  exact TrSmallF6a.tr_flush_bits_run6aF_ok.
Qed.

End PR.

 
Section C.
Context {rc : runConstT}.

Theorem deflatePrime_stmtA_closed : ZdStmt2A.deflatePrime_stmtA.
Proof.
  apply deflatePrime_stmtA_ok.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRows14U.deq_prime14_core.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRows14U.RS_prime14.
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime.
Qed.

End C.
