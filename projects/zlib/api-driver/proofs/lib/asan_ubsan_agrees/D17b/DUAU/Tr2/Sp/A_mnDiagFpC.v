(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (B7 AFPR,           , DEV;        's        closing line):       's afprintf_diag_stmtA, closed:
          's DUA/Sp/A_mnDiagFpP.afprintf_diag_okA with its two section hypotheses discharged, (d) printf_common's
   HighMem contract by D6A/I_pcgWalkH.pcg_proofH and (e) the %s argument by DUA/Sp/A_mnDiagFpS.afdiag_str_argA. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require I_pcgWalkH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnDiagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnDiagFpP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnDiagFpS.

Section DiagFpC. Context {rc : runConstT}.
  Theorem afprintf_diag_closedA : A_mnDiagA.afprintf_diag_stmtA.
  Proof. exact (A_mnDiagFpP.afprintf_diag_okA I_pcgWalkH.pcg_proofH A_mnDiagFpS.afdiag_str_argA). Qed.
End DiagFpC.
