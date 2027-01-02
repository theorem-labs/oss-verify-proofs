(* The r2 ASan edition of the earlier tree's text of the same name: module paths renamed to their r2 homes (the
   image layer, the stubs and the kit texts under D17b.DUA.Tr2; main's code constants from Sp/A_mnPcA). Statements and
   proofs are otherwise those of the earlier text. *)
(* walk A2 (B7 AFPR,           , DEV; walk A1's        closing line): walk C's afprintf_diag_stmtA, closed:
   walk A1's DUA/Sp/A_mnDiagFpP.afprintf_diag_okA with its two section hypotheses discharged, (d) printf_common's
   HighMem contract by D6A/I_pcgWalkH.pcg_proofH and (e) the %s argument by DUA/Sp/A_mnDiagFpS.afdiag_str_argA. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require I_pcgWalkH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnDiagA A_mnDiagFpP A_mnDiagFpS.

Section DiagFpC. Context {rc : runConstT}.
  Theorem afprintf_diag_closedA : A_mnDiagA.afprintf_diag_stmtA.
  Proof. exact (A_mnDiagFpP.afprintf_diag_okA I_pcgWalkH.pcg_proofH A_mnDiagFpS.afdiag_str_argA). Qed.
End DiagFpC.
