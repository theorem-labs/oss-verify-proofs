(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFkwrInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflApiF6aE DeflTopWA DeflInstA SmFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflHkzA ZdLiftKit2A HnzTopA.

Section Instance.
Context {rc : RunConst.runConstT}.

Lemma hnz_at_SA_of_erun :
  (forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, DeflApiF6aE.deflate_run6agFE (fx := fx)
    (AMalloc_iface.AHEAP AInstanceFSA.AI_SA) ZdLiftKit2A.ROMA ZcDeflStmtA.DEFL_STACK_A
    (DeflTopWA.SAFEW DeflInstA.CSAFEA)) ->
  ZdDeflHkzA.HNZ_stmtA AInstanceFSA.AI_SA.
Proof.
  intros RUN.
  apply (HnzTopA.hnz_of_erun AInstanceFSA.AI_SA RUN).
  - intros fx. rewrite AInstanceFSA.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_1.
  - exact GzFkwrInstSA.gzv_frel_SA.
Qed.

End Instance.
