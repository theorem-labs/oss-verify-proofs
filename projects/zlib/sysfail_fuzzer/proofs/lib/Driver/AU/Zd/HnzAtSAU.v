(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflSafeDefsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FakeHeapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflApiF6aE DeflTopWA DeflInstA SmFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflHkzA ZdLiftKit2A HnzTopA.
Section Instance.
Context {rc : RunConst.runConstT}.
Lemma hnz_at_SA_of_erun :
  (forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, DeflApiF6aE.deflate_run6agFE (fx := fx)
    (AMalloc_iface.AHEAP AInstanceFSAU.AI_SA) ZdLiftKit2A.ROMA ZcDeflStmtA.DEFL_STACK_A
    (DeflTopWA.SAFEW DeflSafeDefsA.CSAFEA)) ->
  ZdDeflHkzA.HNZ_stmtA AInstanceFSAU.AI_SA.
Proof.
  intros RUN.
  apply (HnzTopA.hnz_of_erun AInstanceFSAU.AI_SA RUN).
  - intros fx. rewrite AInstanceFSAU.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_1.
  - exact FakeHeapAU.gzv_frel_SA.
Qed.
End Instance.
