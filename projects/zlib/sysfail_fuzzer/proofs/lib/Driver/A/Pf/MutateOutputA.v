(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_nsiteA RuntimeInsertionProofA
  DriverRuntimeKitA DriverDispatchA DriverCloseDepthA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require report_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA SA_A27_tail_stmt SA_A27_tail MutateEvictionA.
Open Scope Z_scope.

Section Output.
Context {rc : runConstT}.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.

Local Lemma note : SA_A27_tail_stmt.NOTEG27 hp AI.
Proof.
  intros relation frame vm. apply A_nsiteA.note_siteA;
    first [exact frame | exact vm | CoreCallsA.operation_runtime | CoreCallsA.operation_cell].
Qed.

Local Lemma report : SA_A27_tail_stmt.REPG27 hp AI.
Proof.
  intros relation frame vm. apply report_siteSA_proof.report_siteSA_ok;
    first [exact frame | exact vm | exact (note relation frame vm) | CoreCallsA.operation_frame].
Qed.



Theorem finish (resv : list (Z * Z)) (close : DriverCloseSiteA.close_spec resv) table :
  SA_A27_tail_stmt.tail27A_stmt (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv)
    (ZArmsModelSA.ZKGA resv) (LibRepFullA.librepFullAH table) hp AI resv DriverRuntimeKitA.kit.
Proof.
  apply (SA_A27_tail.tail27A _ _ _ _ _ _ DriverCloseDepthA.depth).
  - exact note.
  - exact report.
  - apply RuntimeInsertionProofA.hins_siteA_gen;
      first [exact (LibRepA.ll_hp_noneA _ _ (LibRepFullA.lib_lawsAH_full table))
            |exact (LibRepA.ll_hp_someA _ _ (LibRepFullA.lib_lawsAH_full table))
            |exact DriverDispatchA.exit_kit_keep | CoreCallsA.operation_frame].
  - exact (LibRepFullA.lib_lawsAH_full table).
  - exact (LibRepFullA.lr_fileAH_full table).
  - exact (MutateEvictionA.kill table resv close).
  - apply Z.leb_le. reflexivity.
  - exact DriverDispatchA.exit_kit_keep.
  - intros m kit. pose proof (DriverRuntimeKitA.original m kit) as [[_ [_ locale]] _].
    exact locale.
Qed.
End Output.
