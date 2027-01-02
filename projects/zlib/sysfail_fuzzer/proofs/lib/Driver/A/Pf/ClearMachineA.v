(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzRepsCA GzRepsCKeepA GzClearerrSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA GzClearerrPfSA GzipRuntimeA GzHeapWriteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
Import ListNotations.
Local Open Scope Z_scope.

Section Clear.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA RtCellsA.rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac law := first [exact GlobalShadowA.gs_frame_AI_SA |exact AInstanceFSA.AI_SA_tp16 |solve [region] |solve [split; region]].
  Theorem clear : base (@GzClearerrSA.gzclearerr_stmtSA rc) resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA.
  Proof.
    apply GzClearerrPfSA.gzclearerr_specSA.
    - apply GzipRuntimeA.pre_frame.
    - apply GzCallInstSA.gzc_sys_pre_lawA; law.
    - apply GzCallInstSA.gzc_errno_cell_lawA; law.
    - apply GzCallInstSA.gzc_aheap_below_lawA; law.
    - apply GzCallInstSA.gzc_aheap_fp_lawA; law.
    - apply GzCallInstSA.gzc_apres_stk_lawA; law.
    - apply GzipRuntimeA.shbase.
    - exact GzRepsCKeepA.gz_defrepCA_keepA.
    - exact GzRepsCKeepA.gz_infrepCA_keepA.
    - apply GzCallInstSA.gzc_aheap_wrA; law.
    - apply GzCallInstSA.gzc_rauxv_wrA; law.
    - apply GzCallInstSA.gzc_sched_wrA; law.
    - apply GzCallInstSA.gzc_sys_wrA; law.
    - apply GzCallInstSA.gzc_errno_wrA; law.
    - apply GzHeapWriteA.runtime_write.
    - apply GzCallInstSA.gzc_glob_wrA; law.
    - apply GzCallInstSA.gzc_stksh_wrA; law.
    - apply GzCallInstSA.gzc_apres_wr_lawA; law.
    - apply GzCallInstSA.gzc_rauxv_keepA; law.
    - apply GzCallInstSA.gzc_sched_keepA; law.
    - apply GzCallInstSA.gzc_sys_keepA; law.
    - apply GzCallInstSA.gzc_errno_keepA; law.
    - apply GzipRuntimeA.heap.
    - apply GzCallInstSA.gzc_glob_keepA; law.
    - apply GzCallInstSA.gzc_stksh_keepA; law.
    - apply GzCallInstSA.gzc_apres_transA; law.
    - apply GzCallInstSA.gzc_apres_monoA; law.
    - apply GzCallInstSA.gzc_apres_dropA; law.
    - apply GzCallInstSA.gzc_apres_of_presA; law.
    - intros L H. apply (ArmStmtSA.atraces_inA L _ H). unfold ArmStmtSA.ATRACES_A. repeat first [left; reflexivity | right].
    - apply GzCallInstSA.gzc_sched_blocksA; law.
  Qed.
End Clear.
