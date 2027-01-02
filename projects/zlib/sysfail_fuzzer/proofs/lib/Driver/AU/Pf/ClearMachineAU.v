(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU GzClearerrSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU ClearNativeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.

Import ListNotations.
Local Open Scope Z_scope.

Section Clear.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA RtCellsA.rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac law := first [exact GlobalShadowAU.gs_frame_AI_SA |exact AInstanceIshzSAU.AI_SA_free_ishz |solve [region] |solve [split; region]].
  Theorem clear : base (@GzClearerrSAU.gzclearerr_stmtSAU rc) resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA.
  Proof.
    apply ClearNativeAU.gzclearerr_specSAU.
    - apply GzCallInstSAU.gzc_pre_frameA.
    - apply GzCallInstSAU.gzc_sys_pre_lawA; law.
    - apply GzCallInstSAU.gzc_errno_cell_lawA; law.
    - apply GzCallInstSAU.gzc_aheap_below_lawA; law.
    - apply GzCallInstSAU.gzc_aheap_fp_lawA; law.
    - apply GzCallInstSAU.gzc_apres_stk_lawA; law.
    - apply GzCallInstSAU.gzc_rt_shbase_lawA.
    - exact GzRepsCKeepAU.gz_defrepCA_keepA.
    - exact GzRepsCKeepAU.gz_infrepCA_keepA.
    - apply GzCallInstSAU.gzc_aheap_wrA; law.
    - apply GzCallInstSAU.gzc_rauxv_wrA; law.
    - apply GzCallInstSAU.gzc_sched_wrA; law.
    - apply GzCallInstSAU.gzc_sys_wrA; law.
    - apply GzCallInstSAU.gzc_errno_wrA; law.
    - apply GzCallInstSAU.gzc_rt_wrA.
    - apply GzCallInstSAU.gzc_glob_wrA; law.
    - apply GzCallInstSAU.gzc_stksh_wrA; law.
    - apply GzCallInstSAU.gzc_apres_wr_lawA; law.
    - apply GzCallInstSAU.gzc_rauxv_keepA; law.
    - apply GzCallInstSAU.gzc_sched_keepA; law.
    - apply GzCallInstSAU.gzc_sys_keepA; law.
    - apply GzCallInstSAU.gzc_errno_keepA; law.
    - apply GzCallInstSAU.gzc_rt_heapA.
    - apply GzCallInstSAU.gzc_glob_keepA; law.
    - apply GzCallInstSAU.gzc_stksh_keepA; law.
    - apply GzCallInstSAU.gzc_apres_transA; law.
    - apply GzCallInstSAU.gzc_apres_monoA; law.
    - apply GzCallInstSAU.gzc_apres_dropA; law.
    - apply GzCallInstSAU.gzc_apres_of_presA; law.
    - intros L H. apply (ArmStmtSAU.atraces_inA L _ H). unfold ArmStmtSAU.ATRACES_A. repeat first [left; reflexivity | right].
    - apply GzCallInstSAU.gzc_sched_blocksA; law.
  Qed.
End Clear.
