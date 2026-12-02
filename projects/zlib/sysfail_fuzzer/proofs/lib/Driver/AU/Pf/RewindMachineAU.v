(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sys_lseek ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU RewindSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzLocpinXsysTopAU GzCloseRInstAU RewindNativeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.

Import ListNotations.
Local Open Scope Z_scope.

Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
Ltac law := first [exact GlobalShadowAU.gs_frame_AI_SA |exact AInstanceIshzSAU.AI_SA_free_ishz |solve [region] |solve [split; region]].
Ltac trace := let L:=fresh in let ok:=fresh in intros L ok; repeat split;
  apply (ArmStmtSAU.atraces_inA L _ ok); unfold ArmStmtSAU.ATRACES_A; repeat first [left;reflexivity|right].
Ltac runtime := first [solve [trace]
  |solve [apply GzCallInstSAU.gzc_pre_frameA]
  |solve [apply GzCallInstSAU.gzc_aheap_below_lawA; law]
  |solve [apply GzCallInstSAU.gzc_aheap_fp_lawA; law]
  |solve [apply GzCallInstSAU.gzc_apres_stk_lawA; law]
  |solve [apply GzCallInstSAU.gzc_rt_shbase_lawA]
  |solve [exact GzRepsCKeepAU.gz_defrepCA_keepA]
  |solve [exact GzRepsCKeepAU.gz_infrepCA_keepA]
  |solve [exact F_tramp_sys_lseek.tramp_sys_lseekSAU_spec]
  |solve [apply GzCloseRInstAU.gzc_sys_postA; law]
  |solve [exact GzCallInstSAU.gzc_sys_fp_rangeA]
  |solve [apply GzCallInstSAU.gzc_aheap_xsysA; law]
  |solve [exact GzCallInstSAU.gzc_errno_amemA]
  |solve [apply GzCallInstSAU.gzc_sys_nextA; law]
  |solve [apply GzCallInstSAU.gzc_errno_nextA; law]
  |solve [apply GzCallInstSAU.gzc_locpin_apresA; law]
  |solve [exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU]
  |solve [apply GzCallInstSAU.gzc_errno_zapartA; law]
  |solve [apply GzCallInstSAU.gzc_apres_listA; law]
  |solve [apply GzCallInstSAU.gzc_aheap_wrA; law]
  |solve [apply GzCallInstSAU.gzc_rauxv_wrA; law]
  |solve [apply GzCallInstSAU.gzc_sched_wrA; law]
  |solve [apply GzCallInstSAU.gzc_sys_wrA; law]
  |solve [apply GzCallInstSAU.gzc_errno_wrA; law]
  |solve [apply GzCallInstSAU.gzc_rt_wrA]
  |solve [apply GzCallInstSAU.gzc_glob_wrA; law]
  |solve [apply GzCallInstSAU.gzc_stksh_wrA; law]
  |solve [apply GzCallInstSAU.gzc_apres_wr_lawA; law]
  |solve [apply GzCallInstSAU.gzc_rauxv_keepA; law]
  |solve [apply GzCallInstSAU.gzc_sched_keepA; law]
  |solve [apply GzCallInstSAU.gzc_sys_keepA; law]
  |solve [apply GzCallInstSAU.gzc_errno_keepA; law]
  |solve [apply GzCallInstSAU.gzc_rt_heapA]
  |solve [apply GzCallInstSAU.gzc_glob_keepA; law]
  |solve [apply GzCallInstSAU.gzc_stksh_keepA; law]
  |solve [apply GzCallInstSAU.gzc_apres_transA; law]
  |solve [apply GzCallInstSAU.gzc_apres_monoA; law]
  |solve [apply GzCallInstSAU.gzc_apres_dropA; law]
  |solve [apply GzCallInstSAU.gzc_apres_of_presA; law]
  |solve [apply GzCallInstSAU.gzc_sched_blocksA; law]
].
Section Clear.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA AciLocaleSAU.LOCP_SAU RtCellsA.rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  Theorem rewind : base (@RewindSpecAU.gzrewind_spec_sAU_stmt rc) resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA RewindNativeAU.GZREWIND_STACK_SAU.
  Proof.
    apply RewindNativeAU.gzrewind_spec_sAU.
    all: runtime.
  Qed.
End Clear.
