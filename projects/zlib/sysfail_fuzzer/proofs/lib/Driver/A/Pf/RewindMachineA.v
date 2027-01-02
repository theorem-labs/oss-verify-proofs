(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require F_tramp_sys_lseek ArmStmtSA GzCallInstSA GzRepsCA GzRepsCKeepA RewindSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA GzVprintfTopLawsA GzipSysPostA RewindNativeA GzipRuntimeA GzHeapWriteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
Import ListNotations.
Local Open Scope Z_scope.

Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
Ltac law := first [exact GlobalShadowA.gs_frame_AI_SA |exact AInstanceFSA.AI_SA_tp16 |solve [region] |solve [split; region]].
Ltac trace := let L:=fresh in let ok:=fresh in intros L ok; repeat split;
  apply (ArmStmtSA.atraces_inA L _ ok); unfold ArmStmtSA.ATRACES_A; repeat first [left;reflexivity|right].
Ltac runtime := first [solve [trace]
  |solve [apply GzipRuntimeA.pre_frame]
  |solve [apply GzCallInstSA.gzc_aheap_below_lawA; law]
  |solve [apply GzCallInstSA.gzc_aheap_fp_lawA; law]
  |solve [apply GzCallInstSA.gzc_apres_stk_lawA; law]
  |solve [apply GzipRuntimeA.shbase]
  |solve [exact GzRepsCKeepA.gz_defrepCA_keepA]
  |solve [exact GzRepsCKeepA.gz_infrepCA_keepA]
  |solve [exact F_tramp_sys_lseek.tramp_sys_lseekSA_spec]
  |solve [apply GzipSysPostA.gzc_sys_postA; law]
  |solve [exact GzCallInstSA.gzc_sys_fp_rangeA]
  |solve [apply GzCallInstSA.gzc_aheap_xsysA; law]
  |solve [exact GzCallInstSA.gzc_errno_amemA]
  |solve [apply GzCallInstSA.gzc_sys_nextA; law]
  |solve [apply GzCallInstSA.gzc_errno_nextA; law]
  |solve [apply GzCallInstSA.gzc_locpin_apresA; law]
  |solve [exact GzVprintfTopLawsA.gzv_top_locpin_xsysA]
  |solve [apply GzCallInstSA.gzc_errno_zapartA; law]
  |solve [apply GzCallInstSA.gzc_apres_listA; law]
  |solve [apply GzCallInstSA.gzc_aheap_wrA; law]
  |solve [apply GzCallInstSA.gzc_rauxv_wrA; law]
  |solve [apply GzCallInstSA.gzc_sched_wrA; law]
  |solve [apply GzCallInstSA.gzc_sys_wrA; law]
  |solve [apply GzCallInstSA.gzc_errno_wrA; law]
  |solve [apply GzHeapWriteA.runtime_write]
  |solve [apply GzCallInstSA.gzc_glob_wrA; law]
  |solve [apply GzCallInstSA.gzc_stksh_wrA; law]
  |solve [apply GzCallInstSA.gzc_apres_wr_lawA; law]
  |solve [apply GzCallInstSA.gzc_rauxv_keepA; law]
  |solve [apply GzCallInstSA.gzc_sched_keepA; law]
  |solve [apply GzCallInstSA.gzc_sys_keepA; law]
  |solve [apply GzCallInstSA.gzc_errno_keepA; law]
  |solve [apply GzipRuntimeA.heap]
  |solve [apply GzCallInstSA.gzc_glob_keepA; law]
  |solve [apply GzCallInstSA.gzc_stksh_keepA; law]
  |solve [apply GzCallInstSA.gzc_apres_transA; law]
  |solve [apply GzCallInstSA.gzc_apres_monoA; law]
  |solve [apply GzCallInstSA.gzc_apres_dropA; law]
  |solve [apply GzCallInstSA.gzc_apres_of_presA; law]
  |solve [apply GzCallInstSA.gzc_sched_blocksA; law]
].
Section Clear.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA AciLocaleSA.LOCP_SA RtCellsA.rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  Theorem rewind : base (@RewindSpecA.gzrewind_spec_sA_stmt rc) resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA RewindNativeA.GZREWIND_STACK_SA.
  Proof.
    apply RewindNativeA.gzrewind_spec_sA.
    all: runtime.
  Qed.
End Clear.
