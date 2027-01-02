(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
Local Ltac with_layout statement := GzipLayoutBinder.after_layout statement
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) GzipFetchLayoutA.required.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA.
 
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzCallInstFkSA GzRclientInstSA GzRclientLawsA
  GzPostFoldA GzFpKeepSA GzStackDepthsSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSkipWalkA GzSkipLayoutTopA GzipSkipGlobalsA GzipSkipUpdateA GzipSkipDiagnosticA
  GzipGetsNativeFetchA GzipSkipLayoutFetchA GlobalShadowA GzVprintfTopLawsA.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation de := GzStackDepthsSA.GZERROR_STACK_SA.
Theorem run {rc:runConstT} resv depth (site:GzSkipWalkA.skip_siteA) :
  0<depth -> depth mod 8=0 -> GzipFetchIndexedA.specification resv depth ->
  ltac:(with_layout (@GzSkipWalkA.skip_loop_stmtA rc (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
    C.gzc_rt_cellsA GzipSkipGlobalsA.globals atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) resv gd gi depth de AciLocaleSA.LOCP_SA site)).
Proof.
  intros pos align refill. refine (@GzSkipLayoutTopA.skip_loop_topA rc (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
    C.gzc_rt_cellsA GzipSkipGlobalsA.globals atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) resv gd gi depth de AciLocaleSA.LOCP_SA (C.gzc_aclientA AI) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site).
  Local Ltac numeric := first [split;apply Z.leb_le;reflexivity|apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
  Local Ltac coverage := rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity.
  Local Ltac concrete := first [exact AInstanceFSA.AI_SA_tp16|exact GlobalShadowA.gs_frame_AI_SA|
    exact GzVprintfTopLawsA.gzv_top_locpin_xsysA|solve [coverage]|solve [split;coverage]|numeric|assumption].
  - apply C.gzc_sys_pre_lawA.
  - apply C.gzc_errno_cell_lawA.
  - apply C.gzc_sys_nextA.
  - apply C.gzc_errno_nextA.
  - eapply C.gzc_locpin_apresA;concrete.
  - exact GzVprintfTopLawsA.gzv_top_locpin_xsysA.
  - eapply C.gzc_errno_zapartA;concrete.
  - apply C.gzc_aheap_below_lawA.
  - eapply C.gzc_aheap_wrA;concrete.
  - eapply C.gzc_rauxv_wrA;concrete.
  - eapply C.gzc_sched_wrA;concrete.
  - eapply C.gzc_sys_wrA;concrete.
  - eapply C.gzc_errno_wrA;concrete.
  - eapply C.gzc_rt_wrA;concrete.
  - apply GzipSkipGlobalsA.across_stores.
  - eapply C.gzc_stksh_wrA;concrete.
  - eapply C.gzc_apres_wr_lawA;concrete.
  - apply C.gzc_apres_transA.
  - apply C.gzc_apres_monoA.
  - apply C.gzc_apres_listA.
  - apply C.gzc_apres_clientA.
  - apply C.gzc_aclient_aboveA.
  - apply C.gzc_aclient_stkshA.
  - eapply C.gzc_xsys_off_stkshA;concrete.
  - eapply C.gzc_xsys_belowA;concrete.
  - apply C.gzc_aclient_heapA.
  - eapply GzRclientInstSA.gzc_apres_nonclientA;concrete.
  - eapply GzRclientInstSA.gzc_aclient_freshA;concrete.
  - exact (GzCallInstFkSA.gzc_aheap_fk_apartA AI).
  - apply C.gzc_aheap_blk_eqA.
  - exact (GzCallInstFkSA.gzc_aheap_ptr_nodupA AI).
  - apply C.gzc_aheap_id_eqA.
  - apply C.gzc_aheap_fp_lawA.
  - eapply C.gzc_aheap_off_localeA;concrete.
  - apply C.gzc_aheap_off_shadowA.
  - apply C.gzc_aheap_above_imgA.
  - exact (GzipSkipLayoutFetchA.fetch resv depth refill).
  - exact (GzipSkipDiagnosticA.report resv).
  - exact pos.
  - exact align.
  - numeric.
  - numeric.
  - exact (@GzipSkipUpdateA.buffered rc).
  - exact (@GzipSkipUpdateA.at_eof rc).
Qed.
