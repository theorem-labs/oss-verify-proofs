(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Local Ltac with_layout statement := GzipLayoutBinder.after_layout statement
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) GzipFetchLayoutAU.required.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
 
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzCallInstFkSAU GzRclientInstSAU GzRclientLawsAU
  GzPostFoldAU GzFpKeepSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzSkipWalkAU GzSkipLayoutTopAU GzipSkipGlobalsAU GzipSkipUpdateAU GzipSkipDiagnosticAU
  GzipGetsNativeFetchAU GzipSkipLayoutFetchAU GlobalShadowAU GzLocpinXsysTopAU.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation de := GzStackDepthsSA.GZERROR_STACK_SA.
Theorem run {rc:runConstT} resv depth (site:GzSkipWalkAU.skip_siteA) :
  0<depth -> depth mod 8=0 -> GzipFetchIndexedAU.specification resv depth ->
  ltac:(with_layout (@GzSkipWalkAU.skip_loop_stmtA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
    C.gzc_rt_cellsA GzipSkipGlobalsAU.globals atraces_okA (fun L=>H.aresv_ok L resv) resv gd gi depth de AciLocaleSAU.LOCP_SAU site)).
Proof.
  intros pos align refill. refine (@GzSkipLayoutTopAU.skip_loop_topA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
    C.gzc_rt_cellsA GzipSkipGlobalsAU.globals atraces_okA (fun L=>H.aresv_ok L resv) resv gd gi depth de AciLocaleSAU.LOCP_SAU (C.gzc_aclientA AI) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site).
  Local Ltac numeric := first [split;apply Z.leb_le;reflexivity|apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
  Local Ltac coverage := rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity.
  Local Ltac concrete := first [exact GlobalShadowAU.gs_frame_AI_SA|
    exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU|solve [coverage]|solve [split;coverage]|numeric|assumption].
  - apply C.gzc_sys_pre_lawA.
  - apply C.gzc_errno_cell_lawA.
  - apply C.gzc_sys_nextA.
  - apply C.gzc_errno_nextA.
  - eapply C.gzc_locpin_apresA;concrete.
  - exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU.
  - eapply C.gzc_errno_zapartA;concrete.
  - apply C.gzc_aheap_below_lawA.
  - eapply C.gzc_aheap_wrA;concrete.
  - eapply C.gzc_rauxv_wrA;concrete.
  - eapply C.gzc_sched_wrA;concrete.
  - eapply C.gzc_sys_wrA;concrete.
  - eapply C.gzc_errno_wrA;concrete.
  - eapply C.gzc_rt_wrA;concrete.
  - apply GzipSkipGlobalsAU.across_stores.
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
  - eapply GzRclientInstSAU.gzc_apres_nonclientA;concrete.
  - eapply GzRclientInstSAU.gzc_aclient_freshA;concrete.
  - exact (GzCallInstFkSAU.gzc_aheap_fk_apartA AI).
  - apply C.gzc_aheap_blk_eqA.
  - exact (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI).
  - apply C.gzc_aheap_id_eqA.
  - apply C.gzc_aheap_fp_lawA.
  - eapply C.gzc_aheap_off_localeA;concrete.
  - apply C.gzc_aheap_off_shadowA.
  - apply C.gzc_aheap_above_imgA.
  - exact C.gzc_errno_alignA.
  - exact (GzipSkipLayoutFetchAU.fetch resv depth refill).
  - exact (GzipSkipDiagnosticAU.report resv).
  - exact pos.
  - exact align.
  - numeric.
  - numeric.
  - exact (@GzipSkipUpdateAU.buffered rc).
  - exact (@GzipSkipUpdateAU.at_eof rc).
Qed.
