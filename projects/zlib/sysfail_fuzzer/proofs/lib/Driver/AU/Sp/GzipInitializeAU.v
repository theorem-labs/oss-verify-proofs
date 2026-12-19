(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrepare Require Spec Combined.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzCallInstSAU
  GzWriteSAU GzOpenSAU GzDeflInitCallSAU GzRepsCAU GzRepsCKeepAU
  GzRclientInstSAU GzMemsetLawAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AciLocaleSAU AInstanceFSAU AInstanceIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU GlobTabsSAU DriverGzipCloseAU GzipMemErrorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverFreeDepthAU GzipInitPathsAU GlobalShadowAU GzLocpinXsysTopAU
  GzMallocCalleePfAU GzFreeInstAU GzErrMsgRo2A GzErrLitPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_tmallocF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobRelroA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
Local Open Scope Z_scope.

Section Initialize.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  Definition deflate_init := base (@GzDeflInitCallSAU.gz_deflateInit2_stmtSAU rc) resv GzRepsCAU.gz_defrepCA GzStackDepthsSA.DEFL_STACK_SA.
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac boundary :=
    first [exact AInstanceIshzSAU.AI_SA_free_ishz |exact GlobalShadowAU.gs_frame_AI_SA |solve [region] |solve [split; region]
      |solve [lazymatch goal with |- _ <= _ => apply Z.leb_le | |- _ < _ => apply Z.ltb_lt
                                | |- _ = _ => idtac end; reflexivity]
      |exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU
      |solve [split; apply Z.leb_le; reflexivity]].
  Local Ltac call_law :=
    lazymatch goal with
    | |- context [GzCallAU.GZA_ACLIENT_ABOVE] => eapply GzCallInstSAU.gzc_aclient_aboveA; try boundary
    | |- context [GzCallAU.GZA_ACLIENT_HEAP] => eapply GzCallInstSAU.gzc_aclient_heapA; try boundary
    | |- context [GzCallAU.GZA_ACLIENT_STKSH] => eapply GzCallInstSAU.gzc_aclient_stkshA; try boundary
    | |- context [GzCallAU.GZA_AHEAP_BELOW] => eapply GzCallInstSAU.gzc_aheap_below_lawA; try boundary
    | |- context [GzCallAU.GZA_AHEAP_FP] => eapply GzCallInstSAU.gzc_aheap_fp_lawA; try boundary
    | |- context [GzCallAU.GZA_AHEAP_FRAME] => eapply GzCallInstSAU.gzc_aheap_frameA; try boundary
    | |- context [GzCallAU.GZA_AHEAP_ID_EQ] => eapply GzCallInstSAU.gzc_aheap_id_eqA; try boundary
    | |- context [GzCallAU.GZA_AHEAP_OFF_LOCALE] => eapply GzCallInstSAU.gzc_aheap_off_localeA; try boundary
    | |- context [GzCallAU.GZA_AHEAP_OFF_XSYS] => eapply GzCallInstSAU.gzc_aheap_off_xsysA; try boundary
    | |- context [GzCallAU.GZA_AHEAP_WR] => eapply GzCallInstSAU.gzc_aheap_wrA; try boundary
    | |- context [GzCallAU.GZA_APRES_CLIENT] => eapply GzCallInstSAU.gzc_apres_clientA; try boundary
    | |- context [GzCallAU.GZA_APRES_LIST] => eapply GzCallInstSAU.gzc_apres_listA; try boundary
    | |- context [GzCallAU.GZA_APRES_MONO] => eapply GzCallInstSAU.gzc_apres_monoA; try boundary
    | |- context [GzCallAU.GZA_APRES_STK] => eapply GzCallInstSAU.gzc_apres_stk_lawA; try boundary
    | |- context [GzCallAU.GZA_APRES_TRANS] => eapply GzCallInstSAU.gzc_apres_transA; try boundary
    | |- context [GzCallAU.GZA_APRES_WR] => eapply GzCallInstSAU.gzc_apres_wr_lawA; try boundary
    | |- context [GzCallAU.GZA_ERRNO_CELL] => eapply GzCallInstSAU.gzc_errno_cell_lawA; try boundary
    | |- context [GzCallAU.GZA_ERRNO_NEXT] => eapply GzCallInstSAU.gzc_errno_nextA; try boundary
    | |- context [GzCallAU.GZA_ERRNO_PUSH] => eapply GzCallInstSAU.gzc_errno_pushA; try boundary
    | |- context [GzCallAU.GZA_ERRNO_WR] => eapply GzCallInstSAU.gzc_errno_wrA; try boundary
    | |- context [GzCallAU.GZA_ERRNO_ZAPART] => eapply GzCallInstSAU.gzc_errno_zapartA; try boundary
    | |- context [GzCallAU.GZA_GLOB_FRAME] => eapply GzCallInstSAU.gzc_glob_frameA; try boundary
    | |- context [GzCallAU.GZA_GLOB_WR] => eapply GzCallInstSAU.gzc_glob_wrA; try boundary
    | |- context [GzCallAU.GZA_LOCPIN_APRES] => eapply GzCallInstSAU.gzc_locpin_apresA; try boundary
    | |- context [GzCallAU.GZA_RAUXV_FRAME] => eapply GzCallInstSAU.gzc_rauxv_frameA; try boundary
    | |- context [GzCallAU.GZA_RAUXV_WR] => eapply GzCallInstSAU.gzc_rauxv_wrA; try boundary
    | |- context [GzCallAU.GZA_RT_FRAME] => eapply GzCallInstSAU.gzc_rt_frameA; try boundary
    | |- context [GzCallAU.GZA_RT_SHBASE] => eapply GzCallInstSAU.gzc_rt_shbase_lawA; try boundary
    | |- context [GzCallAU.GZA_RT_WR] => eapply GzCallInstSAU.gzc_rt_wrA; try boundary
    | |- context [GzCallAU.GZA_SCHED_FRAME] => eapply GzCallInstSAU.gzc_sched_frameA; try boundary
    | |- context [GzCallAU.GZA_SCHED_WR] => eapply GzCallInstSAU.gzc_sched_wrA; try boundary
    | |- context [GzCallAU.GZA_STKSH_WR] => eapply GzCallInstSAU.gzc_stksh_wrA; try boundary
    | |- context [GzCallAU.GZA_SYS_NEXT] => eapply GzCallInstSAU.gzc_sys_nextA; try boundary
    | |- context [GzCallAU.GZA_SYS_PRE] => eapply GzCallInstSAU.gzc_sys_pre_lawA; try boundary
    | |- context [GzCallAU.GZA_SYS_PUSH] => eapply GzCallInstSAU.gzc_sys_pushA; try boundary
    | |- context [GzCallAU.GZA_SYS_WR] => eapply GzCallInstSAU.gzc_sys_wrA; try boundary
    | |- context [GzCallAU.GZA_XSYS_OFF_STKSH] => eapply GzCallInstSAU.gzc_xsys_off_stkshA; try boundary
    end.
  Theorem init_link : deflate_init ->
    GzipPrepare.Spec.contract GzipPrepare.Spec.Initialize
      (GzipPrepare.Combined.image resv GzipPrepare.Spec.Initialize).
  Proof.
    intro defl. apply (GzipPrepare.Combined.lift resv GzipPrepare.Spec.Initialize). eapply GzipInitPathsAU.gziA_top with (AI := AI)
      (aclientS := GzCallInstSAU.gzc_aclientA AI) (str_out := fun _ _ => True).
    all: try solve [first [exact (GzipMemErrorAU.error resv) |exact defl |exact GzRepsCKeepAU.gz_defrepCA_keepA
      |exact GzRepsCKeepAU.gz_infrepCA_keepA |intros L R st blocks m heap; split;
          [exact (AMalloc_iface.AI_relro AI L R st blocks m heap)
          |exact (GlobRelroA.cfg_shz_artA m (AMalloc_iface.AI_rtcells AI L R st blocks m heap))]
      |intros m a s table row;
          exact (proj2 (GzErrMsgRo2A.gem_ro_lits_msgA m a s (GlobShzTopSAU.gs_tabTopSAU m table) row))
      |intros m a s table row; exact (RoLitSAU.gz_ro_lits_shA m a s (GlobShzTopSAU.gs_tabTopSAU m table) row)
      |apply GzErrLitPfAU.gz_str_out_ro_trueA |apply GzRclientInstSAU.gzc_apres_nonclientA
      |apply GzRclientInstSAU.gzc_aclient_freshA |apply GzCallInstSAU.gzc_xsys_belowA
      |apply DriverFreeDepthAU.free_at_depth; boundary
      |eapply GzMallocCalleePfAU.malloc_spec_of_trampAU; first [boundary|apply A_tmallocF.tramp_mallocA_ok]
      |solve [boundary] |solve [call_law] ]].
    all: try solve [let L := fresh in let ok := fresh in intros L ok; apply (ArmStmtSAU.atraces_inA L _ ok);
      unfold ArmStmtSAU.ATRACES_A; repeat first [left; reflexivity|right]].
    all: try solve [apply GzCallInstSAU.gzc_pre_frameA; boundary
      |apply GzCallInstSAU.gzc_aheap_off_localeA; boundary
      |exact GlobTabsSAU.glob_verSAU
      |intros m ss (_ & _ & _ & _ & _ & wf); exact wf
      |intros m [rt _]; exact (GzMemsetLawAU.gzc_rt_memset_lawA m rt)].
  Qed.

  Theorem initialize : deflate_init -> DriverGzipCloseAU.initialize resv.
  Proof. intro C. exact (GzipPrepare.Combined.lower resv GzipPrepare.Spec.Initialize (init_link C)). Qed.
End Initialize.
