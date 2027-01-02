(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrepare Require Spec Asan.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzCallInstSA
  GzWriteSA GzOpenSA GzDeflInitCallSA GzRepsCA GzRepsCKeepA GzStackDepthsSA
  GzDcfgLawA GzRclientInstSA GzMemsetLawA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AciLocaleSA AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA GlobTabsSA DriverGzipCloseA GzipMemErrorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DriverFreeDepthA Gz_initProofSA GlobalShadowA GzVprintfTopLawsA
  GzMallocCalleePfA GzFreeInstA GzLitWinInstSA GzErrLitPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_tmallocF.
Local Open Scope Z_scope.

Section Initialize.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  Definition deflate_init := base (@GzDeflInitCallSA.gz_deflateInit2_stmtSA rc) resv GzRepsCA.gz_defrepCA GzStackDepthsSA.DEFL_STACK_SA.
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac boundary :=
    first [exact AInstanceFSA.AI_SA_tp16 |exact GlobalShadowA.gs_frame_AI_SA |solve [region] |solve [split; region]
      |solve [lazymatch goal with |- _ <= _ => apply Z.leb_le | |- _ < _ => apply Z.ltb_lt
                                | |- _ = _ => idtac end; reflexivity]
      |exact GzVprintfTopLawsA.gzv_top_locpin_xsysA
      |solve [split; apply Z.leb_le; reflexivity]].
  Local Ltac call_law :=
    lazymatch goal with
    | |- context [GzCallA.GZA_ACLIENT_ABOVE] => eapply GzCallInstSA.gzc_aclient_aboveA; try boundary
    | |- context [GzCallA.GZA_ACLIENT_HEAP] => eapply GzCallInstSA.gzc_aclient_heapA; try boundary
    | |- context [GzCallA.GZA_ACLIENT_STKSH] => eapply GzCallInstSA.gzc_aclient_stkshA; try boundary
    | |- context [GzCallA.GZA_AHEAP_BELOW] => eapply GzCallInstSA.gzc_aheap_below_lawA; try boundary
    | |- context [GzCallA.GZA_AHEAP_FP] => eapply GzCallInstSA.gzc_aheap_fp_lawA; try boundary
    | |- context [GzCallA.GZA_AHEAP_FRAME] => eapply GzCallInstSA.gzc_aheap_frameA; try boundary
    | |- context [GzCallA.GZA_AHEAP_ID_EQ] => eapply GzCallInstSA.gzc_aheap_id_eqA; try boundary
    | |- context [GzCallA.GZA_AHEAP_OFF_LOCALE] => eapply GzCallInstSA.gzc_aheap_off_localeA; try boundary
    | |- context [GzCallA.GZA_AHEAP_OFF_XSYS] => eapply GzCallInstSA.gzc_aheap_off_xsysA; try boundary
    | |- context [GzCallA.GZA_AHEAP_WR] => eapply GzCallInstSA.gzc_aheap_wrA; try boundary
    | |- context [GzCallA.GZA_APRES_CLIENT] => eapply GzCallInstSA.gzc_apres_clientA; try boundary
    | |- context [GzCallA.GZA_APRES_LIST] => eapply GzCallInstSA.gzc_apres_listA; try boundary
    | |- context [GzCallA.GZA_APRES_MONO] => eapply GzCallInstSA.gzc_apres_monoA; try boundary
    | |- context [GzCallA.GZA_APRES_STK] => eapply GzCallInstSA.gzc_apres_stk_lawA; try boundary
    | |- context [GzCallA.GZA_APRES_TRANS] => eapply GzCallInstSA.gzc_apres_transA; try boundary
    | |- context [GzCallA.GZA_APRES_WR] => eapply GzCallInstSA.gzc_apres_wr_lawA; try boundary
    | |- context [GzCallA.GZA_ERRNO_CELL] => eapply GzCallInstSA.gzc_errno_cell_lawA; try boundary
    | |- context [GzCallA.GZA_ERRNO_NEXT] => eapply GzCallInstSA.gzc_errno_nextA; try boundary
    | |- context [GzCallA.GZA_ERRNO_PUSH] => eapply GzCallInstSA.gzc_errno_pushA; try boundary
    | |- context [GzCallA.GZA_ERRNO_WR] => eapply GzCallInstSA.gzc_errno_wrA; try boundary
    | |- context [GzCallA.GZA_ERRNO_ZAPART] => eapply GzCallInstSA.gzc_errno_zapartA; try boundary
    | |- context [GzCallA.GZA_GLOB_FRAME] => eapply GzCallInstSA.gzc_glob_frameA; try boundary
    | |- context [GzCallA.GZA_GLOB_WR] => eapply GzCallInstSA.gzc_glob_wrA; try boundary
    | |- context [GzCallA.GZA_LOCPIN_APRES] => eapply GzCallInstSA.gzc_locpin_apresA; try boundary
    | |- context [GzCallA.GZA_RAUXV_FRAME] => eapply GzCallInstSA.gzc_rauxv_frameA; try boundary
    | |- context [GzCallA.GZA_RAUXV_WR] => eapply GzCallInstSA.gzc_rauxv_wrA; try boundary
    | |- context [GzCallA.GZA_RT_FRAME] => eapply GzCallInstSA.gzc_rt_frameA; try boundary
    | |- context [GzCallA.GZA_RT_SHBASE] => eapply GzCallInstSA.gzc_rt_shbase_lawA; try boundary
    | |- context [GzCallA.GZA_RT_WR] => eapply GzCallInstSA.gzc_rt_wrA; try boundary
    | |- context [GzCallA.GZA_SCHED_FRAME] => eapply GzCallInstSA.gzc_sched_frameA; try boundary
    | |- context [GzCallA.GZA_SCHED_WR] => eapply GzCallInstSA.gzc_sched_wrA; try boundary
    | |- context [GzCallA.GZA_STKSH_WR] => eapply GzCallInstSA.gzc_stksh_wrA; try boundary
    | |- context [GzCallA.GZA_SYS_NEXT] => eapply GzCallInstSA.gzc_sys_nextA; try boundary
    | |- context [GzCallA.GZA_SYS_PRE] => eapply GzCallInstSA.gzc_sys_pre_lawA; try boundary
    | |- context [GzCallA.GZA_SYS_PUSH] => eapply GzCallInstSA.gzc_sys_pushA; try boundary
    | |- context [GzCallA.GZA_SYS_WR] => eapply GzCallInstSA.gzc_sys_wrA; try boundary
    | |- context [GzCallA.GZA_XSYS_OFF_STKSH] => eapply GzCallInstSA.gzc_xsys_off_stkshA; try boundary
    end.
  Theorem init_link : deflate_init ->
    GzipPrepare.Spec.contract GzipPrepare.Spec.Initialize
      (GzipPrepare.Asan.image resv GzipPrepare.Spec.Initialize).
  Proof.
    intro defl. apply (GzipPrepare.Asan.lift resv GzipPrepare.Spec.Initialize). eapply Gz_initProofSA.gziA_top with (AI := AI)
      (aclientS := GzCallInstSA.gzc_aclientA AI) (str_out := fun _ _ => True).
    all: try solve [first [exact (GzipMemErrorA.error resv) |exact defl |exact GzRepsCKeepA.gz_defrepCA_keepA
      |exact GzRepsCKeepA.gz_infrepCA_keepA |apply GzDcfgLawA.gza_dcfg_okA
      |apply GzLitWinInstSA.k_litwinSA |apply GzLitWinInstSA.k_litshSA
      |apply GzErrLitPfA.gz_str_out_ro_trueA |apply GzRclientInstSA.gzc_apres_nonclientA
      |apply GzRclientInstSA.gzc_aclient_freshA |apply GzCallInstSA.gzc_xsys_belowA
      |apply DriverFreeDepthA.free_at_depth; boundary
      |eapply GzMallocCalleePfA.malloc_spec_of_trampA; first [boundary|apply A_tmallocF.tramp_mallocA_ok]
      |solve [boundary] |solve [call_law] ]].
    all: try solve [let L := fresh in let ok := fresh in intros L ok; apply (ArmStmtSA.atraces_inA L _ ok);
      unfold ArmStmtSA.ATRACES_A; repeat first [left; reflexivity|right]].
    all: try solve [apply GzCallInstSA.gzc_pre_frameA; boundary
      |apply GzCallInstSA.gzc_aheap_off_localeA; boundary
      |exact GlobTabsSA.glob_verSA
      |intros m ss (_ & _ & _ & _ & _ & wf); exact wf
      |intros m [rt _]; exact (GzMemsetLawA.gzc_rt_memset_lawA m rt)].
  Qed.

  Theorem initialize : deflate_init -> DriverGzipCloseA.initialize resv.
  Proof. intro C. exact (GzipPrepare.Asan.lower resv GzipPrepare.Spec.Initialize (init_link C)). Qed.
End Initialize.
