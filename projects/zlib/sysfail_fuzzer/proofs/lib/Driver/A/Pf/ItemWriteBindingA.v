(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ItemWriteIdleA ItemWriteZeroA ItemWriteActiveA ItemWriteOverflowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipMemErrorA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintShadowA GzipErrorResultA PublicWriteSentinelA GzErrLitPfA WriterBindingA PublicWriteActiveA PublicWriteZeroA GzWriteIdlePfA GzWriteIdlePf2A GzErrorCaseStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdLiftKit4A.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzWDepthBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzRepsCA PinnedWriteA PinnedWriteAtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDirectSuccessA GzipPositiveGuardA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PinnedCompDirectA.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstAhSA NativeWriteSpecA DASImg GzWriteSA GzWriteDSA GzCallA GzStateA GzStateKeepA GzRepsCKeepA GzBufAsanKeepA GzBufAsanKeepInstA
  GzCallInstFkSA GzRclientInstSA GzPostFoldInstSA GzFpKeepSA GzAclientDownA LocPin0InstSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require WriterFakeAlignmentA WriterClientA DriverCloseDepthA AciRowsSA PinnedGzipCloseA GzipPositiveCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PinnedZeroA WriterHeadA WriterDirectA WriterContinuationA GlobalShadowA GzVprintfTopLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstLawsSA ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Section Branch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L resv)).
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity.
  Local Ltac inst := first [exact AInstanceFSA.AI_SA_tp16|exact GlobalShadowA.gs_frame_AI_SA|exact GzVprintfTopLawsA.gzv_top_locpin_xsysA|solve [region]|solve [split;region]|assumption].
  Local Ltac num := lazymatch goal with | |- @eq Z _ _ => vm_compute;reflexivity | |- _ < _ => apply Z.ltb_lt;vm_compute;reflexivity| |- _ <= _ => apply Z.leb_le;vm_compute;reflexivity end.
  Local Ltac field := lazymatch goal with
  | |- context[GzCallA.GZA_PRE_FRAME] => eapply GzCallInstSA.gzc_pre_frameA;try solve [inst]
  | |- context[GzCallA.GZA_SYS_PRE] => eapply GzCallInstSA.gzc_sys_pre_lawA;try solve [inst]
  | |- context[GzCallA.GZA_ERRNO_CELL] => eapply GzCallInstSA.gzc_errno_cell_lawA;try solve [inst]
  | |- context[GzCallA.GZA_AHEAP_BELOW] => eapply GzCallInstSA.gzc_aheap_below_lawA;try solve [inst]
  | |- context[GzCallA.GZA_AHEAP_FP] => eapply GzCallInstSA.gzc_aheap_fp_lawA;try solve [inst]
  | |- context[GzCallA.GZA_APRES_STK] => eapply GzCallInstSA.gzc_apres_stk_lawA;try solve [inst]
  | |- context[GzCallA.GZA_RT_SHBASE] => eapply GzCallInstSA.gzc_rt_shbase_lawA;try solve [inst]
  | |- context[GzStateA.GZA_DEFREP_HEAP_FRAME] => apply GzStateKeepA.gz_defrep_frame_of_keepA;exact GzRepsCKeepA.gz_defrepCA_keepA
  | |- context[GzStateA.GZA_INFREP_HEAP_FRAME] => apply GzStateKeepA.gz_infrep_frame_of_keepA;exact GzRepsCKeepA.gz_infrepCA_keepA
  | |- context[GzCallA.GZA_APRES_CLIENT] => eapply GzCallInstSA.gzc_apres_clientA;try solve [inst]
  | |- context[LocPin0InstSA.GZA_LOCPIN0_FRAME] => eapply LocPin0InstSA.gzc_locpin0_frameA;try solve [inst]
  | |- context[GzBufAsanKeepA.GZA_BUF_ASAN_KEEP] => exact (WriterBindingA.buf_asan resv)
  | |- context[GzCallA.GZA_SYS_PUSH] => eapply GzCallInstSA.gzc_sys_pushA;try solve [inst]
  | |- context[GzCallA.GZA_ERRNO_PUSH] => eapply GzCallInstSA.gzc_errno_pushA;try solve [inst]
  | |- context[GzCallA.GZA_AHEAP_FRAME] => eapply GzCallInstSA.gzc_aheap_frameA;try solve [inst]
  | |- context[GzCallA.GZA_RAUXV_FRAME] => eapply GzCallInstSA.gzc_rauxv_frameA;try solve [inst]
  | |- context[GzCallA.GZA_SCHED_FRAME] => eapply GzCallInstSA.gzc_sched_frameA;try solve [inst]
  | |- context[GzCallA.GZA_RT_FRAME] => eapply GzCallInstSA.gzc_rt_frameA;try solve [inst]
  | |- context[GzCallA.GZA_GLOB_FRAME] => eapply GzCallInstSA.gzc_glob_frameA;try solve [inst]
  | |- context[GzCallA.GZA_SYS_WR] => eapply GzCallInstSA.gzc_sys_wrA;try solve [inst]
  | |- context[GzCallA.GZA_ERRNO_WR] => eapply GzCallInstSA.gzc_errno_wrA;try solve [inst]
  | |- context[GzCallA.GZA_APRES_TRANS] => eapply GzCallInstSA.gzc_apres_transA;try solve [inst]
  | |- context[GzCallA.GZA_APRES_MONO] => eapply GzCallInstSA.gzc_apres_monoA;try solve [inst]
  | |- context[GzCallA.GZA_APRES_LIST] => eapply GzCallInstSA.gzc_apres_listA;try solve [inst]
  | |- context[GzCallA.GZA_ACLIENT_STKSH] => eapply GzCallInstSA.gzc_aclient_stkshA;try solve [inst]
  | |- context[GzCallA.GZA_ACLIENT_ABOVE] => eapply GzCallInstSA.gzc_aclient_aboveA;try solve [inst]
  | |- context[GzCallA.GZA_XSYS_OFF_STKSH] => eapply GzCallInstSA.gzc_xsys_off_stkshA;try solve [inst]
  | |- context[GzCallA.GZA_SYS_NEXT] => eapply GzCallInstSA.gzc_sys_nextA;try solve [inst]
  | |- context[GzCallA.GZA_ERRNO_NEXT] => eapply GzCallInstSA.gzc_errno_nextA;try solve [inst]
  | |- context[LocPin0InstSA.GZA_LOCPIN0_APRES] => eapply LocPin0InstSA.gzc_locpin0_apresA;try solve [inst]
  | |- context[GzCallA.GZA_ERRNO_ZAPART] => eapply GzCallInstSA.gzc_errno_zapartA;try solve [inst]
  | |- context[GzCallA.GZA_XSYS_BELOW] => eapply GzCallInstSA.gzc_xsys_belowA;try solve [inst]
  | |- context[GzCallA.GZA_AHEAP_OFF_SHADOW] => eapply GzCallInstSA.gzc_aheap_off_shadowA;try solve [inst]
  | |- context[GzCallA.GZA_AHEAP_OFF_LOCALE] => eapply GzCallInstSA.gzc_aheap_off_localeA;try solve [inst]
  | |- context[GzCallA.GZA_AHEAP_WIN] => eapply GzCallInstSA.gzc_aheap_winA;try solve [inst]
  | |- context[GzRclientLawsA.GZA_ACLIENT_FRESH] => eapply GzRclientInstSA.gzc_aclient_freshA;try solve [inst]
  | |- context[GzRclientLawsA.GZA_APRES_NONCLIENT] => eapply GzRclientInstSA.gzc_apres_nonclientA;try solve [inst]
  | |- context[GzCallA.GZA_ACLIENT_HEAP] => eapply GzCallInstSA.gzc_aclient_heapA;try solve [inst]
  | |- context[GzCallA.GZA_AHEAP_ID_EQ] => eapply GzCallInstSA.gzc_aheap_id_eqA;try solve [inst]
  | |- context[GzCallA.GZA_AHEAP_WR] => eapply GzCallInstSA.gzc_aheap_wrA;try solve [inst]
  | |- context[GzCallA.GZA_APRES_WR] => eapply GzCallInstSA.gzc_apres_wr_lawA;try solve [inst]
  | |- context[GzCallA.GZA_RAUXV_WR] => eapply GzCallInstSA.gzc_rauxv_wrA;try solve [inst]
  | |- context[GzCallA.GZA_SCHED_WR] => eapply GzCallInstSA.gzc_sched_wrA;try solve [inst]
  | |- context[GzCallA.GZA_RT_WR] => eapply GzCallInstSA.gzc_rt_wrA;try solve [inst]
  | |- context[GzCallA.GZA_GLOB_WR] => eapply GzCallInstSA.gzc_glob_wrA;try solve [inst]
  | |- context[GzCallA.GZA_STKSH_WR] => eapply GzCallInstSA.gzc_stksh_wrA;try solve [inst]
  | |- context[GzAclientDownA.GZA_ACLIENT_DOWN] => eapply GzAclientDownA.aclient_addr_downA;try solve [inst]
  | |- context[WriterClientA.GZA_ACLIENT_RELIST] => eapply WriterClientA.aclient_addr_relistA;try solve [inst]
  end.
  Local Ltac laws :=
    first [solve [apply GzipRuntimePinA.across_call;[eapply LocPin0InstSA.gzc_locpin0_apresA;solve [split;num|region|inst]|exact GzipPrintShadowA.prefix_client]]
      |solve [apply GzipRuntimePinA.across_stack;apply LocPin0InstSA.gzc_locpin0_frameA;split;num]
      |solve [apply GzipRuntimePinA.outside_controls; inst]
      |solve [apply GzipRuntimePinA.outside_heap;apply GzCallInstSA.gzc_aheap_off_localeA;split;num]
      |
    first [solve [field]|num|assumption|exact GzVprintfTopLawsA.gzv_top_locpin_xsysA
      |exact (GzCallInstSA.gzc_aheap_posA AI AciLocaleSA.LOCP_SA ltac:(split;num))
      |apply LocPin0InstSA.gzc_locpin0_frameA;split;num
      |apply GzCallInstSA.gzc_aheap_off_localeA;split;num
      |exact (GzCallInstSA.gzc_aheap_winA AI AciLocaleSA.LOCP_SA ltac:(split;num))
      |apply GzFpKeepSA.fpk_a_of;[apply GzCallInstSA.gzc_aheap_blk_eqA|apply GzCallInstFkSA.gzc_aheap_ptr_nodupA]
      |exact (GzCallInstFkSA.gzc_aheap_fk_apartA AI)
      |intros m sy cells;exact (SysCellsP.sys_cells_wf _ _ _ _ cells)]].
  Variable service : GzipWrite.Spec.contract (GzipWrite.Asan.image resv).
  Definition error_spec := GzipErrorResultA.either_allocation resv.
  Variable errors : error_spec.
  Lemma literal_window m : GzCallInstSA.gzc_glob_shzA m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m AddrAS.d_gzwrite____str__1 (Z.of_nat (length OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPut_m.MSG_SIZET)+1).
  Proof.
    intro H. pose proof (proj1 (proj2 (proj1 H))) as SH.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win. split;[left;split;num|]. split;[num|].
    exists (64*(AddrAS.d_gzwrite____str__1/64)),(64*((AddrAS.d_gzwrite____str__1+Z.of_nat (length OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPut_m.MSG_SIZET)+64)/64)).
    repeat split;try num. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdLiftKit4A.shw_subA;[| | |exact SH];num.
  Qed.
  Local Ltac public_law := first [solve [laws] |exact errors|exact literal_window|exact GzipPrintShadowA.prefix_stack|exact GzipPrintShadowA.after_error
    |exact (GzCallInstSA.gzc_aheap_blk_eqA AI)|exact (GzCallInstSA.gzc_aheap_above_imgA AI)
    |exact (GzCallInstSA.gzc_aheap_id_eqA AI)|solve [apply GzCallInstSA.gzc_aheap_off_xsysA;inst]
    |solve [unfold GzErrLitPfA.GZ_STR_OUT_RO_A;intros;exact I]|solve [intros m a s G I;exact (RoLitSA.gz_ro_lits_shA _ _ _ (proj1 G) I)]
    |exact (GzipMemErrorA.no_message resv)
    |exact (GzipWrite.Asan.lower resv service) |intros m m' M p g lo sp H;exact (fun _ _ => H) |lazymatch goal with |- ?g => idtac "unresolved public law" g;fail end].
  Definition wrong_mode := (base (@ItemWriteIdleA.gzfwrite_notw_specA rc))
    resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA
    GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA
    GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA
    GzStackDepthsSA.ERRNO_STACK_SA ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law).
  Definition sticky := (base (@ItemWriteIdleA.gzfwrite_errw_specA rc))
    resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA
    GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA
    GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA
    GzStackDepthsSA.ERRNO_STACK_SA ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law).
  Definition zero := (base (@ItemWriteZeroA.zero rc))
    resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA
    (GzCallInstSA.gzc_aclientA AI) GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
    GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA
    GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    AciLocaleSA.LOCP_SA (fun _ _=>True) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law).
  Definition positive := (base (@ItemWriteActiveA.active rc))
    resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA
    (GzCallInstSA.gzc_aclientA AI) GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
    GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA
    GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) AciLocaleSA.LOCP_SA
    (fun _ _=>True) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law).
  Definition sentinel := (base (@ItemWriteOverflowA.overflow rc))
    resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA
    (GzCallInstSA.gzc_aclientA AI) GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
    GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA
    GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) AciLocaleSA.LOCP_SA
    (fun _ _=>True) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law) GzipPrintShadowA.prefix_clean ltac:(public_law)
    ltac:(public_law) ltac:(public_law) ltac:(public_law) ltac:(public_law)
    ltac:(public_law) ltac:(public_law).
End Branch.
