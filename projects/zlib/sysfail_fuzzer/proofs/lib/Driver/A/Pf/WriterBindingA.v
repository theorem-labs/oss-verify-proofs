(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrepare Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBufferMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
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
  #[local] Abbreviation write_spec f := (base f AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation compression f :=
    (write_spec f (GzCallInstSA.gzc_aclientA AI)
      GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).

  #[local] Abbreviation writer f :=
    (write_spec f (GzCallInstSA.gzc_aclientA AI) GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA
      GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
  Definition buffered := writer (@WriterContinuationA.wr_buf_stmtA rc).
  Definition write := writer (@NativeWriteSpecA.gz_write_stmtA rc).
  Definition zero := write_spec (@PinnedWriteA.gz_zero_stmtA rc) GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA GzWriteSA.GZZERO_TICKS_A.

  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity.
  Local Ltac inst := first [exact AInstanceFSA.AI_SA_tp16|exact GlobalShadowA.gs_frame_AI_SA|exact GzVprintfTopLawsA.gzv_top_locpin_xsysA|solve [region]|solve [split;region]|assumption].
  Local Ltac num := lazymatch goal with | |- @eq Z _ _ => vm_compute;reflexivity | |- _ < _ => apply Z.ltb_lt;vm_compute;reflexivity| |- _ <= _ => apply Z.leb_le;vm_compute;reflexivity end.
  Lemma buf_asan : @GzBufAsanKeepA.GZA_BUF_ASAN_KEEP rc DASImg.psegsAS AddrAS.img_lo AddrAS.img_hi (GzCallInstSA.gzc_AHEAPA AI)
    (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L resv) (GzCallInstSA.gzc_aclientA AI).
  Proof. exact (GzipBufferMemoryA.buf_asan resv). Qed.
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
  | |- context[GzBufAsanKeepA.GZA_BUF_ASAN_KEEP] => exact buf_asan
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
  Definition world := (base (@WriterDirectA.gwdA_inv rc))
    AciLocaleSA.LOCP_SA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzStackDepthsSA.DEFL_STACK_SA
    GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA.
  Definition context := (base (@WriterDirectA.gwdA_ctx rc))
    AciLocaleSA.LOCP_SA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzStackDepthsSA.DEFL_STACK_SA
    GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws).
  Definition store := (base (@WriterDirectA.gwdA_storeI rc))
    AciLocaleSA.LOCP_SA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA (GzCallInstSA.gzc_aclientA AI)
    GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA
    GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA
    GzStackDepthsSA.ERRNO_STACK_SA ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws).
  Definition finish := (base (@WriterDirectA.gwdA_exit rc))
    AciLocaleSA.LOCP_SA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzStackDepthsSA.DEFL_STACK_SA
    GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws).
  Definition compress_call (compression_contract : PinnedGzipCloseA.compress resv) := (base (@WriterDirectA.gwdA_call rc))
    AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    (GzCallInstSA.gzc_aclientA AI) GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
    GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA
    GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    (proj1 (GzipPositiveCloseA.complete resv compression_contract)).
  Definition input := (base (@WriterDirectA.gwdA_buf rc))
    AciLocaleSA.LOCP_SA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA (GzCallInstSA.gzc_aclientA AI)
    GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA
    GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA
    GzStackDepthsSA.ERRNO_STACK_SA ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws).
  Definition inner_pre := (base (@WriterDirectA.gwdA_pre rc))
    AciLocaleSA.LOCP_SA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzStackDepthsSA.DEFL_STACK_SA
    GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws).

  Theorem head (init:PinnedGzipCloseA.initialize resv) (z:zero) : buffered -> writer (@WriterContinuationA.wr_dir_stmtA rc) -> write.
  Proof.
    apply WriterHeadA.gz_write_headA;try solve [laws].
  Qed.
  Theorem direct (comp:PinnedGzipCloseA.compress resv) : writer (@WriterContinuationA.wr_dir_stmtA rc).
  Proof.
    destruct (GzipPositiveCloseA.complete resv comp) as (full & short).
    apply WriterDirectA.gz_write_dirA;try solve [laws].
  Qed.
  Theorem zero_link (comp:PinnedGzipCloseA.compress resv) (init:PinnedGzipCloseA.initialize resv) :
    GzipPrepare.Spec.contract GzipPrepare.Spec.Fill
      (GzipPrepare.Asan.image resv GzipPrepare.Spec.Fill).
  Proof.
    apply (GzipPrepare.Asan.lift resv GzipPrepare.Spec.Fill). change zero.
    destruct (GzipPositiveCloseA.complete resv comp) as (full & short).
    unfold zero. eapply PinnedZeroA.gz_zero_okA with (Tc:=8) (aclientS := GzCallInstSA.gzc_aclientA AI);
      try solve [laws | exact (GzPostFoldInstSA.gzc_aheap_blk_shA AI) | apply GzCallInstSA.gzc_aheap_blk_eqA | exact GzPostFoldInstSA.gzc_rt_memset_instA].
    exact GzCallInstSA.gzc_xsys_belowA.
  Qed.

  Theorem zero_from (comp:PinnedGzipCloseA.compress resv) (init:PinnedGzipCloseA.initialize resv) : zero.
  Proof. exact (GzipPrepare.Asan.lower resv GzipPrepare.Spec.Fill (zero_link comp init)). Qed.
  Theorem implementation (comp:PinnedGzipCloseA.compress resv) (init:PinnedGzipCloseA.initialize resv) : buffered -> write.
  Proof. intro small. exact (head init (zero_from comp init) small (direct comp)). Qed.
End Branch.
