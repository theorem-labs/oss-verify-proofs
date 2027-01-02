(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrepare Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBufferMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StrErrorStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU PinnedWriteAU PinnedWriteAtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectSuccessAU GzipPositiveGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedCompDirectAU.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstAhSAU NativeWriteSpecAU DAUSImg GzWriteSAU GzWriteDSAU GzCallAU GzLeafStateAU GzLeafKeepAU GzRepsCKeepAU GzBufAsanKeepAU GzBufAsanKeepInstAU
  GzCallInstFkSAU GzRclientInstSAU GzMemsetLawAU GzFpKeepSAU GzAclientDownAU LocPin0InstSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WriterFakeAlignmentAU WriterClientAU DriverCloseDepthA PinnedGzipCloseAU GzipPositiveCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PinnedZeroAU WriterHeadAU WriterDirectAU WriterContinuationAU GlobalShadowAU GzLocpinXsysTopAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstLawsSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Section Branch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation compression f :=
    (write_spec f (GzCallInstSAU.gzc_aclientA AI)
      GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA).

  #[local] Abbreviation writer f :=
    (write_spec f (GzCallInstSAU.gzc_aclientA AI) GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA
      StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA).
  Definition buffered := writer (@WriterContinuationAU.wr_buf_stmtA rc).
  Definition write := writer (@NativeWriteSpecAU.gz_write_stmtAU rc).
  Definition zero := write_spec (@PinnedWriteAU.gz_zero_stmtAU rc) GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA.

  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity.
  Local Ltac inst := first [exact GlobalShadowAU.gs_frame_AI_SA|exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU|solve [region]|solve [split;region]|assumption].
  Local Ltac num := lazymatch goal with | |- @eq Z _ _ => vm_compute;reflexivity | |- _ < _ => apply Z.ltb_lt;vm_compute;reflexivity| |- _ <= _ => apply Z.leb_le;vm_compute;reflexivity end.
  Lemma buf_asan : @GzBufAsanKeepAU.GZA_BUF_ASAN_KEEP rc DAUSImg.psegsAUS AddrAUS.img_lo AddrAUS.img_hi (GzCallInstSAU.gzc_AHEAPA AI)
    (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv) (GzCallInstSAU.gzc_aclientA AI).
  Proof. exact (GzipBufferMemoryAU.buf_asan resv). Qed.
  Local Ltac field := lazymatch goal with
  | |- context[GzCallAU.GZA_PRE_FRAME] => eapply GzCallInstSAU.gzc_pre_frameA;try solve [inst]
  | |- context[GzCallAU.GZA_SYS_PRE] => eapply GzCallInstSAU.gzc_sys_pre_lawA;try solve [inst]
  | |- context[GzCallAU.GZA_ERRNO_CELL] => eapply GzCallInstSAU.gzc_errno_cell_lawA;try solve [inst]
  | |- context[GzCallAU.GZA_AHEAP_BELOW] => eapply GzCallInstSAU.gzc_aheap_below_lawA;try solve [inst]
  | |- context[GzCallAU.GZA_AHEAP_FP] => eapply GzCallInstSAU.gzc_aheap_fp_lawA;try solve [inst]
  | |- context[GzCallAU.GZA_APRES_STK] => eapply GzCallInstSAU.gzc_apres_stk_lawA;try solve [inst]
  | |- context[GzCallAU.GZA_RT_SHBASE] => eapply GzCallInstSAU.gzc_rt_shbase_lawA;try solve [inst]
  | |- context[GzLeafStateAU.GZA_DEFREP_HEAP_FRAME] => apply GzLeafKeepAU.gz_defrep_frame_of_keepA;exact GzRepsCKeepAU.gz_defrepCA_keepA
  | |- context[GzLeafStateAU.GZA_INFREP_HEAP_FRAME] => apply GzLeafKeepAU.gz_infrep_frame_of_keepA;exact GzRepsCKeepAU.gz_infrepCA_keepA
  | |- context[GzCallAU.GZA_APRES_CLIENT] => eapply GzCallInstSAU.gzc_apres_clientA;try solve [inst]
  | |- context[LocPin0InstSAU.GZA_LOCPIN0_FRAME] => eapply LocPin0InstSAU.gzc_locpin0_frameA;try solve [inst]
  | |- context[GzBufAsanKeepAU.GZA_BUF_ASAN_KEEP] => exact buf_asan
  | |- context[GzCallAU.GZA_SYS_PUSH] => eapply GzCallInstSAU.gzc_sys_pushA;try solve [inst]
  | |- context[GzCallAU.GZA_ERRNO_PUSH] => eapply GzCallInstSAU.gzc_errno_pushA;try solve [inst]
  | |- context[GzCallAU.GZA_AHEAP_FRAME] => eapply GzCallInstSAU.gzc_aheap_frameA;try solve [inst]
  | |- context[GzCallAU.GZA_RAUXV_FRAME] => eapply GzCallInstSAU.gzc_rauxv_frameA;try solve [inst]
  | |- context[GzCallAU.GZA_SCHED_FRAME] => eapply GzCallInstSAU.gzc_sched_frameA;try solve [inst]
  | |- context[GzCallAU.GZA_RT_FRAME] => eapply GzCallInstSAU.gzc_rt_frameA;try solve [inst]
  | |- context[GzCallAU.GZA_GLOB_FRAME] => eapply GzCallInstSAU.gzc_glob_frameA;try solve [inst]
  | |- context[GzCallAU.GZA_SYS_WR] => eapply GzCallInstSAU.gzc_sys_wrA;try solve [inst]
  | |- context[GzCallAU.GZA_ERRNO_WR] => eapply GzCallInstSAU.gzc_errno_wrA;try solve [inst]
  | |- context[GzCallAU.GZA_APRES_TRANS] => eapply GzCallInstSAU.gzc_apres_transA;try solve [inst]
  | |- context[GzCallAU.GZA_APRES_MONO] => eapply GzCallInstSAU.gzc_apres_monoA;try solve [inst]
  | |- context[GzCallAU.GZA_APRES_LIST] => eapply GzCallInstSAU.gzc_apres_listA;try solve [inst]
  | |- context[GzCallAU.GZA_ACLIENT_STKSH] => eapply GzCallInstSAU.gzc_aclient_stkshA;try solve [inst]
  | |- context[GzCallAU.GZA_ACLIENT_ABOVE] => eapply GzCallInstSAU.gzc_aclient_aboveA;try solve [inst]
  | |- context[GzCallAU.GZA_XSYS_OFF_STKSH] => eapply GzCallInstSAU.gzc_xsys_off_stkshA;try solve [inst]
  | |- context[GzCallAU.GZA_SYS_NEXT] => eapply GzCallInstSAU.gzc_sys_nextA;try solve [inst]
  | |- context[GzCallAU.GZA_ERRNO_NEXT] => eapply GzCallInstSAU.gzc_errno_nextA;try solve [inst]
  | |- context[LocPin0InstSAU.GZA_LOCPIN0_APRES] => eapply LocPin0InstSAU.gzc_locpin0_apresA;try solve [inst]
  | |- context[GzCallAU.GZA_ERRNO_ZAPART] => eapply GzCallInstSAU.gzc_errno_zapartA;try solve [inst]
  | |- context[GzCallAU.GZA_XSYS_BELOW] => eapply GzCallInstSAU.gzc_xsys_belowA;try solve [inst]
  | |- context[GzCallAU.GZA_AHEAP_OFF_SHADOW] => eapply GzCallInstSAU.gzc_aheap_off_shadowA;try solve [inst]
  | |- context[GzCallAU.GZA_AHEAP_OFF_LOCALE] => eapply GzCallInstSAU.gzc_aheap_off_localeA;try solve [inst]
  | |- context[GzCallAU.GZA_AHEAP_WIN] => eapply GzCallInstSAU.gzc_aheap_winA;try solve [inst]
  | |- context[GzRclientLawsAU.GZA_ACLIENT_FRESH] => eapply GzRclientInstSAU.gzc_aclient_freshA;try solve [inst]
  | |- context[GzRclientLawsAU.GZA_APRES_NONCLIENT] => eapply GzRclientInstSAU.gzc_apres_nonclientA;try solve [inst]
  | |- context[GzCallAU.GZA_ACLIENT_HEAP] => eapply GzCallInstSAU.gzc_aclient_heapA;try solve [inst]
  | |- context[GzCallAU.GZA_AHEAP_ID_EQ] => eapply GzCallInstSAU.gzc_aheap_id_eqA;try solve [inst]
  | |- context[GzCallAU.GZA_AHEAP_WR] => eapply GzCallInstSAU.gzc_aheap_wrA;try solve [inst]
  | |- context[GzCallAU.GZA_APRES_WR] => eapply GzCallInstSAU.gzc_apres_wr_lawA;try solve [inst]
  | |- context[GzCallAU.GZA_RAUXV_WR] => eapply GzCallInstSAU.gzc_rauxv_wrA;try solve [inst]
  | |- context[GzCallAU.GZA_SCHED_WR] => eapply GzCallInstSAU.gzc_sched_wrA;try solve [inst]
  | |- context[GzCallAU.GZA_RT_WR] => eapply GzCallInstSAU.gzc_rt_wrA;try solve [inst]
  | |- context[GzCallAU.GZA_GLOB_WR] => eapply GzCallInstSAU.gzc_glob_wrA;try solve [inst]
  | |- context[GzCallAU.GZA_STKSH_WR] => eapply GzCallInstSAU.gzc_stksh_wrA;try solve [inst]
  | |- context[GzAclientDownAU.GZA_ACLIENT_DOWN] => eapply GzAclientDownAU.aclient_addr_downA;try solve [inst]
  | |- context[WriterClientAU.GZA_ACLIENT_RELIST] => eapply WriterClientAU.aclient_addr_relistA;try solve [inst]
  end.
  Local Ltac laws :=
    first [solve [apply GzipRuntimePinAU.across_call;[eapply LocPin0InstSAU.gzc_locpin0_apresA;solve [split;num|region|inst]|exact GzipRuntimePinAU.native_client]]
      |solve [apply GzipRuntimePinAU.across_stack;apply LocPin0InstSAU.gzc_locpin0_frameA;split;num]
      |solve [apply GzipRuntimePinAU.outside_controls; inst]
      |solve [apply GzipRuntimePinAU.outside_heap;apply GzCallInstSAU.gzc_aheap_off_localeA;split;num]
      |
    first [solve [field]|num|assumption|exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU
      |exact (GzCallInstSAU.gzc_aheap_posA AI AciLocaleSAU.LOCP_SAU ltac:(split;num))
      |apply LocPin0InstSAU.gzc_locpin0_frameA;split;num
      |apply GzCallInstSAU.gzc_aheap_off_localeA;split;num
      |exact (GzCallInstSAU.gzc_aheap_winA AI AciLocaleSAU.LOCP_SAU ltac:(split;num))
      |apply GzFpKeepSAU.fpk_a_of;[apply GzCallInstSAU.gzc_aheap_blk_eqA|apply GzCallInstFkSAU.gzc_aheap_ptr_nodupA]
      |exact (GzCallInstFkSAU.gzc_aheap_fk_apartA AI)
      |intros m sy cells;exact (SysCellsP.sys_cells_wf _ _ _ _ cells)]].
  Definition world := (base (@WriterDirectAU.gwdA_inv rc))
    AciLocaleSAU.LOCP_SAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzStackDepthsSA.DEFL_STACK_SA
    GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA.
  Definition context := (base (@WriterDirectAU.gwdA_ctx rc))
    AciLocaleSAU.LOCP_SAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzStackDepthsSA.DEFL_STACK_SA
    GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws).
  Definition store := (base (@WriterDirectAU.gwdA_storeI rc))
    AciLocaleSAU.LOCP_SAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA (GzCallInstSAU.gzc_aclientA AI)
    GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A
    GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU
    GzStackDepthsSA.ERRNO_STACK_SA ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws).
  Definition finish := (base (@WriterDirectAU.gwdA_exit rc))
    AciLocaleSAU.LOCP_SAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzStackDepthsSA.DEFL_STACK_SA
    GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws).
  Definition compress_call (compression_contract : PinnedGzipCloseAU.compress resv) := (base (@WriterDirectAU.gwdA_call rc))
    AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    (GzCallInstSAU.gzc_aclientA AI) GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
    TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA
    StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA ltac:(laws) ltac:(laws)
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
    (GzipPositiveCloseAU.writer_compression resv compression_contract).
  Definition input := (base (@WriterDirectAU.gwdA_buf rc))
    AciLocaleSAU.LOCP_SAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA (GzCallInstSAU.gzc_aclientA AI)
    GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A
    GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU
    GzStackDepthsSA.ERRNO_STACK_SA ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws).
  Definition inner_pre := (base (@WriterDirectAU.gwdA_pre rc))
    AciLocaleSAU.LOCP_SAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzStackDepthsSA.DEFL_STACK_SA
    GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws) ltac:(laws) ltac:(laws)
    ltac:(laws) ltac:(laws).

  Theorem head (init:PinnedGzipCloseAU.initialize resv) (z:zero) : buffered -> writer (@WriterContinuationAU.wr_dir_stmtA rc) -> write.
  Proof.
    apply WriterHeadAU.gz_write_headAU;try solve [laws].
  Qed.
  Theorem direct (comp:PinnedGzipCloseAU.compress resv) : writer (@WriterContinuationAU.wr_dir_stmtA rc).
  Proof.
    pose proof (GzipPositiveCloseAU.writer_compression resv comp) as full.
    apply WriterDirectAU.gz_write_dirA;try solve [laws].
  Qed.
  Theorem zero_link (comp:PinnedGzipCloseAU.compress resv) (init:PinnedGzipCloseAU.initialize resv) :
    GzipPrepare.Spec.contract GzipPrepare.Spec.Fill
      (GzipPrepare.Combined.image resv GzipPrepare.Spec.Fill).
  Proof.
    apply (GzipPrepare.Combined.lift resv GzipPrepare.Spec.Fill). change zero.
    destruct (GzipPositiveCloseAU.complete resv comp) as (full & short).
    unfold zero. eapply PinnedZeroAU.gz_zero_okA with (Tc:=8) (aclientS := GzCallInstSAU.gzc_aclientA AI);
      try solve [laws | exact (GzCallInstAhSAU.gzc_aheap_blk_shA AI) | apply GzCallInstSAU.gzc_aheap_blk_eqA | exact GzMemsetLawAU.gzc_rt_memset_lawA].
    exact GzCallInstSAU.gzc_xsys_belowA.
  Qed.

  Theorem zero_from (comp:PinnedGzipCloseAU.compress resv) (init:PinnedGzipCloseAU.initialize resv) : zero.
  Proof. exact (GzipPrepare.Combined.lower resv GzipPrepare.Spec.Fill (zero_link comp init)). Qed.
  Theorem implementation (comp:PinnedGzipCloseAU.compress resv) (init:PinnedGzipCloseAU.initialize resv) : buffered -> write.
  Proof. intro small. exact (head init (zero_from comp init) small (direct comp)). Qed.
End Branch.
