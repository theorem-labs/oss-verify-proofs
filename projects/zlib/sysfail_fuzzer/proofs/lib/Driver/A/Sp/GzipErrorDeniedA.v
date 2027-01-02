(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDirectPfSAK.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseStmtSA GzErrorCaseDSA GzipMallocNativeA GzipMallocCallA GzipGrantedPathA GzipMessageCalibrationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMallocTailI.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipMessageEntryA GzipMessageAllocationA GzipPrintExecuteA GzipErrorResultA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedSequenceA LocPin0InstSA GzDpostSeqA GzDpostMonoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Gz_initKitSA GzipRuntimePinA GzErrorNullKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import ListNotations.
Local Open Scope Z_scope.

Section Initialize.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation native f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv) (GzCallInstSA.gzc_aclientA AI) resv (fun _ _ => True)
    GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzStackDepthsSA.GZERROR_STACK_SA AciLocaleSA.LOCP_SA).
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
  Local Ltac native_law := first [exact GzRepsCKeepA.gz_defrepCA_keepA |exact GzRepsCKeepA.gz_infrepCA_keepA
      |exact AMallocTailI.AI_SA_tail8 |intros m H; exact (proj1 H)
      |apply GzCallInstSA.gzc_locale_wrA; boundary |apply GzCallInstSA.gzc_apres_shiftA; boundary
      |apply GzCallInstSA.gzc_xsys_belowA |eapply GzCallInstSA.gzc_pre_frameA; boundary
      |eapply GzipMallocCallA.malloc_spec_of_trampA; first [boundary|apply GzipMallocNativeA.tramp_mallocA_ok]
      |solve [boundary] |solve [call_law]].

  Theorem allocation_denied : native (@GzErrorCaseStmtSA.gzerr_caseD_oom_stmtA rc).
  Proof.
    eapply GzErrorCaseDSA.gzerr_caseD_oomA with (AI := AI); native_law.
  Qed.

  Definition granted :=
    GzipGrantedPathA.granted_execution AI (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
      GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
      GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA
      GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)
      (GzCallInstSA.gzc_aclientA AI) resv (fun _ _ => True) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
      GzStackDepthsSA.GZERROR_STACK_SA AciLocaleSA.LOCP_SA.

  Lemma granted_from_trace :
    (forall L, ArmStmtSA.atraces_okA L -> List.In (ABase.AMALLOC_PC :: AddrAS.f_gz_error + 236 :: nil)%list (ABase.al_U L)) ->
    granted.
  Proof.
    intros trace. unfold granted. apply GzipGrantedPathA.reaches_formatter;
      first [exact trace|exact GzipMessageCalibrationA.shadow_kept|solve [intros m G; exact (proj1 G)]|native_law].
  Qed.
#[local] Abbreviation cpre := (@GzOpenSA.cpreA rc (AMalloc_iface.AHEAP AI)
  GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
  GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).

  #[local] Abbreviation depth := GzStackDepthsSA.GZERROR_STACK_SA.
  #[local] Abbreviation prefix := (GzipMessageAllocationA.prefix AI (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
    GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA
    GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv) resv depth).
  Local Notation wz := (Z_to_bv 64).
  Local Ltac with_laws := first [eassumption|exact GzipMessageCalibrationA.shadow_kept|solve [intros mem0 facts; exact (proj1 facts)]|solve [intros mem0 facts; exact facts]|native_law].

  Theorem from_saved_frame
      (ra sp gp tp t0 t1 t2 s0 s1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      F fc L RNG m st d LB LBL FK p g err s lo B j8 :
    GzipPrintShadowA.prefix_clean m -> gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
    0 < p -> gz_s32 err ->
    GzErrorCaseStmtSA.gzerr_msg_okA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      (GzCallInstSA.gzc_aclientA AI) (fun _ _ => True) RNG m LB LBL FK sp tp d p g text (Some s) ->
    GzPathS.gz_path_ok g ->
    GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
    GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA m tp ->
    cpre depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    rw_cells psegsAS m (bv_unsigned sp + -80) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegsAS m lo (bv_unsigned sp - 80) ->
    rw_cells psegsAS m (p+128) [C8 (wz 0)] ->
    u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
    let at_join := MS (mkR (wz (AddrAS.f_gz_error + 132)) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 text
       (wz (p+120)) (wz p) (wz err) (wz 0) a3 a4 a5 a6 a7 (wz (p+128)) (wz p) (wz SHB) (wz (Z.shiftr p 3 + SHB + 16))
       (wz err) s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (AddrAS.f_gz_error + 152)) fc None m (seg_rom psegsAS) in
    ImplA.implMDA RNG (GzOpenSA.gz_error_zA resv g err (Some s) d) st
      (GzipErrorResultA.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG m d LB LBL FK p g err s lo B) at_join.
  Proof.
    intros clean empty not_oom pos range msg path rep owned locale pre saved stack cell shadow at_join.
    pose proof (proj1 (proj2 (proj2 (proj2 msg)))) as limit.
    pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & traces & _)].
    assert (allocated : prefix ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 text F fc L RNG m st d LB LBL FK p g err s lo B at_join).
    { eapply GzipMessageAllocationA.from_ready; first [exact path|exact limit|
        solve [intros _; apply (ArmStmtSA.atraces_inA L _ traces); unfold ArmStmtSA.ATRACES_A; repeat first [left; reflexivity|right]]|idtac].
      all: try solve [with_laws].
      unfold at_join. eapply GzipMessageEntryA.from_frame with (AI:=AI) (str_out:=fun _ _ => True)
        (aclientS:=GzCallInstSA.gzc_aclientA AI) (gz_defrep:=GzRepsCA.gz_defrepCA) (gz_infrep:=GzRepsCA.gz_infrepCA)
        (LOCPS:=AciLocaleSA.LOCP_SA) (m1:=m) (j8:=j8);
        first [eassumption|apply munch_refl|apply wmono_refl|solve [intros mm facts; exact (proj1 facts)]|solve [intros mm facts; exact facts]|with_laws]. }
    destruct (GzErrorCaseStmtSA.gzerr_aefA d) eqn:failure.
    - eapply GzErrorCaseDSA.after_allocation with (AI:=AI) (str_out:=fun _ _ => True)
        (aclientS:=GzCallInstSA.gzc_aclientA AI) (LOCPS:=AciLocaleSA.LOCP_SA); with_laws.
    - eapply ImplAKit.implMDA_mono.
      + unfold ImplA.implMDA. eapply SysStepF.implF_epost_evtF.
        * eapply GzipGrantedPathA.after_allocation with (AI:=AI) (str_out:=fun _ _ => True)
            (aclientS:=GzCallInstSA.gzc_aclientA AI) (gz_defrep:=GzRepsCA.gz_defrepCA) (gz_infrep:=GzRepsCA.gz_infrepCA)
            (LOCPS:=AciLocaleSA.LOCP_SA) (GZERROR_DEPTH_SA:=depth) (rt_cellsS:=GzCallInstSA.gzc_rt_cellsA)
            (glob_shzS:=GzCallInstSA.gzc_glob_shzA) (atraces_okS:=ArmStmtSA.atraces_okA)
            (aresv_okS:=fun layout => AMalloc_iface.aresv_ok layout resv) (L:=L) (p:=p) (LB:=LB) (LBL:=LBL) (FK:=FK) (m:=m) (lo:=lo) (B:=B); with_laws.
        * intros [written next] R ms formatted. eapply GzipPrintExecuteA.print; eassumption.
      + intros r st' R final formatted. eapply GzipErrorResultA.after_print; first [eassumption|exact (proj1 (proj2 (proj1 msg)))].
  Qed.
  #[local] Abbreviation cpost := (@GzOpenSA.cpostA rc (AMalloc_iface.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
   
  Lemma after_effect D T L RNG R m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X :
    cpre D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
    cpost D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B R ->
    (forall a, GzipRuntimePinA.region AciLocaleSA.LOCP_SA tp a -> ~ X a) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> 0 < D ->
    cpre D T L R m' st' d' LB LBL' FK ra sp tp fc' lo B /\ GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m' tp.
  Proof.
    intros pre pin post off schedule config alloc positive.
    pose proof pre as [_ (_ & _ & even & _ & _ & _ & _ & _ & ticks & _)].
    eapply (PinnedSequenceA.gz_call_pre_nextA psegsAS AddrAS.img_lo AddrAS.img_hi (AMalloc_iface.AHEAP AI)
      (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
      GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA
      GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
      ArmStmtSA.atraces_okA (fun layout => AMalloc_iface.aresv_ok layout resv) AciLocaleSA.LOCP_SA)
      with (D:=D) (TICKS:=T) (X:=X);
      first [eassumption|solve [apply GzCallInstSA.gzc_errno_zapartA; boundary]|
        solve [apply GzipRuntimePinA.across_call; [eapply LocPin0InstSA.gzc_locpin0_apresA; boundary|exact GzipPrintShadowA.prefix_client]]|
        solve [apply GzipRuntimePinA.outside_controls; boundary]|native_law|lia].
  Qed.

  Lemma heap_off_pin D T L R m st d LB LBL FK ra sp tp fc lo B (X : Z -> Prop) :
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B ->
    (forall a, X a -> exists k, In k (LB ++ LBL) /\
       LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    forall a, GzipRuntimePinA.region AciLocaleSA.LOCP_SA tp a -> ~ X a.
  Proof.
    intros pre own.
    pose proof pre as [(heap & _) (thread & _)].
    intros a at_pin touched. destruct (own a touched) as (k & member & interior).
      assert (live : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; now apply in_map).
      assert (sep : GzipRuntimePinA.heap_law (AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_RATPA AciLocaleSA.LOCP_SA).
      { apply GzipRuntimePinA.outside_heap. apply GzCallInstSA.gzc_aheap_off_localeA; boundary. }
      apply (sep L R _ _ m (GzCallA.to_ablockS k) a heap live interior). now rewrite <- thread.
  Qed.

   
  Lemma stores_after D T L R R' m0 m m' st0 st d0 d LB LBL LBL' FK ra sp tp fc fc' lo B X W :
    cpre D T L R m0 st0 d0 LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp ->
    cpost D sp tp L R LB LBL FK X lo m0 st d m LBL' fc' B R' ->
    (forall a, X a -> exists k, In k (LB ++ LBL) /\
       LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    DState.d_sched32 d = DState.d_sched32 d0 -> DState.d_cfg d = DState.d_cfg d0 ->
    DState.d_alloc_n d = DState.d_alloc_n d0 -> 0 < D -> lo <= bv_unsigned sp ->
    Frame.munch W m m' -> Frame.wmono psegsAS m m' ->
    GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA LB LBL' FK) lo (bv_unsigned sp) X W ->
    mem_inv psegsAS m' -> Frame.stk psegsAS m' lo (bv_unsigned sp) ->
    cpost D sp tp L R LB LBL FK X lo m0 st d m' LBL' fc' B R'.
  Proof.
    intros pre pin before own schedule cfg alloc depth fit changed mono allowed live stack.
    pose proof (heap_off_pin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre own) as off.
    destruct (after_effect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre pin before off schedule cfg alloc depth) as [current _].
    assert (store : cpost D sp tp L R' LB LBL' FK X lo m st d m' LBL' fc' B R').
    { eapply GzDpostSeqA.gz_call_post_wrA with (spk:=lo);
        first [exact current|exact changed|exact mono|exact allowed|exact live|exact stack|solve [split; lia]|solve [native_law]]. }
    eapply GzDpostMonoA.gz_call_post_monoA with (X:=fun y => X y \/ X y).
    - apply GzCallInstSA.gzc_apres_monoA.
    - eapply GzDpostSeqA.gz_call_post_transA; first [exact before|exact store|solve [native_law]].
    - intros y [h|h]; exact h.
  Qed.

  Lemma nested_call inner_depth inner_ticks (positive : 0 < inner_depth) D T n L RNG R m m' st st' d d' LB LBL FK ra ret sp tp fc lo B X :
    n + inner_depth <= D -> 0 <= n -> n mod 16 = 0 -> inner_ticks <= T ->
    lo <= bv_unsigned sp - n -> bv_unsigned ret mod 2 = 0 ->
    cpre D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
    cpost D sp tp L RNG LB LBL FK X lo m st' d' m' LBL fc B R ->
    (forall a, X a -> exists k, In k (LB ++ LBL) /\
       LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d' = DState.d_alloc_n d ->
    Frame.stk psegsAS m' lo (bv_unsigned sp - n) ->
    cpre inner_depth inner_ticks L R m' st' d' LB LBL FK ret (Z_to_bv 64 (bv_unsigned sp - n)) tp fc lo B /\
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m' tp /\ cpre D T L R m' st' d' LB LBL FK ra sp tp fc lo B.
  Proof.
    intros space n0 align ticks fit even pre pin post own sched cfg alloc stack.
    pose proof (heap_off_pin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre own) as off.
    destruct (after_effect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre pin post off sched cfg alloc ltac:(lia))
      as [current pinned]. split; [|exact (conj pinned current)].
    eapply (GzDpostSeqA.gz_call_pre_pushA psegsAS AddrAS.img_lo AddrAS.img_hi (AMalloc_iface.AHEAP AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
      GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA
      GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun layout => AMalloc_iface.aresv_ok layout resv))
      with (ra:=ra) (D:=D) (TICKS:=T) (m:=m');
      [apply GzCallInstSA.gzc_pre_frameA; boundary|apply GzCallInstSA.gzc_sys_pre_lawA|apply GzCallInstSA.gzc_sys_pushA|
       apply GzCallInstSA.gzc_errno_pushA|exact current|exact positive|clear -space; lia|clear -n0; lia|exact fit|
       replace (bv_unsigned sp - (bv_unsigned sp - n)) with n by ring; exact align|exact ticks|exact even|
       split; [apply Frame.wmono_refl|reflexivity]|exact (proj1 (proj2 (proj1 post)))|exact stack].
  Qed.

  Definition nested_error := nested_call depth GzOpenS.GZERROR_TICKS ltac:(apply Z.ltb_lt; reflexivity).

  Lemma caller_return_then D T n inner L R R' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X cs :
    let q := bv_unsigned sp - n in let sk := Z_to_bv 64 q in
    0 < inner -> inner mod 8 = 0 -> 0 < n -> n mod 8 = 0 -> n + inner <= D ->
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B ->
    cpost inner sk tp L R LB LBL FK X lo m st' d' m' LBL' fc' B R' ->
    (forall a, X a -> exists k, In k (LB ++ LBL) /\
       LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    rw_cells psegsAS m q cs -> Z.of_nat (cells_size cs) = n ->
    rw_cells psegsAS m' q cs /\
    forall final, GzCallA.gz_stk_chgA psegsAS q (bv_unsigned sp) m' final ->
      mem_inv psegsAS final -> Frame.stk psegsAS final q (bv_unsigned sp) ->
      cpost D sp tp L R LB LBL FK X lo m st' d' final LBL' fc' B R'.
  Proof.
    intros q sk inner0 inner8 n0 n8 room pre post owned saved span.
    pose proof pre as [(heap & _ & _ & _ & upper & system_ & _ & _ & floor & _ & _ & _ & sh0 & shw & _)
      (thread & align & _ & _ & high & _)].
    destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ system_) as (_ & _ & stackroom).
    unfold GzCallA.GZA_PAGE in floor. pose proof (@ATOP_lo rc). unfold ATOP_MIN in *.
    assert (qval : bv_unsigned sk = q) by (unfold sk; apply unsigned_lit; unfold q; lia).
    assert (floor_q : ATOP <= q) by (unfold q; lia).
    assert (qrange : q <= 2^47) by (unfold q; lia).
    assert (q8 : q mod 8 = 0) by (unfold q; clear -align n8; Z.div_mod_to_equations; lia).
    assert (shadow_off : forall a, 0 <= a < 2^47 -> ~ X (ShadowA.shadow_of a)).
    { intros a range touch. destruct (owned _ touch) as (k & listed & inside).
      apply (GzCallInstSA.gzc_aheap_off_shadowA AI L R _ _ m k a heap); [|exact range|exact inside].
      unfold GzCallA.gz_blocksA; apply in_or_app; left; now apply in_map. }
    assert (below : forall a, X a -> a < ATOP).
    { intros a touch. destruct (owned _ touch) as (k & listed & inside).
      assert (member : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; now apply in_map).
      pose proof (GzCallInstSA.gzc_aheap_below_lawA AI L R _ _ m _ heap member) as [_ [_ h]].
      change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in h. lia. }
    assert (saved' : rw_cells psegsAS m' q cs).
    { rewrite <-qval. eapply GzDirectPfSAK.gzd_frame_backA with (RATPA:=GzCallInstSA.gzc_RATPA) (aclientS:=GzCallInstSA.gzc_aclientA AI);
        first [exact post|exact thread|solve [apply GzCallInstSA.gzc_apres_clientA]|solve [apply GzCallInstSA.gzc_aclient_aboveA]|
          solve [apply GzCallInstSA.gzc_xsys_belowA]|now rewrite qval|solve [rewrite qval,span; unfold q; lia]|
          solve [intros a h x; rewrite qval in h; specialize (below a x); lia]]. }
    split; [exact saved'|]. intros final changed final_inv final_stack.
    assert (expanded : cpost (D-n) sk tp L R LB LBL FK X lo m st' d' m' LBL' fc' B R').
    { eapply GzDpostSeqA.gz_call_post_depthA with (aclientS:=GzCallInstSA.gzc_aclientA AI) (RATPA:=GzCallInstSA.gzc_RATPA) (Dk':=inner);
        first [exact post|exact thread|exact inner0|solve [native_law]|solve [apply GzCallInstSA.gzc_aclient_stkshA]|
          solve [rewrite qval; unfold q; lia]|lia|
          solve [rewrite qval; clear -q8 inner8; Z.div_mod_to_equations; lia]|
          solve [intros a h; apply shadow_off; rewrite qval in h; unfold q in h; lia]|
          solve [intro gap; rewrite qval; eapply (GzDpostSeqA.shok_sub psegsAS m (bv_unsigned sp-D) D); [exact (conj sh0 shw)|unfold q; lia..]]]. }
    eapply GzDpostSeqA.gz_call_post_seqA with (aclientS:=GzCallInstSA.gzc_aclientA AI) (sp_k:=sk)
      (Dk:=D-n) (m1:=m) (m2:=m') (Xk:=X);
      first [exact pre|exact expanded|solve [native_law]|solve [apply GzCallInstSA.gzc_rauxv_frameA; boundary]|
        solve [apply GzCallInstSA.gzc_sched_frameA; boundary]|solve [apply GzCallInstSA.gzc_rt_frameA; boundary]|
        solve [apply GzCallInstSA.gzc_aclient_stkshA; boundary]|solve [rewrite qval; unfold q; lia]|lia|
        solve [rewrite qval; exact q8]|solve [split; [apply Frame.wmono_refl|reflexivity]]|
        exact final_inv|solve [rewrite qval; exact changed]|solve [rewrite qval; exact final_stack]|solve [intros a hx; exact hx]|
        solve [intros a h; apply shadow_off; rewrite qval in h; lia]].
  Qed.

  Lemma caller_return D T n inner L R R' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X cs :
    let q := bv_unsigned sp - n in let sk := Z_to_bv 64 q in
    0 < inner -> inner mod 8 = 0 -> 0 < n -> n mod 8 = 0 -> n + inner <= D ->
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B ->
    cpost inner sk tp L R LB LBL FK X lo m st' d' m' LBL' fc' B R' ->
    (forall a, X a -> exists k, In k (LB ++ LBL) /\
       LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    rw_cells psegsAS m q cs -> Z.of_nat (cells_size cs) = n ->
    cpost D sp tp L R LB LBL FK X lo m st' d' m' LBL' fc' B R' /\ rw_cells psegsAS m' q cs.
  Proof.
    intros q sk inner0 inner8 n0 n8 room pre post owned saved span.
    destruct (caller_return_then D T n inner L R R' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X cs
      inner0 inner8 n0 n8 room pre post owned saved span) as (kept & finish).
    split; [|exact kept]. apply finish; [split; [apply Frame.wmono_refl|reflexivity]|exact (proj1 (proj2 (proj1 post)))|].
    pose proof (Frame.stk_of_rw_cells psegsAS _ _ _ kept) as stack. rewrite span in stack.
    replace (bv_unsigned sp-n+n) with (bv_unsigned sp) in stack by ring. exact stack.
  Qed.

  Lemma next_call L RNG R m m' st st' d LB LBL FK ra sp tp fc lo B p g b :
    let d' := DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)) in
    let blocks := LibBlkMapA.lremA b (DState.d_blocks d) LBL in
    let cleared := GzErrorNullKitSA.gzerr_nullA g (gz_err g) in
    cpre depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
    GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
    GzipMemErrorA.released sp tp fc L RNG LB LBL FK lo B p g m d b cleared st' R m' ->
    cpre depth GzOpenS.GZERROR_TICKS L R m' st' d' LB blocks FK ra sp tp fc lo B /\
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m' tp.
  Proof.
    intros d' blocks cleared pre pin rep owned effects.
    pose proof pre as [(heap & _) (thread & _ & even & _ & _ & _ & _ & _ & ticks & _)].
    destruct effects as (post & _). pose proof rep as (pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no &
      ao & p1 & p2 & z1 & z2 & self & _).
    assert (off : forall a, GzipRuntimePinA.region AciLocaleSA.LOCP_SA tp a ->
         ~ GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g a).
    { intros a region_at touch. destruct (Gz_initKitSA.gziA_errx_blk _ LBL p g a owned self touch) as (k & member & inside & _).
      assert (live : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; now right).
      assert (sep : GzipRuntimePinA.heap_law (AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_RATPA AciLocaleSA.LOCP_SA).
      { apply GzipRuntimePinA.outside_heap. apply GzCallInstSA.gzc_aheap_off_localeA; boundary. }
      apply (sep L RNG _ _ m (GzCallA.to_ablockS k) a heap live inside).
      now rewrite <- thread. }
    assert (same_ticks : DState.d_alloc_n d' = DState.d_alloc_n d) by (destruct d; reflexivity).
    eapply after_effect; first [eassumption|solve [destruct d;reflexivity]|solve [unfold depth,GzStackDepthsSA.GZERROR_STACK_SA; lia]].
  Qed.
End Initialize.
