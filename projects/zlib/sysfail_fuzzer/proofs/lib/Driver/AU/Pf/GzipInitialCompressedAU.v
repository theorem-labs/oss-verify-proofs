(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDeflCvSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInitialCompressedLiftAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInitialCompressedModel.
 
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU
  GzLeafKeepAU GzWriteSAU GzWriteAtSAU TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzLocpinXsysTopAU GzipCompEntryAU GzipCompGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ShadowA GzCallInstRtSAU F_tramp_sys_write.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCombinedLoopAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Step Mem ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzStateBlkA LibBlkMapA GzWrite_m ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU ZliftSKitA LocPin0SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf5AU GzipDirectFrameAU GzipDirectLiftAU
  GzipPositiveGuardAU GzipDirectStartAU GzipDirectInputAU GzipDirectMemoryAU GzipCombinedWritesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipStrerrorCallAU GzipErrorDeniedAU GzipCompressionReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipCompressErrorStateAU GzipDirectFailureStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipDirectErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitializeAU GzipInitNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrNullAU Gz_initKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunSPf GzipInitialResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
Module NativeHeap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module NativeFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Import ListNotations.
Local Open Scope Z_scope.

Section InitialCompressed.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation bind_depth f := (f GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation compression f := (write_spec f (GzCallInstSAU.gzc_aclientA AI) (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU)).
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac boundary :=
    first [exact AInstanceIshzSAU.AI_SA_free_ishz |exact GlobalShadowAU.gs_frame_AI_SA |solve [region] |solve [split; region]
      |solve [lazymatch goal with |- _ <= _ => apply Z.leb_le | |- _ < _ => apply Z.ltb_lt
                                | |- _ = _ => idtac end; reflexivity]
      |exact GzLocpinXsysTopAU.gzv_top_locpin_xsysAU
      |solve [split; apply Z.leb_le; reflexivity]].
  #[local] Abbreviation depth := (bind_depth GzWriteSAU.GZCOMP_DEPTH_AU).
  #[local] Abbreviation entry f := (f (GzCallInstSAU.gzc_AHEAPA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv) GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzCallInstSAU.gzc_sys_pre_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI)
    GzCallInstSAU.gzc_rt_shbase_lawA (GzCallInstSAU.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation initial_post := (@GzipCompEntryAU.gzcm_cpost_chgAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv) ltac:(apply GzCallInstSAU.gzc_pre_frameA; boundary)
    GzCallInstSAU.gzc_sys_pre_lawA GzCallInstSAU.gzc_errno_cell_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_apres_stk_lawA AI)).

  #[local] Abbreviation init_depth := (GzWriteSAU.GZINIT_DEPTH_AU GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
    GzStackDepthsSA.FREE_STACK_SA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA).
  #[local] Abbreviation cpre := (@GzDeflCvSAU.cpreA rc (NativeHeap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSAU.cpostA rc (NativeHeap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation finished := (@GzWriteSAU.gz_c_post_cAU rc (NativeHeap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

  Lemma refresh D T remaining L RNG R m m' st st' d d' LB LBL bs FK ra sp tp fc fc' lo B X :
    cpre D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
    cpost D sp tp L RNG LB LBL FK X lo m st' d' m' bs fc' B R ->
    (forall a, X a -> exists k, In k (LB ++ LBL) /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + T - remaining -> 0 < D ->
    cpre D remaining L R m' st' d' LB bs FK ra sp tp fc' lo B /\ GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m' tp.
  Proof.
    intros pre pin post own schedule config clock positive.
    pose proof pre as [_ (_ & _ & even & _ & _ & _ & _ & _ & budget & _)].
    pose proof (GzipErrorDeniedAU.heap_off_pin resv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre own) as off.
    eapply (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (NativeHeap.AHEAP AI)
      (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
      GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA
      GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
      ArmStmtSAU.atraces_okA (fun layout => NativeHeap.aresv_ok layout resv) AciLocaleSAU.LOCP_SAU)
      with (D:=D) (TICKS:=T) (X:=X) (ra:=ra) (fc:=fc);
      [apply GzCallInstSAU.gzc_sys_pre_lawA|apply GzCallInstSAU.gzc_sys_nextA|apply GzCallInstSAU.gzc_errno_nextA|
       apply GzipRuntimePinAU.across_call; [eapply LocPin0InstSAU.gzc_locpin0_apresA; boundary|exact GzipRuntimePinAU.native_client]|
       apply GzipRuntimePinAU.outside_controls; boundary|apply GzCallInstSAU.gzc_errno_zapartA; boundary|
       boundary|boundary|exact pre|exact pin|exact post|exact off|lia|exact even|exact schedule|exact config|
       exact (proj1 clock)|clear -clock budget; lia].
  Qed.

  Definition initialized_continuation := forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 : word)
      AL RNG R st st2 LB LBL bs FK m d g flush lo B p fc m2 d2 g' gh
      (u0 u1 u2 u3 u4 u5 u6 z10 z11 v2 v3 v4 v5 v6 v7 : word) F2 fc2 j1 j2,
    let SP := bv_unsigned sp in
    let X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g in
    0 <= flush <= 5 -> bv_signed a1 = flush -> gz_size g = 0 -> gz_direct g = 0 ->
    cpre depth 8 AL RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
    GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m d LBL p g ->
    GzipInitialCompressedModel.initialize g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((0,g'),gh) ->
    ZHooksS.gs0 d2 = ZHooksS.mkGS (ZHooksS.gs_tick gh) (DState.d_sched32 d) (DState.d_cfg d)
      (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) [] ->
    gz_size g' <> 0 -> gz_direct g' = 0 -> gz_avail_in g' = 0 -> gz_next_in g' = GpAt 0 ->
    gz_finish g' = gz_finish g -> gz_reset g' = gz_reset g ->
    GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m2 d2 bs p g' ->
    GzipCompressErrorStateAU.state m d LBL g m2 d2 bs g' p ->
    cpost depth sp tp AL RNG LB LBL FK X lo m st2 d2 m2 bs fc2 B R ->
    cpre depth 1 AL R m2 st2 d2 LB bs FK ra sp tp fc2 lo B ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m2 tp ->
    GzCallAU.gz_bkeepA d d2 LBL X -> GzCallAU.gz_lkeepA d d2 LBL bs ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (SP-272) 272 ->
    rw_cells psegsAUS m2 (SP-272) (GzCompPfAU.gzc_frameH j1 a1 (wa p) j2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzWriteSAU.gz_comp_zAU resv g' [] flush d2) st2
      (finished depth ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
      (GzCompPfAU.gzc_ms1 (wa GzCompPfAU.GZC_124) SP gp tp u0 u1 u2 s0 (wa (p+136)) p 
        z10 z11 v2 v3 v4 v5 v6 v7 s2 s3 (wa (-1)) s9 s10 s11 u3 u4 u5 u6 F2 GzCompPfAU.GZC_560 fc2 m2).

  Theorem initial : initialized_continuation -> compression (@GzipPositiveGuardAU.guarded rc) 8
    (fun g _ d => gz_size g = 0 /\ gz_direct g = 0 /\ GzipInitialResult.returned 0 g (ZHooksS.gs0 d)).
  Proof.
    intros continue. intros until B. intros (zero & direct & g' & gh & init_model) arg flush_word flush_ok handle bytes external allowed.
    first [intros origin locale pre | intros locale pre].
    pose proof handle as (mode & rep & have & ((relaxed & extra) & ptrcell) & owned).
    pose proof (GzCompRunSPf.wok_of_wokc0 g relaxed zero) as strict.
    pose proof relaxed as (_ & _ & _ & _ & _ & _ & _ & _ & buffers & _).
    destruct (buffers zero) as (noin & noout & nostr & empty).
    assert (room : 272 + init_depth <= depth) by (apply Z.leb_le; reflexivity).
    assert (ipos : 0 < init_depth) by (apply Z.ltb_lt; reflexivity).
    destruct (entry (@GzipCompEntryAU.gzcm_entryAU rc) depth 8 272 AL RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) pre rep owned)
      as (inv & stack & (floor & align & high & low & imglo) & (image & stack_rng) & sep & base_sh & fp & (pos & top) & below & depth_floor & listed).
    set (SP := bv_unsigned sp) in *.
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep) as (size_cell & _ & _ & _ & block).
    set (X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g).
    assert (own : forall x, X x -> exists b, In b (LB ++ LBL) /\ LibBlkMapA.ab3_addr b <= x < LibBlkMapA.ab3_addr b + LibBlkMapA.ab3_size b).
    { intros x hit. destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
      destruct (GzipDirectMemoryAU.footprint_block _ _ _ _ _ self owned hit) as (b & live & inside).
      exists b. split; [apply in_or_app; right; exact live|exact inside]. }
    assert (arg' : a0 = wa p) by (rewrite <- arg; symmetry; apply GzipCompEntryAU.gzcm_wz_unsignedAU).
    subst a0. rewrite zero in size_cell.
    apply GzErrNullAU.implMDA_prefixEAU. eapply GzipCompEntryAU.gzcm_evtF_wz_spAU.
    eapply (GzCompPfAU.gzc_headAU RNG _ p 0 SP lo m F fc);
      [exact inv|exact stack|exact floor|exact align|exact high|exact low|exact image|exact stack_rng|
       exact pos|exact size_cell|lia|exact base_sh|exact block|exact fp|exact sep| |intros impossible; contradiction].
    intros _ m1 j1 j2 moved mono inv1 stack1 saved0.
    pose proof (rw_cells_merge psegsAUS m1 (SP-272) [] [CB 120 j1; C8 a1; C8 (wa p); CB 32 j2]
      [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] saved0) as saved.
    cbn [app cells_size csize] in saved. lazymatch type of saved with rw_cells _ _ _ (CB _ ?v :: _) => set (junk:=v) in * end.
    pose proof (GzipCompEntryAU.gzcm_chg_of_munchAU m m1 272 lo SP ltac:(lia) moved mono) as changed.
    assert (whole : Frame.stk psegsAUS m1 lo SP).
    { pose proof (Frame.stk_of_rw_cells psegsAUS _ _ _ saved) as aboveframe.
      change (Frame.stk psegsAUS m1 (SP-272) (SP-272+272)) in aboveframe.
      replace (SP-272+272) with SP in aboveframe by ring. eapply Frame.stk_merge; [exact stack1|exact aboveframe|lia]. }
    pose proof (initial_post depth 8 AL RNG m m1 st d LB LBL FK ra sp tp fc lo B X pre changed inv1 whole) as first.
    set (ret := wa GzCompPfAU.GZC_124).
    destruct (GzipErrorDeniedAU.nested_call resv init_depth 8 ipos depth 8 272 AL RNG RNG m m1 st st d d LB LBL FK ra ret sp tp fc lo B X
      room ltac:(lia) eq_refl (Z.le_refl _) ltac:(unfold SP in *; lia) eq_refl pre locale first own eq_refl eq_refl eq_refl stack1)
      as (inner & pinned & current).
    assert (handle1 : GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m1 d LBL p g).
    { split; [exact mode|]. split.
      - eapply GzipCompEntryAU.gzcm_rep_chgAU; first [exact rep|exact owned|exact below|exact changed|
          solve [apply GzLeafKeepAU.gz_defrep_frame_of_keepA; exact GzRepsCKeepAU.gz_defrepCA_keepA]|
          solve [apply GzLeafKeepAU.gz_infrep_frame_of_keepA; exact GzRepsCKeepAU.gz_infrepCA_keepA]|idtac].
        intros b live. apply listed, in_or_app. now right.
      - split; [exact have|]. split; [|exact owned]. split; [exact (conj strict extra)|congruence]. }
    assert (ext_empty : ext = []) by (apply external; now right). subst ext.
    destruct (GzipInitialCompressedModel.fields _ _ _ _ direct init_model)
      as (direct2 & wanted & avail2 & ptr2 & fin2 & reset2).
    rewrite empty in avail2.
    pose proof (GzipInitialCompressedModel.runs _ flush _ _ _ (conj strict extra) zero flush_ok init_model) as (ready & _).
    apply evtF_done. unfold GzWriteSAU.gz_comp_zAU.
    eapply (GzipInitialCompressedLiftAU.enter (ModelA.amallocD resv) ModelA.afreeD RNG d g g' flush gh st);
      [exact (conj strict extra)|exact zero|exact flush_ok|exact init_model| |].
    - eapply (GzipInitializeAU.initialize resv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzipInitNativeA.initialize resv));
        [apply unsigned_lit; pose proof (@ATOP_hi rc); lia|exact handle1|exact zero|exact (allowed zero)|exact (proj1 pinned)|exact inner].
    - intros d2 st2 R ms normalized (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & bs & -> & second & bk & lk & handle2).
      assert (returned := GzipErrorDeniedAU.caller_return resv depth 8 272 init_depth AL RNG R m1 m2 st st2 d d2 LB LBL bs FK ra sp tp fc fc2 lo B X _
        ipos eq_refl ltac:(lia) eq_refl room current second own saved0 eq_refl).
      destruct returned as [outer saved2].
      assert (total : GzOpenSAU.cpostA (NativeHeap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA
          GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA
          GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA depth sp tp AL RNG LB LBL FK X lo m st2 d2 m2 bs fc2 B R).
      { eapply GzDpostMonoAU.gz_call_post_monoA with (X:=fun a => X a \/ X a); [apply GzCallInstSAU.gzc_apres_monoA| |tauto].
        eapply GzDpostSeqAU.gz_call_post_transA; first [exact first|exact outer|apply GzCallInstSAU.gzc_apres_transA|
          apply GzCallInstSAU.gzc_apres_monoA|apply GzCallInstSAU.gzc_apres_listA]. }
      pose proof handle2 as (_ & rep2 & _ & _ & owned2).
      pose proof rep2 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self2 & _).
      pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fp0 & _) _].
      destruct (Gz_initKitSAU.gziA_fp_after _ _ _ _ _ _ _ _ _ _ (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ total fp0 below self2) as (fp2 & span & _ & img2 & _).
      assert (frame2 : rng R (SP-272) 272).
      { eapply NativeFrame.rng_fpk; [exact (proj1 (proj1 total))|exact stack_rng|]. apply NativeFrame.zapart_atop; lia. }
      assert (skval : bv_unsigned (wa (SP-272)) = SP-272) by (apply unsigned_lit; pose proof (@ATOP_lo rc); unfold ATOP_MIN in *; lia).
      pose proof (proj1 (proj2 (proj2 (proj1 second)))) as stack2. rewrite skval in stack2.
      destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep2) as (_ & cell_direct & cell_avail & _ & block2).
      assert (retaddr : MState.ret_pc ret = wa GzCompPfAU.GZC_124) by (apply MState.ret_pc_even; first [split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity]).
      assert (state : GzipCompressErrorStateAU.state m d LBL g m2 d2 bs g' p).
      { split; [apply GzWriteSAU.gz_whandle_whandle_cAU; exact handle2|]. split; [split; intros b v gone; congruence|].
        split; [intros _; exact handle2|]. split; [lia|]. split;
          [intros q n nz; contradiction|intros b v k a gone; congruence]. }
      pose proof pre as [_ (_ & _ & _ & _ & _ & _ & _ & nonneg & budget & _)].
      pose proof (GzipInitialCompressedModel.ticks g (ZHooksS.gs0 d) g' gh (conj strict extra) zero nonneg budget init_model) as clock.
      change (DState.d_alloc_n d <= ZHooksS.gs_tick gh <= DState.d_alloc_n d + 7) in clock.
      pose proof (f_equal ZHooksS.gs_tick normalized) as tick2.
      change (DState.d_alloc_n d2 = ZHooksS.gs_tick gh) in tick2.
      pose proof (f_equal ZHooksS.gs_sched32 normalized) as schedule.
      change (DState.d_sched32 d2 = DState.d_sched32 d) in schedule.
      pose proof (f_equal ZHooksS.gs_cfg normalized) as config.
      change (DState.d_cfg d2 = DState.d_cfg d) in config.
      destruct (refresh depth 8 1 AL RNG R m m2 st st2 d d2 LB LBL bs FK ra sp tp fc fc2 lo B X
          pre locale total own schedule config ltac:(clear -tick2 clock; lia) ltac:(clear -room ipos; lia)) as [pre2 pin2].
      apply GzErrNullAU.implMDA_prefixEAU. fold ret. rewrite retaddr.
      eapply (GzCompPfAU.gzc_p124AU R _ p 0 SP m2); [exact img2|now left|discriminate|]. intros _.
      rewrite direct2 in cell_direct.
      eapply (GzCompPfAU.gzc_p132AU R _ p 0 SP m2); [exact img2|exact pos|exact block2|exact fp2|exact cell_direct|lia| |contradiction].
      intros _ z10 z11. apply evtF_done.
      apply (continue ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 AL RNG R st st2 LB LBL bs FK
        m d g flush lo B p fc m2 d2 g' gh u0 u1 u2 u3 u4 u5 u6 z10 z11 v2 v3 v4 v5 v6 v7 F2 fc2 j1 j2);
        assumption.
  Qed.
  Theorem remaining : initialized_continuation ->
    compression (@GzipPositiveGuardAU.guarded rc) 8 (fun g _ _ => gz_size g <> 0 /\ gz_direct g = 0) ->
    compression (@GzipPositiveGuardAU.guarded rc) 7 (fun g _ _ => gz_size g <> 0 /\ gz_direct g = 0) ->
    compression (@GzipPositiveGuardAU.guarded rc) 8
      (fun g _ d => gz_direct g = 0 /\ (gz_size g = 0 -> GzipInitialResult.returned 0 g (ZHooksS.gs0 d))) /\
    compression (@GzipPositiveGuardAU.guarded rc) 7 (fun g _ _ => gz_size g <> 0 /\ gz_direct g = 0).
  Proof.
    intros continue ready8 ready7. split; [|exact ready7].
    intros until B. intros [direct success] arg flush_word flush_ok handle bytes external allowed.
    first [intros origin locale pre | intros locale pre].
    destruct (Z.eq_dec (gz_size g) 0) as [zero|ready].
    - eapply (initial continue); first [eassumption|split; [exact zero|split; [exact direct|exact (success zero)]]].
    - eapply ready8; first [eassumption|split; assumption].
  Qed.
End InitialCompressed.
