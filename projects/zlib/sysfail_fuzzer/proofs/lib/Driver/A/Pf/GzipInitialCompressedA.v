(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDeflCvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInitialCompressedLiftA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInitialCompressedModel.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzWDepthBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzRepsCA GzRepsCKeepA
  GzStateKeepA GzWriteSA PinnedWriteAtA TrampSysStmt2SA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA GzVprintfTopLawsA GzipCompEntryA PinnedCompGuardA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Step Mem ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzStateBlkA LibBlkMapA GzWrite_m ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA ZliftSKitA LocPin0SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf7A GzipDirectFrameA GzipDirectLiftA GzipPositiveGuardA GzipDirectStartA GzipDirectInputA GzipDirectMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipWriteCallsA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipStrerrorCallA GzipErrorDeniedA GzipCompressionReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipCompressErrorStateA GzipDirectFailureStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipInitializeA GzipInitNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrNullA Gz_initKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSeqA GzDpostMonoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunSPf GzipInitialResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
Module NativeHeap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module NativeFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Import ListNotations.
Local Open Scope Z_scope.

Section InitialCompressed.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation write_spec f := (base f AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation compression f :=
    (write_spec f (GzCallInstSA.gzc_aclientA AI)
      GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA
      GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
      GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac boundary :=
    first [exact AInstanceFSA.AI_SA_tp16 |exact GlobalShadowA.gs_frame_AI_SA |solve [region] |solve [split; region]
      |solve [lazymatch goal with |- _ <= _ => apply Z.leb_le | |- _ < _ => apply Z.ltb_lt
                                | |- _ = _ => idtac end; reflexivity]
      |exact GzVprintfTopLawsA.gzv_top_locpin_xsysA
      |solve [split; apply Z.leb_le; reflexivity]].

  #[local] Abbreviation depth := (GzWriteSA.GZCOMP_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
  #[local] Abbreviation entry f := (f (GzCallInstSA.gzc_AHEAPA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    GzCallInstSA.gzc_sys_pre_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_aheap_fp_lawA AI)
    GzCallInstSA.gzc_rt_shbase_lawA (GzCallInstSA.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation initial_post := (@GzipCompEntryA.gzcm_cpost_chgA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => NativeHeap.aresv_ok L resv) ltac:(apply GzCallInstSA.gzc_pre_frameA; boundary)
    GzCallInstSA.gzc_sys_pre_lawA GzCallInstSA.gzc_errno_cell_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_apres_stk_lawA AI)).

  #[local] Abbreviation init_depth := (GzWriteSA.GZINIT_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
    GzStackDepthsSA.FREE_STACK_SA GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA).
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (NativeHeap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => NativeHeap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSA.cpostA rc (NativeHeap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  #[local] Abbreviation finished := (@GzWriteSA.gz_c_post_cA rc (NativeHeap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  Lemma refresh D T remaining L RNG R m m' st st' d d' LB LBL bs FK ra sp tp fc fc' lo B X :
    cpre D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
    cpost D sp tp L RNG LB LBL FK X lo m st' d' m' bs fc' B R ->
    (forall a, X a -> exists k, In k (LB ++ LBL) /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + T - remaining -> 0 < D ->
    cpre D remaining L R m' st' d' LB bs FK ra sp tp fc' lo B /\ GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m' tp.
  Proof.
    intros pre pin post own schedule config clock positive.
    pose proof pre as [_ (_ & _ & even & _ & _ & _ & _ & _ & budget & _)].
    pose proof (GzipErrorDeniedA.heap_off_pin resv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre own) as off.
    eapply (PinnedSequenceA.gz_call_pre_nextA psegsAS AddrAS.img_lo AddrAS.img_hi (NativeHeap.AHEAP AI)
      (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
      GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA
      GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
      ArmStmtSA.atraces_okA (fun layout => NativeHeap.aresv_ok layout resv) AciLocaleSA.LOCP_SA)
      with (D:=D) (TICKS:=T) (X:=X) (ra:=ra) (fc:=fc);
      [apply GzCallInstSA.gzc_sys_pre_lawA|apply GzCallInstSA.gzc_sys_nextA|apply GzCallInstSA.gzc_errno_nextA|
       apply GzipRuntimePinA.across_call; [eapply LocPin0InstSA.gzc_locpin0_apresA; boundary|exact GzipPrintShadowA.prefix_client]|
       apply GzipRuntimePinA.outside_controls; boundary|apply GzCallInstSA.gzc_errno_zapartA; boundary|
       boundary|boundary|exact pre|exact pin|exact post|exact off|lia|exact even|exact schedule|exact config|
       exact (proj1 clock)|clear -clock budget; lia].
  Qed.

  Definition initialized_continuation := forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 : word)
      AL RNG R st st2 LB LBL bs FK m d g flush lo B p fc m2 d2 g' gh
      (u0 u1 u2 u3 u4 u5 u6 z10 z11 v2 v3 v4 v5 v6 v7 : word) F2 fc2 junk,
    let SP := bv_unsigned sp in
    let X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g in
    0 <= flush <= 5 -> bv_signed a1 = flush -> gz_size g = 0 -> gz_direct g = 0 ->
    cpre depth 8 AL RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
    GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m d LBL p g ->
    GzipInitialCompressedModel.initialize g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((0,g'),gh) ->
    ZHooksS.gs0 d2 = ZHooksS.mkGS (ZHooksS.gs_tick gh) (DState.d_sched32 d) (DState.d_cfg d)
      (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) [] ->
    gz_size g' <> 0 -> gz_direct g' = 0 -> gz_avail_in g' = 0 -> gz_next_in g' = GpAt 0 ->
    gz_finish g' = gz_finish g -> gz_reset g' = gz_reset g ->
    GzWriteSA.gz_whandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m2 d2 bs p g' ->
    GzipCompressErrorStateA.state m d LBL g m2 d2 bs g' p ->
    cpost depth sp tp AL RNG LB LBL FK X lo m st2 d2 m2 bs fc2 B R ->
    cpre depth 1 AL R m2 st2 d2 LB bs FK ra sp tp fc2 lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m2 tp ->
    GzCallA.gz_bkeepA d d2 LBL X -> GzCallA.gz_lkeepA d d2 LBL bs ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> rng R (SP-288) 288 ->
    rw_cells psegsAS m2 (SP-288) (GzCompPfA.gzc_frame junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (GzWriteSA.gz_comp_zA resv g' [] flush d2) st2
      (finished depth ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
      (GzCompPfA.gzc_ms1 (wa GzCompPfA.GZC_112) SP gp tp u0 u1 u2 s0 (wa (p+136)) p a1
        z10 z11 v2 v3 v4 v5 v6 v7 s2 s3 (wa (-1)) s8 s11 u3 u4 u5 u6 F2 GzCompPfA.GZC_484 fc2 m2).

  Theorem initial : initialized_continuation -> compression (@GzipPositiveGuardA.guarded rc) 8
    (fun g _ d => gz_size g = 0 /\ gz_direct g = 0 /\ GzipInitialResult.returned 0 g (ZHooksS.gs0 d)).
  Proof.
    intros continue. intros until B. intros (zero & direct & g' & gh & init_model) arg flush_word flush_ok handle bytes external allowed.
    first [intros origin locale pre | intros locale pre].
    pose proof handle as (mode & rep & have & ((relaxed & extra) & ptrcell) & owned).
    pose proof (GzCompRunSPf.wok_of_wokc0 g relaxed zero) as strict.
    pose proof relaxed as (_ & _ & _ & _ & _ & _ & _ & _ & buffers & _).
    destruct (buffers zero) as (noin & noout & nostr & empty).
    assert (room : 288 + init_depth <= depth) by (apply Z.leb_le; reflexivity).
    assert (ipos : 0 < init_depth) by (apply Z.ltb_lt; reflexivity).
    destruct (entry (@GzipCompEntryA.gzcm_entryA rc) depth 8 288 AL RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) pre rep owned)
      as (inv & stack & (floor & align & high & low & imglo) & (image & stack_rng) & sep & base_sh & fp & (pos & top) & below & depth_floor & listed).
    set (SP := bv_unsigned sp) in *.
    destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep) as (size_cell & _ & _ & _ & block).
    set (X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g).
    assert (own : forall x, X x -> exists b, In b (LB ++ LBL) /\ LibBlkMapA.ab3_addr b <= x < LibBlkMapA.ab3_addr b + LibBlkMapA.ab3_size b).
    { intros x hit. destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
      destruct (GzipDirectMemoryA.footprint_block _ _ _ _ _ self owned hit) as (b & live & inside).
      exists b. split; [apply in_or_app; right; exact live|exact inside]. }
    assert (arg' : a0 = wa p) by (rewrite <- arg; symmetry; apply GzipCompEntryA.gzcm_wz_unsignedA).
    subst a0. rewrite zero in size_cell.
    apply GzErrNullA.implMDA_prefixE. eapply GzipCompEntryA.gzcm_evtF_wz_spA.
    eapply (GzCompPfA.gzc_headA RNG _ p 0 SP lo m F fc);
      [exact inv|exact stack|exact floor|exact align|exact high|exact low|exact image|exact stack_rng|
       exact pos|exact size_cell|lia|exact base_sh|exact block|exact fp|exact sep| |intros impossible; contradiction].
    intros _ m1 junk y12 moved mono inv1 stack1 saved.
    pose proof (GzipCompEntryA.gzcm_chg_of_munchA m m1 288 lo SP ltac:(lia) moved mono) as changed.
    assert (whole : Frame.stk psegsAS m1 lo SP).
    { pose proof (Frame.stk_of_rw_cells psegsAS _ _ _ saved) as aboveframe.
      change (Frame.stk psegsAS m1 (SP-288) (SP-288+288)) in aboveframe.
      replace (SP-288+288) with SP in aboveframe by ring. eapply Frame.stk_merge; [exact stack1|exact aboveframe|lia]. }
    pose proof (initial_post depth 8 AL RNG m m1 st d LB LBL FK ra sp tp fc lo B X pre changed inv1 whole) as first.
    set (ret := wa GzCompPfA.GZC_112).
    destruct (GzipErrorDeniedA.nested_call resv init_depth 8 ipos depth 8 288 AL RNG RNG m m1 st st d d LB LBL FK ra ret sp tp fc lo B X
      room ltac:(lia) eq_refl (Z.le_refl _) ltac:(unfold SP in *; lia) eq_refl pre locale first own eq_refl eq_refl eq_refl stack1)
      as (inner & pinned & current).
    assert (handle1 : GzWriteSA.gz_whandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m1 d LBL p g).
    { split; [exact mode|]. split.
      - eapply GzipCompEntryA.gzcm_rep_chgA; first [exact rep|exact owned|exact below|exact changed|
          solve [apply GzStateKeepA.gz_defrep_frame_of_keepA; exact GzRepsCKeepA.gz_defrepCA_keepA]|
          solve [apply GzStateKeepA.gz_infrep_frame_of_keepA; exact GzRepsCKeepA.gz_infrepCA_keepA]|idtac].
        intros b live. apply listed, in_or_app. now right.
      - split; [exact have|]. split; [|exact owned]. split; [exact (conj strict extra)|congruence]. }
    assert (ext_empty : ext = []) by (apply external; now right). subst ext.
    destruct (GzipInitialCompressedModel.fields _ _ _ _ direct init_model)
      as (direct2 & wanted & avail2 & ptr2 & fin2 & reset2).
    rewrite empty in avail2.
    pose proof (GzipInitialCompressedModel.runs _ flush _ _ _ (conj strict extra) zero flush_ok init_model) as (ready & _).
    apply evtF_done. unfold GzWriteSA.gz_comp_zA.
    eapply (GzipInitialCompressedLiftA.enter (ModelA.amallocD resv) ModelA.afreeD RNG d g g' flush gh st);
      [exact (conj strict extra)|exact zero|exact flush_ok|exact init_model| |].
    - eapply (GzipInitializeA.initialize resv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzipInitNativeA.initialize resv));
        [apply unsigned_lit; pose proof (@ATOP_hi rc); lia|exact handle1|exact zero|exact (allowed zero)|exact (proj1 pinned)|exact inner].
    - intros d2 st2 R ms normalized (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & bs & -> & second & bk & lk & handle2).
      assert (returned := GzipErrorDeniedA.caller_return resv depth 8 288 init_depth AL RNG R m1 m2 st st2 d d2 LB LBL bs FK ra sp tp fc fc2 lo B X _
        ipos eq_refl ltac:(lia) eq_refl room current second own saved eq_refl).
      destruct returned as [outer saved2].
      assert (total : GzOpenSA.cpostA (NativeHeap.AHEAP AI) (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
          GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA
          GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA depth sp tp AL RNG LB LBL FK X lo m st2 d2 m2 bs fc2 B R).
      { eapply GzDpostMonoA.gz_call_post_monoA with (X:=fun a => X a \/ X a); [apply GzCallInstSA.gzc_apres_monoA| |tauto].
        eapply GzDpostSeqA.gz_call_post_transA; first [exact first|exact outer|apply GzCallInstSA.gzc_apres_transA|
          apply GzCallInstSA.gzc_apres_monoA|apply GzCallInstSA.gzc_apres_listA]. }
      pose proof handle2 as (_ & rep2 & _ & _ & owned2).
      pose proof rep2 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self2 & _).
      pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fp0 & _) _].
      destruct (Gz_initKitSA.gziA_fp_after _ _ _ _ _ _ _ _ _ _ (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_aheap_fp_lawA AI)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ total fp0 below self2) as (fp2 & span & _ & img2 & _).
      assert (frame2 : rng R (SP-288) 288).
      { eapply NativeFrame.rng_fpk; [exact (proj1 (proj1 total))|exact stack_rng|]. apply NativeFrame.zapart_atop; lia. }
      assert (skval : bv_unsigned (wa (SP-288)) = SP-288) by (apply unsigned_lit; pose proof (@ATOP_lo rc); unfold ATOP_MIN in *; lia).
      pose proof (proj1 (proj2 (proj2 (proj1 second)))) as stack2. rewrite skval in stack2.
      destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep2) as (_ & cell_direct & cell_avail & _ & block2).
      assert (retaddr : MState.ret_pc ret = wa GzCompPfA.GZC_112) by (apply MState.ret_pc_even; first [split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity]).
      assert (state : GzipCompressErrorStateA.state m d LBL g m2 d2 bs g' p).
      { split; [apply GzWriteSA.gz_whandle_whandle_cA; exact handle2|]. split; [split; intros b v gone; congruence|].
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
      apply GzErrNullA.implMDA_prefixE. fold ret. rewrite retaddr.
      eapply (GzCompPfA.gzc_p112A R _ p 0 SP m2); [exact img2|now left|discriminate|]. intros _.
      rewrite direct2 in cell_direct.
      eapply (GzCompPfA.gzc_p120A R _ p 0 SP m2); [exact img2|exact pos|exact block2|exact fp2|exact cell_direct|lia| |contradiction].
      intros _ z10 z11. apply evtF_done.
      apply (continue ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 AL RNG R st st2 LB LBL bs FK
        m d g flush lo B p fc m2 d2 g' gh u0 u1 u2 u3 u4 u5 u6 z10 z11 v2 v3 v4 v5 v6 v7 F2 fc2 junk);
        assumption.
  Qed.
  Theorem remaining : initialized_continuation ->
    compression (@GzipPositiveGuardA.guarded rc) 8 (fun g _ _ => gz_size g <> 0 /\ gz_direct g = 0) ->
    compression (@GzipPositiveGuardA.guarded rc) 7 (fun g _ _ => gz_size g <> 0 /\ gz_direct g = 0) ->
    compression (@GzipPositiveGuardA.guarded rc) 8
      (fun g _ d => gz_direct g = 0 /\ (gz_size g = 0 -> GzipInitialResult.returned 0 g (ZHooksS.gs0 d))) /\
    compression (@GzipPositiveGuardA.guarded rc) 7 (fun g _ _ => gz_size g <> 0 /\ gz_direct g = 0).
  Proof.
    intros continue ready8 ready7. split; [|exact ready7].
    intros until B. intros [direct success] arg flush_word flush_ok handle bytes external allowed.
    first [intros origin locale pre | intros locale pre].
    destruct (Z.eq_dec (gz_size g) 0) as [zero|ready].
    - eapply (initial continue); first [eassumption|split; [exact zero|split; [exact direct|exact (success zero)]]].
    - eapply ready8; first [eassumption|split; assumption].
  Qed.
End InitialCompressed.
