(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m ZHooksS GzipOutputState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzDeflCvSA GzCallInstSA GzRepsCA GzWriteSA
  GzDpostSeqA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf2A GzipFlagStoreA GzipCompressedStartA GzipCompEntryA GzipOutputHandleA GzipCompressErrorStateA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipResetStartA GzipFinishBlankA GzipLoopRoundA GzipOutputWriteA GzipLoopRunA GzipLoopSourceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishClock SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInitialCompressedA GzipFinishReturnA GzipFinishEffectsA GzipFinishLiftA.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeZone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Section Pending.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSA.cpostA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  #[local] Abbreviation entry := (GzipCompEntryA.gzcm_entryA (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    GzCallInstSA.gzc_sys_pre_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_aheap_fp_lawA AI)
    GzCallInstSA.gzc_rt_shbase_lawA (GzCallInstSA.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).



  #[local] Abbreviation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
  Variables D T lo B p flush : Z.
  Variables (L : NativeLayout.alayout) (R : footprint) (LB LBL : list (AsanCtrl.aptr*Z*Z)) (FK : list NativeLayout.ablock).
  Variables (m0 : word -> option byte) (st : ModelA.PStateA) (d : ds) (g : gzst).
  #[local] Abbreviation finished := (@GzWriteSA.gz_c_post_cA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  Variables caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 kept r26 r27 : word.
  Variable fc0 : bv 32.
  Let SP := bv_unsigned sp.
  Let ret := wz GzCompPf2A.GZC_588.
  Let sk := wz (SP-288).
  Let inner := GzipOutputWriteA.needed.
  Let X := gzfpA (bmapA (DState.d_blocks d) LBL) p g.
  Let blank := GzipFinishModel.inner_handle g.
  Let slots ja jb extra := GzipCompressedStartA.setup_frame ja jb extra (wz flush) p caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  Definition inner_post m :=
    finished inner ret sk gp tp (wz (gz_avail_in g)) (wz (p+136)) (wz (shadow_of p+18)) (wz (p+144))
      (wz (p+40)) kept (wz p) (wz (shadow_of p+5)) (wz (shadow_of p+13)) (wz SHB) (wz flush) r27
      L LB LBL FK lo B p m R blank d.

  Definition restored r h d' st' R' ja jb extra ms := exists m3 bs fc u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 F',
    cpost D sp tp L R LB LBL FK X lo m0 st' d' m3 bs fc B R' /\
    GzCallA.gz_bkeepA d d' LBL X /\ GzCallA.gz_lkeepA d d' LBL bs /\
    GzipCompressErrorStateA.state m0 d LBL g m3 d' bs (GzipFinishModel.restore g h) p /\
    rw_cells psegsAS m3 (SP-288) (slots ja jb extra) /\
    ms=GzipFinishReturnA.site ret SP gp tp u0 u1 u2 (wz (p+136)) p (gz_avail_in g) r a2 a3 a4 a5 a6 a7
      (wz (shadow_of p+13)) (wz flush) r27 u3 u4 u5 u6 F' fc a1 (wz (-1)) (GzipFinishReturnA.target r) m3.

  Lemma join m fc ja jb extra r h unused gh d' st' R' next :
    288+inner<=D -> 1<=T -> gz_size g<>0 -> gz_direct g=0 ->
    cpre D T L R m0 st d LB LBL FK caller sp tp fc0 lo B -> GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp ->
    handle m0 d LBL p g -> GzipLoopRoundA.checkpoint D sp tp L R LB LBL FK lo B m0 st d g p m d blank fc ->
    cpre D T L R m st d LB LBL FK caller sp tp fc lo B -> rw_cells psegsAS m (SP-288) (slots ja jb extra) ->
    GzipFinishModel.inner g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((r,h,unused),gh) ->
    GzipFinishLiftA.observed d st R gh d' st' R' ->
    inner_post m ((r,h,unused),d') st' R' next ->
    evtF psegsAS R' (restored r h d' st' R' ja jb extra) next.
  Proof.
    intros room ticks size direct pre pin original (before & cleared & _) current saved run [fields replay] called.
    destruct called as (u0 & u1 & u2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 & F' & fc' & m' & bs & machine & returned & bk & lk & state).
    change (cpost inner sk tp L R LB LBL FK X lo m st' d' m' bs fc' B R') in returned.
    assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k<=a<ab3_addr k+ab3_size k).
    { intros a hit. exact (proj2 (GzipOutputHandleA.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) original hit)). }
    assert (positive : 0<inner) by (apply Z.ltb_lt;reflexivity).
    destruct (GzipErrorDeniedA.caller_return resv D T 288 inner L R R' m m' st st' d d' LB LBL bs FK caller sp tp fc fc' lo B X _
      positive eq_refl ltac:(lia) eq_refl room current returned own saved eq_refl) as [outer saved'].
    pose proof (GzipFinishEffectsA.fold_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ before outer) as total.
    assert (physical : GzipCompressErrorStateA.state m0 d LBL g m' d' bs h p).
    { eapply GzipCompressErrorStateA.compose; [exact cleared|exact state|reflexivity]. }
    pose proof pre as [(_ & _ & _ & _ & _ & system & _) (_ & _ & _ & _ & _ & _ & _ & nonneg & upper & _)].
    destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ system) as [cells _].
    destruct cells as (_ & _ & _ & _ & _ & sys).
    assert (bounds : 0<=ZHooksS.gs_tick (ZHooksS.gs0 d)<2^31) by (change (0<=DState.d_alloc_n d<2^31);lia).
    pose proof (GzipFinishClock.inner _ _ _ _ _ _ size direct bounds run) as clock.
    pose proof (f_equal ZHooksS.gs_tick fields) as tick.
    change (DState.d_alloc_n d'=ZHooksS.gs_tick gh) in tick.
    change (DState.d_alloc_n d<=ZHooksS.gs_tick gh<=DState.d_alloc_n d+1) in clock.
    destruct (GzipInitialCompressedA.refresh resv D T 0 L R R' m0 m' st st' d d' LB LBL bs FK caller sp tp fc0 fc' lo B X
      pre pin total own (f_equal ZHooksS.gs_sched32 fields) (f_equal ZHooksS.gs_cfg fields) ltac:(lia) ltac:(lia)) as [after _].
    pose proof (proj1 (proj1 after)) as heap. pose proof original as (_ & rep0 & _ & _ & owned).
    destruct (entry D T 288 L R m0 st d LB LBL FK caller sp tp fc0 lo B p g ltac:(lia) pre rep0 owned)
      as (_ & _ & _ & [img _] & _).
    assert (img' : rng R' AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo)).
    { eapply NativeZone.rng_fpk; [exact (proj1 (proj1 total))|exact img|]. apply NativeZone.zapart_img. unfold NativeLayout.AIMG_HI. lia. }
    assert (back : ret_pc ret=ret) by (apply ret_pc_even; [split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity]).
    rewrite back in machine; subst next.
    eapply evtF_cut.
    - eapply (GzipFinishReturnA.resume ret SP gp tp u0 u1 u2 (wz (p+136)) p (gz_avail_in g) r a2 a3 a4 a5 a6 a7
        (wz (shadow_of p+13)) (wz flush) r27 u3 u4 u5 u6 F' fc' L R' _ LB bs FK m0 d LBL g m' d' h (ZHooksS.gs0 d) unused gh a1 kept);
        first [exact heap|exact img'|exact (proj1 (proj2 (proj1 total)))|exact original|exact physical|exact size|exact direct|reflexivity|exact sys|exact run].
    - intros last (m3 & y11 & changed & mono & valid & heap3 & count & state3 & final).
      destruct (GzipFinishEffectsA.store resv D sp tp L R' LB bs FK X lo m' m3 st' d' fc' B caller p h (slots ja jb extra)
        ltac:(lia) after (proj1 physical) ltac:(intros a range; left;lia) saved' eq_refl changed mono valid) as [stored frame3].
      apply evtF_done. exists m3,bs,fc',u0,u1,u2,y11,a2,a3,a4,a5,a6,a7,u3,u4,u5,u6,F'.
      split; [eapply GzipFinishEffectsA.fold_post; [exact total|exact stored]|].
      exact (conj bk (conj lk (conj state3 (conj frame3 final)))).
  Qed.
End Pending.
