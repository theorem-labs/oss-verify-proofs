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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzWriteSAU
  GzDpostSeqAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf2AU GzipFlagStoreAU GzipCompressedStartAU GzipCompEntryAU GzipOutputHandleAU GzipCompressErrorStateAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipResetStartAU GzipFinishBlankAU GzipLoopRoundAU GzipOutputWriteAU GzipLoopRunAU GzipLoopSourceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishClock SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInitialCompressedAU GzipFinishReturnAU GzipFinishEffectsAU GzipFinishLiftAU.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeZone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Section Pending.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSAU.cpreA rc (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSAU.cpostA rc (Heap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation entry := (GzipCompEntryAU.gzcm_entryAU (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzCallInstSAU.gzc_sys_pre_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI)
    GzCallInstSAU.gzc_rt_shbase_lawA (GzCallInstSAU.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).



  #[local] Abbreviation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
  Variables D T lo B p flush : Z.
  Variables (L : NativeLayout.alayout) (R : footprint) (LB LBL : list (AsanCtrl.aptr*Z*Z)) (FK : list NativeLayout.ablock).
  Variables (m0 : word -> option byte) (st : ModelA.PStateA) (d : ds) (g : gzst).
  #[local] Abbreviation finished := (@GzWriteSAU.gz_c_post_cAU rc (Heap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

  Variables caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 kept r26 r27 : word.
  Variable fc0 : bv 32.
  Let SP := bv_unsigned sp.
  Let ret := wz GzCompPf2AU.GZC_668.
  Let sk := wz (SP-272).
  Let inner := GzipOutputWriteAU.needed.
  Let X := gzfpA (bmapA (DState.d_blocks d) LBL) p g.
  Let blank := GzipFinishModel.inner_handle g.
  Let slots ja jb extra := GzipCompressedStartAU.setup_frame ja jb extra (wz flush) p caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  Definition inner_post m :=
    finished inner ret sk gp tp (wz (gz_avail_in g)) (wz (p+136)) (wz (shadow_of p+18)) (wz (p+144))
      (wz p) kept (wz SHB) (wz (p+40)) (wz (shadow_of p+5)) (wz (shadow_of p+13)) r26 r27
      L LB LBL FK lo B p m R blank d.

  Definition restored r h d' st' R' ja jb extra ms := exists m3 bs fc u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 F',
    cpost D sp tp L R LB LBL FK X lo m0 st' d' m3 bs fc B R' /\
    GzCallAU.gz_bkeepA d d' LBL X /\ GzCallAU.gz_lkeepA d d' LBL bs /\
    GzipCompressErrorStateAU.state m0 d LBL g m3 d' bs (GzipFinishModel.restore g h) p /\
    rw_cells psegsAUS m3 (SP-272) (slots ja jb extra) /\
    ms=GzipFinishReturnAU.site ret SP gp tp u0 u1 u2 (wz (p+136)) p (gz_avail_in g) r a2 a3 a4 a5 a6 a7
      (wz (shadow_of p+13)) r26 r27 u3 u4 u5 u6 F' fc a1 (wz (-1)) (GzipFinishReturnAU.target r) m3.

  Lemma join m fc ja jb extra r h unused gh d' st' R' next :
    272+inner<=D -> 1<=T -> gz_size g<>0 -> gz_direct g=0 ->
    cpre D T L R m0 st d LB LBL FK caller sp tp fc0 lo B -> GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp ->
    handle m0 d LBL p g -> GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d g p m d blank fc ->
    cpre D T L R m st d LB LBL FK caller sp tp fc lo B -> rw_cells psegsAUS m (SP-272) (slots ja jb extra) ->
    GzipFinishModel.inner g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((r,h,unused),gh) ->
    GzipFinishLiftAU.observed d st R gh d' st' R' ->
    inner_post m ((r,h,unused),d') st' R' next ->
    evtF psegsAUS R' (restored r h d' st' R' ja jb extra) next.
  Proof.
    intros room ticks size direct pre pin original (before & cleared & _) current saved run [fields replay] called.
    destruct called as (u0 & u1 & u2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 & F' & fc' & m' & bs & machine & returned & bk & lk & state).
    change (cpost inner sk tp L R LB LBL FK X lo m st' d' m' bs fc' B R') in returned.
    assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k<=a<ab3_addr k+ab3_size k).
    { intros a hit. exact (proj2 (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) original hit)). }
    assert (positive : 0<inner) by (apply Z.ltb_lt;reflexivity).
    destruct (GzipErrorDeniedAU.caller_return resv D T 272 inner L R R' m m' st st' d d' LB LBL bs FK caller sp tp fc fc' lo B X _
      positive eq_refl ltac:(lia) eq_refl room current returned own saved eq_refl) as [outer saved'].
    pose proof (GzipFinishEffectsAU.fold_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ before outer) as total.
    assert (physical : GzipCompressErrorStateAU.state m0 d LBL g m' d' bs h p).
    { eapply GzipCompressErrorStateAU.compose; [exact cleared|exact state|reflexivity]. }
    pose proof pre as [(_ & _ & _ & _ & _ & system & _) (_ & _ & _ & _ & _ & _ & _ & nonneg & upper & _)].
    destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ system) as [cells _].
    destruct cells as (_ & _ & _ & _ & _ & sys).
    assert (bounds : 0<=ZHooksS.gs_tick (ZHooksS.gs0 d)<2^31) by (change (0<=DState.d_alloc_n d<2^31);lia).
    pose proof (GzipFinishClock.inner _ _ _ _ _ _ size direct bounds run) as clock.
    pose proof (f_equal ZHooksS.gs_tick fields) as tick.
    change (DState.d_alloc_n d'=ZHooksS.gs_tick gh) in tick.
    change (DState.d_alloc_n d<=ZHooksS.gs_tick gh<=DState.d_alloc_n d+1) in clock.
    destruct (GzipInitialCompressedAU.refresh resv D T 0 L R R' m0 m' st st' d d' LB LBL bs FK caller sp tp fc0 fc' lo B X
      pre pin total own (f_equal ZHooksS.gs_sched32 fields) (f_equal ZHooksS.gs_cfg fields) ltac:(lia) ltac:(lia)) as [after _].
    pose proof (proj1 (proj1 after)) as heap. pose proof original as (_ & rep0 & _ & _ & owned).
    destruct (entry D T 272 L R m0 st d LB LBL FK caller sp tp fc0 lo B p g ltac:(lia) pre rep0 owned)
      as (_ & _ & _ & [img _] & _).
    assert (img' : rng R' AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
    { eapply NativeZone.rng_fpk; [exact (proj1 (proj1 total))|exact img|]. apply NativeZone.zapart_img. unfold NativeLayout.AIMG_HI. lia. }
    assert (back : ret_pc ret=ret) by (apply ret_pc_even; [split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity]).
    rewrite back in machine; subst next.
    eapply evtF_cut.
    - eapply (GzipFinishReturnAU.resume ret SP gp tp u0 u1 u2 (wz (p+136)) p (gz_avail_in g) r a2 a3 a4 a5 a6 a7
        (wz (shadow_of p+13)) r26 r27 u3 u4 u5 u6 F' fc' L R' _ LB bs FK m0 d LBL g m' d' h (ZHooksS.gs0 d) unused gh a1 kept);
        first [exact heap|exact img'|exact (proj1 (proj2 (proj1 total)))|exact original|exact physical|exact size|exact direct|reflexivity|exact sys|exact run].
    - intros last (m3 & y11 & changed & mono & valid & heap3 & count & state3 & final).
      destruct (GzipFinishEffectsAU.store resv D sp tp L R' LB bs FK X lo m' m3 st' d' fc' B caller p h (slots ja jb extra)
        ltac:(lia) after (proj1 physical) ltac:(intros a range; left;lia) saved' eq_refl changed mono valid) as [stored frame3].
      apply evtF_done. exists m3,bs,fc',u0,u1,u2,y11,a2,a3,a4,a5,a6,a7,u3,u4,u5,u6,F'.
      split; [eapply GzipFinishEffectsAU.fold_post; [exact total|exact stored]|].
      exact (conj bk (conj lk (conj state3 (conj frame3 final)))).
  Qed.
End Pending.
