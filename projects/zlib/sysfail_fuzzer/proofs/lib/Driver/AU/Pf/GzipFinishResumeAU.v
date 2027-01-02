(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFinishJoinAU GzipTailCompleteAU GzErrNullAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishFields GzipFinishOwnership GzErrorS StrError.
 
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
  Let result := finished D caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m0 R g d.
  Let restored := GzipFinishJoinAU.restored D lo B p flush L R LB LBL FK m0 d g caller sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r26 r27.
  Hypothesis fits : GzipOutputWriteAU.needed <= D.
  Hypothesis flags : 0 <= flush <= 5.
  Hypothesis pre : cpre D T L R m0 st d LB LBL FK caller sp tp fc0 lo B.
  Hypothesis pin : GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp.
  Hypothesis original : handle m0 d LBL p g.
  Hypothesis ticks : GzOpenS.GZERROR_TICKS <= T.
  Hypothesis size : gz_size g<>0.
  Hypothesis direct : gz_direct g=0.

  Definition endpoint ext r h d' st' R' next :=
    if r =? -1 then evtF psegsAUS R' (result ((-1,GzipFinishModel.restore g h,ext),d') st' R') next
    else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R'
      (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
        (fun hk => GzWrite_m.gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m (GzipFinishModel.restore g h) ext flush) d')
      st' result next.

  Lemma after ext ja jb extra r h unused gh d' st' R' next :
    GzipLoopSourceAU.baseline L R m0 d LB LBL FK sp tp p g g ext ->
    GzipFinishModel.inner g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((r,h,unused),gh) ->
    GzipFinishLiftAU.observed d st R gh d' st' R' ->
    restored r h d' st' R' ja jb extra next ->
    endpoint ext r h d' st' R' next.
  Proof.
    intros input run observed (m & bs & fc & u0 & u1 & u2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 & F & post & bk & lk & physical & frame & ->).
    unfold endpoint,GzipFinishReturnAU.target. destruct (r =? -1) eqn:failed.
    - apply Z.eqb_eq in failed. subst r.
      assert (room : 272<=D) by (assert (272<=GzipOutputWriteAU.needed) by (apply Z.leb_le;reflexivity);lia).
      pose proof original as (_ & rep & _ & _ & owned).
      destruct (entry D T 272 L R m0 st d LB LBL FK caller sp tp fc0 lo B p g ltac:(lia) pre rep owned)
        as (_ & _ & (low & _ & high & _ & _) & (img & extent) & _ & _ & _ & _ & floor & _).
      fold SP in low,high,extent.
      assert (img' : rng R' AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
      { eapply NativeZone.rng_fpk; [exact (proj1 (proj1 post))|exact img|]. apply NativeZone.zapart_img. unfold NativeLayout.AIMG_HI. lia. }
      assert (extent' : rng R' (SP-272) 272).
      { eapply NativeZone.rng_fpk; [exact (proj1 (proj1 post))|exact extent|]. apply NativeZone.zapart_atop; lia. }
      pose proof (proj1 (proj2 (proj2 (proj1 post)))) as stk.
      pose proof (rw_cells_merge psegsAUS m (SP-272) [] (firstn 6 (slots ja jb extra)) (skipn 6 (slots ja jb extra)) frame) as saved.
      eapply (GzCompPfAU.gzc_epiAU R' _ SP lo m F fc _ caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact img'|exact extent'|exact (proj1 (proj2 (proj1 post)))|
         exact (proj1 (Frame.stk_split psegsAUS m lo (SP-272) SP stk ltac:(lia)))|
         exact low|exact high|exact saved|].
      intros _. unfold SP. rewrite GzipCompEntryAU.gzcm_wz_unsignedAU. apply evtF_done.
      unfold result,GzWriteSAU.gz_c_post_cAU,GzWriteSAU.gz_w_postAU; cbv beta iota.
      exists u0,u1,u2,a1,a2,a3,a4,a5,a6,a7,u3,u4,u5,u6,F,fc,m,bs.
      exact (conj eq_refl (conj post (conj bk (conj lk physical)))).
    - apply Z.eqb_neq in failed.
      pose proof pre as [(_ & paired & ids & _ & _ & syspre & _) _].
      destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ syspre) as [cells _].
      destruct cells as (_ & _ & _ & _ & _ & sys).
      pose proof original as (_ & _ & _ & (well & _) & _).
      pose proof (proj1 (GzipFinishFields.invariant g size) well) as blank_well.
      destruct (GzipFinishModel.inner_success_state _ _ _ _ _ _ size direct failed run) as (-> & _ & _ & clock & log).
      destruct (proj2 observed log) as [exit [-> ->]].
      assert (blocks : DState.d_blocks d'=DState.d_blocks d) by (rewrite exit; reflexivity).
      destruct (GzipFinishEffectsAU.same_table D sp tp L R R LB LBL bs FK X lo m0 m st d d' fc B paired ids blocks post lk).
      destruct (GzipFinishModel.inner_relation g (ZHooksS.gs0 d) 0 h unused gh size blank_well sys run) as (self & span & _ & _ & _ & mode & _).
      pose proof (GzipFinishOwnership.successful g (ZHooksS.gs0 d) 0 h unused gh size direct failed blank_well sys run) as ordered.
      set (rest:=GzipFinishModel.restore g h) in *. change (gz_size rest=gz_size g) in span.
      change (gz_self rest=gz_self g) in self. change (gz_direct rest=gz_direct g) in mode.
      assert (point : GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d g p m d' rest fc).
      { split; [exact post|]. split; [exact physical|]. rewrite exit.
        exact (conj eq_refl (conj eq_refl (conj clock (conj eq_refl (conj span (conj self ordered)))))). }
      destruct (GzipFinishModel.restored_input g (ZHooksS.gs0 d) 0 h unused gh size blank_well sys run) as [count pointer].
      fold rest in count,pointer.
      assert (source : GzipLoopSourceAU.baseline L R m0 d LB LBL FK sp tp p g rest ext).
      { unfold GzipLoopSourceAU.baseline. rewrite pointer,count. exact input. }
      exact (GzipTailCompleteAU.from_test resv D T lo B p flush L R LB LBL FK m0 st d g caller sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fits flags pre pin original ticks
        rest d' m fc ext ja jb extra ret u0 u1 u2 (wz (gz_avail_in g)) (wz (shadow_of p+18)) (wz (p+144)) (wz (-1)) r26 r27
        (wz 0) a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 F ltac:(congruence) ltac:(congruence) ltac:(rewrite exit;reflexivity) source point frame).
  Qed.
  Lemma from_join ext ja jb extra r h unused gh d' st' R' next :
    GzipLoopSourceAU.baseline L R m0 d LB LBL FK sp tp p g g ext ->
    GzipFinishModel.inner g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((r,h,unused),gh) ->
    GzipFinishLiftAU.observed d st R gh d' st' R' ->
    evtF psegsAUS R' (restored r h d' st' R' ja jb extra) next ->
    endpoint ext r h d' st' R' next.
  Proof.
    intros source run observed joined. unfold endpoint. destruct (r =? -1) eqn:code.
    - eapply evtF_cut; [exact joined|]. intros last reached.
      pose proof (after ext ja jb extra r h unused gh d' st' R' last source run observed reached) as done.
      unfold endpoint in done. now rewrite code in done.
    - apply GzErrNullAU.implMDA_prefixEAU. eapply evtF_cut; [exact joined|]. intros last reached. apply evtF_done.
      pose proof (after ext ja jb extra r h unused gh d' st' R' last source run observed reached) as done.
      unfold endpoint in done. now rewrite code in done.
  Qed.
End Pending.
