(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFinishJoinA GzipTailCompleteA GzErrNullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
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
  Let result := finished D caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m0 R g d.
  Let restored := GzipFinishJoinA.restored D lo B p flush L R LB LBL FK m0 d g caller sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r27.
  Hypothesis fits : GzipOutputWriteA.needed <= D.
  Hypothesis flags : 0 <= flush <= 5.
  Hypothesis pre : cpre D T L R m0 st d LB LBL FK caller sp tp fc0 lo B.
  Hypothesis pin : GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp.
  Hypothesis original : handle m0 d LBL p g.
  Hypothesis ticks : GzOpenS.GZERROR_TICKS <= T.
  Hypothesis size : gz_size g<>0.
  Hypothesis direct : gz_direct g=0.

  Definition endpoint ext r h d' st' R' next :=
    if r =? -1 then evtF psegsAS R' (result ((-1,GzipFinishModel.restore g h,ext),d') st' R') next
    else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R'
      (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
        (fun hk => GzWrite_m.gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m (GzipFinishModel.restore g h) ext flush) d')
      st' result next.

  Lemma after ext ja jb extra r h unused gh d' st' R' next :
    GzipLoopSourceA.baseline L R m0 d LB LBL FK sp tp p g g ext ->
    GzipFinishModel.inner g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((r,h,unused),gh) ->
    GzipFinishLiftA.observed d st R gh d' st' R' ->
    restored r h d' st' R' ja jb extra next ->
    endpoint ext r h d' st' R' next.
  Proof.
    intros input run observed (m & bs & fc & u0 & u1 & u2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 & F & post & bk & lk & physical & frame & ->).
    unfold endpoint,GzipFinishReturnA.target. destruct (r =? -1) eqn:failed.
    - apply Z.eqb_eq in failed. subst r.
      assert (room : 288<=D) by (assert (288<=GzipOutputWriteA.needed) by (apply Z.leb_le;reflexivity);lia).
      pose proof original as (_ & rep & _ & _ & owned).
      destruct (entry D T 288 L R m0 st d LB LBL FK caller sp tp fc0 lo B p g ltac:(lia) pre rep owned)
        as (_ & _ & (low & _ & high & _ & _) & (img & extent) & _ & _ & _ & _ & floor & _).
      fold SP in low,high,extent.
      assert (img' : rng R' AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo)).
      { eapply NativeZone.rng_fpk; [exact (proj1 (proj1 post))|exact img|]. apply NativeZone.zapart_img. unfold NativeLayout.AIMG_HI. lia. }
      assert (extent' : rng R' (SP-288) 288).
      { eapply NativeZone.rng_fpk; [exact (proj1 (proj1 post))|exact extent|]. apply NativeZone.zapart_atop; lia. }
      pose proof (proj1 (proj2 (proj2 (proj1 post)))) as stk.
      pose proof (rw_cells_merge psegsAS m (SP-288) [] (firstn 3 (slots ja jb extra)) (skipn 3 (slots ja jb extra)) frame) as saved.
      eapply (GzCompPfA.gzc_epiA R' _ SP lo m F fc _ caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact img'|exact extent'|exact (proj1 (proj2 (proj1 post)))|
         exact (proj1 (Frame.stk_split psegsAS m lo (SP-288) SP stk ltac:(lia)))|
         exact low|exact high|exact saved|].
      intros _. unfold SP. rewrite GzipCompEntryA.gzcm_wz_unsignedA. apply evtF_done.
      unfold result,GzWriteSA.gz_c_post_cA,GzWriteSA.gz_w_postA; cbv beta iota.
      exists u0,u1,u2,a1,a2,a3,a4,a5,a6,a7,u3,u4,u5,u6,F,fc,m,bs.
      exact (conj eq_refl (conj post (conj bk (conj lk physical)))).
    - apply Z.eqb_neq in failed.
      pose proof pre as [(_ & paired & ids & _ & _ & syspre & _) _].
      destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ syspre) as [cells _].
      destruct cells as (_ & _ & _ & _ & _ & sys).
      pose proof original as (_ & _ & _ & (well & _) & _).
      pose proof (proj1 (GzipFinishFields.invariant g size) well) as blank_well.
      destruct (GzipFinishModel.inner_success_state _ _ _ _ _ _ size direct failed run) as (-> & _ & _ & clock & log).
      destruct (proj2 observed log) as [exit [-> ->]].
      assert (blocks : DState.d_blocks d'=DState.d_blocks d) by (rewrite exit; reflexivity).
      destruct (GzipFinishEffectsA.same_table D sp tp L R R LB LBL bs FK X lo m0 m st d d' fc B paired ids blocks post lk).
      destruct (GzipFinishModel.inner_relation g (ZHooksS.gs0 d) 0 h unused gh size blank_well sys run) as (self & span & _ & _ & _ & mode & _).
      pose proof (GzipFinishOwnership.successful g (ZHooksS.gs0 d) 0 h unused gh size direct failed blank_well sys run) as ordered.
      set (rest:=GzipFinishModel.restore g h) in *. change (gz_size rest=gz_size g) in span.
      change (gz_self rest=gz_self g) in self. change (gz_direct rest=gz_direct g) in mode.
      assert (point : GzipLoopRoundA.checkpoint D sp tp L R LB LBL FK lo B m0 st d g p m d' rest fc).
      { split; [exact post|]. split; [exact physical|]. rewrite exit.
        exact (conj eq_refl (conj eq_refl (conj clock (conj eq_refl (conj span (conj self ordered)))))). }
      destruct (GzipFinishModel.restored_input g (ZHooksS.gs0 d) 0 h unused gh size blank_well sys run) as [count pointer].
      fold rest in count,pointer.
      assert (source : GzipLoopSourceA.baseline L R m0 d LB LBL FK sp tp p g rest ext).
      { unfold GzipLoopSourceA.baseline. rewrite pointer,count. exact input. }
      exact (GzipTailCompleteA.from_test resv D T lo B p flush L R LB LBL FK m0 st d g caller sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fits flags pre pin original ticks
        rest d' m fc ext ja jb extra ret u0 u1 u2 (wz (gz_avail_in g)) (wz (shadow_of p+18)) (wz (p+144)) (wz (-1)) (wz flush) r27
        (wz 0) a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 F ltac:(congruence) ltac:(congruence) ltac:(rewrite exit;reflexivity) source point frame).
  Qed.
  Lemma from_join ext ja jb extra r h unused gh d' st' R' next :
    GzipLoopSourceA.baseline L R m0 d LB LBL FK sp tp p g g ext ->
    GzipFinishModel.inner g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((r,h,unused),gh) ->
    GzipFinishLiftA.observed d st R gh d' st' R' ->
    evtF psegsAS R' (restored r h d' st' R' ja jb extra) next ->
    endpoint ext r h d' st' R' next.
  Proof.
    intros source run observed joined. unfold endpoint. destruct (r =? -1) eqn:code.
    - eapply evtF_cut; [exact joined|]. intros last reached.
      pose proof (after ext ja jb extra r h unused gh d' st' R' last source run observed reached) as done.
      unfold endpoint in done. now rewrite code in done.
    - apply GzErrNullA.implMDA_prefixE. eapply evtF_cut; [exact joined|]. intros last reached. apply evtF_done.
      pose proof (after ext ja jb extra r h unused gh d' st' R' last source run observed reached) as done.
      unfold endpoint in done. now rewrite code in done.
  Qed.
End Pending.
