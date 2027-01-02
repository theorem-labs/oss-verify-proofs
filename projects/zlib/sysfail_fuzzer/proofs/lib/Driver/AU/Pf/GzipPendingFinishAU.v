(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m ZHooksS GzErrorS StrError GzipResetModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS ZliftSKitP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLoopFuel GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzWriteSAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLoopLiftAU GzipLoopRunAU GzipLoopSourceAU GzipOutputWriteAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14 ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLoopCompleteAU GzipLoopSetupAU GzipLoopRoundAU GzipResetStartAU GzipCompressedStartAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFinishResumeAU GzipFinishHeadAU GzipFinishJoinAU GzipResetCompleteAU GzipTailCompleteAU
  GzipFinishLiftAU GzipInitialDispatchAU GzCompPf2AU GzErrNullAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishModel.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Complete.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSAU.cpreA rc (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

  #[local] Abbreviation finished := (@GzWriteSAU.gz_c_post_cAU rc (Heap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

  #[local] Abbreviation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
  Variables D T lo B p flush : Z.
  Variables (L : NativeLayout.alayout) (R : footprint) (LB LBL : list (AsanCtrl.aptr*Z*Z)) (FK : list NativeLayout.ablock).
  Variables (m0 : word -> option byte) (st : ModelA.PStateA) (d0 : ds) (g0 : gzst).
  Variables caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word.
  Variable fc0 : bv 32.
  Let source := GzipLoopSourceAU.baseline L R m0 d0 LB LBL FK sp tp p g0.
  Let result := finished D caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m0 R g0 d0.
  Hypothesis fits : GzipOutputWriteAU.needed <= D.
  Hypothesis flags : 0 <= flush <= 5.
  Hypothesis pre : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B.
  Hypothesis pin : GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp.
  Hypothesis original : handle m0 d0 LBL p g0.

  Hypothesis ticks : GzOpenS.GZERROR_TICKS <= T.


  Let blank := GzipFinishModel.inner_handle g0.
  Let inner := GzipOutputWriteAU.needed.
  Let sk := wz (bv_unsigned sp-272).
  Let back := wz GzCompPf2AU.GZC_668.
  Hypothesis room : 272+inner<=D.
  Hypothesis size : gz_size g0<>0.
  Hypothesis direct : gz_direct g0=0.
  Hypothesis pending : gz_finish g0<>0.
  Variables (ext : list Z) (ja jb extra : list byte).
  Hypothesis input : source g0 ext.
  Variables link t0 t1 t2 r8 r18 r19 kept r26 r27 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word.
  Variable F : bvmap 5 word.
  Let site fc := GzipFinishHeadAU.site p flush g0 sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc link kept r26 r27.
  Let frame := GzipCompressedStartAU.setup_frame ja jb extra (wz flush) p caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  Let point m fc := GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d0 blank fc.
  Let called := GzipFinishJoinAU.inner_post lo B p L R LB LBL FK d0 g0 sp gp tp kept r26 r27.

  Lemma skip m fc a0 a1 a2 :
    flush=4 -> gz_avail_in g0=0 -> point m fc -> rw_cells psegsAUS m (bv_unsigned sp-272) frame ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzWriteSAU.gz_comp_zAU resv g0 ext flush d0) st result (site fc false a0 a1 a2 m).
  Proof.
    intros fl zero ready saved.
    assert (ident : blank=gz_set_finish 0 g0).
    { unfold blank,GzipFinishModel.inner_handle. rewrite <-zero at 1. destruct g0; reflexivity. }
    eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk => GzWrite_m.gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m blank ext flush).
    - symmetry. rewrite fl. rewrite GzipFinishModel.no_recursion by assumption.
      rewrite <-ident. apply GzCompModelL.comp_x_tail; [exact size|exact direct|reflexivity].
    - eapply (GzipTailCompleteAU.from_test resv D T lo B p flush L R LB LBL FK m0 st d0 g0 caller sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fits flags pre pin original ticks blank d0 m fc ext ja jb extra
        link t0 t1 t2 (wz (gz_avail_in g0)) (wz (shadow_of p+18)) (wz (p+144)) kept r26 r27 a0 a1 (wz flush) a3 a4 a5 a6 a7 t3 t4 t5 t6 F).
      + exact size.
      + exact direct.
      + symmetry; apply ZliftSKitP.zexit_gs0.
      + intros a ptr active. change (0<0) in active. lia.
      + exact ready.
      + exact saved.
  Qed.

  Lemma callee m fc a0 a1 a2 :
    cpre inner T L R m st d0 LB LBL FK back sk tp fc lo B -> GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
    point m fc -> GzipLoopSourceAU.baseline L R m d0 LB LBL FK sk tp p blank blank [] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzWriteSAU.gz_comp_zAU resv blank [] 4 d0) st (called m)
      (site fc true a0 a1 a2 m).
  Proof.
    intros pre1 pin1 ready bytes. pose proof (proj1 (proj1 (proj2 ready))) as h.
    destruct (Z.eq_dec (gz_reset blank) 0) as [clear|reset].
    - unfold site,GzipFinishHeadAU.site,called,GzipFinishJoinAU.inner_post.
      eapply (GzipLoopCompleteAU.initialized resv inner T); first [apply Z.le_refl|exact pre1|exact pin1|exact h|
        exact ticks|exact size|exact direct|exact clear|exact bytes|reflexivity|lia].
    - unfold site,GzipFinishHeadAU.site,called,GzipFinishJoinAU.inner_post.
      eapply (GzipResetCompleteAU.initialized resv inner T); first [apply Z.le_refl|exact pre1|exact pin1|exact h|
        exact ticks|exact size|exact direct|exact reset|exact bytes|reflexivity|lia].
  Qed.

  Lemma recursive m fc a0 a1 a2 :
    (flush<>4 \/ gz_avail_in g0<>0) -> point m fc -> rw_cells psegsAUS m (bv_unsigned sp-272) frame ->
    cpre inner T L R m st d0 LB LBL FK back sk tp fc lo B -> cpre D T L R m st d0 LB LBL FK caller sp tp fc lo B ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp -> GzipLoopSourceAU.baseline L R m d0 LB LBL FK sk tp p blank blank [] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzWriteSAU.gz_comp_zAU resv g0 ext flush d0) st result (site fc true a0 a1 a2 m).
  Proof.
    intros work point1 slots inner_pre outer_pre current_pin empty.
    eapply (GzipFinishLiftAU.recursive_state (ModelA.amallocD resv) ModelA.afreeD R d0 g0 ext flush st (called m) result).
    - exact size.
    - exact direct.
    - exact pending.
    - unfold GzWrite_m.ZW_FINISH. tauto.
    - exact (callee m fc a0 a1 a2 inner_pre current_pin point1 empty).
    - intros r h unused gh run actual runtime rng next observed post.
      eapply (GzipFinishResumeAU.from_join resv D T lo B p flush L R LB LBL FK m0 st d0 g0 caller sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r26 r27 fc0 fits flags pre pin original ticks size direct ext ja jb extra
        r h unused gh actual runtime rng next input run observed).
      eapply (GzipFinishJoinAU.join resv D T lo B p flush L R LB LBL FK m0 st d0 g0 caller sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 kept r26 r27 fc0 m fc ja jb extra r h unused gh actual runtime rng next);
        first [exact room|exact ticks|exact size|exact direct|exact pre|exact pin|exact original|exact point1|exact outer_pre|
          exact slots|exact run|exact observed|exact post].
  Qed.

  Lemma from_flag m fc a0 a1 a2 :
    GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d0 g0 fc ->
    rw_cells psegsAUS m (bv_unsigned sp-272) frame ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzWriteSAU.gz_comp_zAU resv g0 ext flush d0) st result
      (GzipResetStartAU.site GzCompPf2AU.GZC_592 link (bv_unsigned sp) gp tp t0 t1 t2 r8 p flush a0 a1 a2 a3 a4 a5 a6 a7
        r18 r19 kept r26 r27 t3 t4 t5 t6 F fc m).
  Proof.
    intros checkpoint slots.
    assert (pre_fc : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc lo B).
    { destruct pre as [base (thread & aligned & even & _ & facts)].
      exact (conj base (conj thread (conj aligned (conj even (conj (proj1 (proj2 (proj1 checkpoint))) facts))))). }
    assert (inner_pos : 0<inner) by (apply Z.ltb_lt;reflexivity).
    apply GzErrNullAU.implMDA_prefixEAU. eapply evtF_cut.
    - eapply (GzipFinishHeadAU.at_flag resv D T lo B p flush L R LB LBL FK m0 st d0 g0 caller sp gp tp t0 t1 t2 s0 s1
        a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ltac:(lia) pre_fc pin original
        link r8 r18 r19 kept r26 r27 a0 a1 a2 m ja jb extra ext);
        first [exact room|exact size|exact direct|exact pending|exact flags|exact input|exact checkpoint|exact slots].
    - intros next (nested & m2 & b0 & b1 & b2 & branch & point2 & saved & inner_pre & outer_pre & current_pin & bytes & ->).
      apply evtF_done. destruct nested as [|].
      + exact (recursive m2 fc b0 b1 b2 branch point2 saved inner_pre outer_pre current_pin bytes).
      + exact (skip m2 fc b0 b1 b2 (proj1 branch) (proj2 branch) point2 saved).
  Qed.
End Complete.

Theorem pending {rc : runConstT} resv D T :
  272+GzipOutputWriteAU.needed<=D -> GzOpenS.GZERROR_TICKS<=T -> GzipInitialDispatchAU.pending_site resv D T.
Proof.
  intros room ticks caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R LB bs FK lo B p st d g m0 fc0 m fc flush ext ja jb extra link t0 t1 t2 r8 r18 r19 kept r26 r27
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F size direct finish flags pre pin original source point frame.
  eapply (from_flag resv D T lo B p flush L R LB bs FK m0 st d g caller sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 ltac:(lia) flags pre pin original ticks room size direct finish
    ext ja jb extra source link t0 t1 t2 r8 r18 r19 kept r26 r27 a3 a4 a5 a6 a7 t3 t4 t5 t6 F m fc a0 a1 a2 point frame).
Qed.
