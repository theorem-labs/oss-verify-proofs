(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m ZHooksS GzipOutputState GzipWriteErrorFlags.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzStateP ZliftSKitP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzWriteSAU
  GzDpostSeqAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU GzipCompressionReturnAU GzipStrerrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectFailureStateAU GzErrNullAU GzipLoopLiftAU GzipLoopRunAU GzipWriteFlagStateAU GzipWriteDiagnosticAU GzipLoopFinishAU GzipWriteDispatchAU GzipDirectInputAU GzipFlagStoreAU GzCompPf6AU GzCompPf8AU GzipWriteSetupAU GzipOutputWriteAU GzipLoopRoundAU GzipLoopSourceAU GzipLoopHeadAU GzipOutputReuseAU GzipCompressedStartAU
  GzipCompEntryAU GzipStreamWindowAU GzipOutputHandleAU GzipCompressErrorStateAU GzipRuntimePinAU.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Section Finish.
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


  #[local] Abbreviation point := GzipLoopRoundAU.checkpoint.


  #[local] Abbreviation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
  Variables D T lo B p flush ret : Z.
  Variables (L : NativeLayout.alayout) (R : footprint) (LB LBL : list (AsanCtrl.aptr*Z*Z)) (FK : list NativeLayout.ablock).
  Variables (m0 : word -> option byte) (st : ModelA.PStateA) (d0 d : ds) (g0 g : gzst) (ext : list Z).
  Variables caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word.
  Variables (fc0 : bv 32) (last : list cell).
  Let SP := bv_unsigned sp.
  Let shape first := GzipCompressedStartAU.layout first last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  Let point_at := point D sp tp L R LB LBL FK lo B m0 st d0 g0 p.
  Let X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0.
  Let e := DslZlibS.zt_errno (DState.d_t d).
  Let updated := GzCompModelL.comp_wrg flush ret e g.
  Hypothesis fits : GzipOutputWriteAU.needed <= D.
  Hypothesis flags : 0<=flush<=5.
  Hypothesis ticks : GzOpenS.GZERROR_TICKS <= T.
  Hypothesis pre : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B.
  Hypothesis pin : GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp.
  Hypothesis original : handle m0 d0 LBL p g0.

  #[local] Abbreviation finished := (@GzWriteSAU.gz_c_post_cAU rc (Heap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

  Let Q := finished D caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m0 R g0 d0.

  Lemma from_ending ms :
    d=ZliftSKitP.zexit (ZHooksS.gs0 d) d0 ->
    GzipLoopRunAU.ending D lo B p flush L R LB LBL FK m0 st d0 g0 caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      last (GzWrite_m.CoWrite ret) g ext d ms ->
    GzipLoopLiftAU.terminal (ModelA.amallocD resv) ModelA.afreeD R d0 st Q flush (GzWrite_m.CoWrite ret) g ext (ZHooksS.gs0 d) ms.
  Proof.
    intros ex (m & fc & first & F & layout & signed & frame & failure).
    cbn [GzipLoopLiftAU.terminal]. rewrite <-ex.
    pose proof failure as ((post & saved & sched & cfg & alloc & blocks & size & self & ids) & _ & _ & again & _).
    set (cs := first ++ C8 (wz ret) :: last) in *.
    apply GzErrNullAU.implMDA_prefixEAU.
    eapply evtF_cut.
    - exact (GzipWriteDiagnosticAU.run resv D T lo B p flush ret L R LB LBL FK m0 st d0 d g0 g ext
        caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 last fits flags signed pre pin original
        m fc first F ms layout frame failure).
    - intros ms1 (m4 & text & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 &
        t3 & t4 & t5 & t6 & mono & post4 & frame4 & kept & f76 & f104 & f108 & lower & upper & bytes & ->).
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post)))))) as heap.
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post4)))))) as heap4.
      pose proof (GzipWriteFlagStateAU.after L R _ L R _ LB LBL FK m m4 d g p flush ret e heap heap4 (proj1 saved) again mono kept f76 f104 f108) as flags4.
      destruct (GzipWriteFlagStateAU.checkpoint m0 d0 g0 m d g m4 LBL p flush ret e saved size self ids flags4)
        as (h4 & saved4 & size4 & self4 & ids4).
      fold updated in h4,saved4,size4,self4,ids4. pose proof h4 as (_ & rep4 & _ & ((_ & extension) & _) & owned4).
      assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
      { intros a hit. exact (proj2 (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) original hit)). }
      let Y := constr:(GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p updated) in
        assert (sub : forall a, Y a -> X a).
      { intros a hit. pose proof (GzipDirectFailureStateAU.window d d LBL p updated [] 0 false a eq_refl owned4 hit) as within.
        change (gzfpA (bmapA (DState.d_blocks d) LBL) p updated a) in within.
        unfold X,gzfpA. unfold gzfpA in within. now rewrite blocks,ids4,self4 in within. }
      assert (above : forall a, GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p updated a -> AddrAUS.img_hi<=a).
      { intros a hit. exact (GzipDirectFailureStateAU.above_image AI L R _ LB LBL FK m4 d d p updated [] 0 false a heap4 eq_refl h4 hit). }
      assert (room : 272+GzStackDepthsSA.GZERROR_STACK_SA <= D).
      { pose proof fits. assert (272+GzStackDepthsSA.GZERROR_STACK_SA <= GzipOutputWriteAU.needed) by (apply Z.leb_le; reflexivity). lia. }
      assert (frame_fit : 272<=D) by (pose proof fits; assert (272 <= GzipOutputWriteAU.needed) by (apply Z.leb_le; reflexivity); lia).
      pose proof original as (_ & rep0 & _ & _ & own0).
      destruct (entry D T 272 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep0 own0)
        as (_ & _ & (low & _ & _ & _ & _) & [image range] & _ & _ & _ & (pos & top) & _).
      fold SP in low,range. pose proof (proj1 (proj2 (proj2 (proj1 post4)))) as stack.
      destruct (Frame.stk_split psegsAUS m4 lo (SP-272) SP stack ltac:(lia)) as [stk _].
      assert (pre_fc : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc lo B).
      { destruct pre as [data (thread & aligned & even & _ & facts)].
        exact (conj data (conj thread (conj aligned (conj even (conj (proj1 (proj2 post4)) facts))))). }
      destruct (GzipErrorDeniedAU.nested_error resv D T 272 L R R m0 m4 st st d0 d LB LBL FK caller
        (wz (GzipStrerrorCallAU.return_pc false)) sp tp fc lo B X room ltac:(lia) eq_refl ticks ltac:(lia) eq_refl
        pre_fc pin post4 own sched cfg alloc stk) as (inner & pin4 & current).
      destruct (proj2 (proj1 layout) (wz ret)) as (_ & shape4 & _).
      destruct (GzipLoopFinishAU.frame_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape4 frame4) as (_ & _ & junk & ready).
      pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & shadows) & _) _].
      apply evtF_done.
      eapply (GzipCompressionReturnAU.finish resv false D T) with (junk:=junk) (m:=m4) (g:=updated);
        [exact current|exact post4|exact sub|exact own|exact blocks|exact saved4|exact size4|exact room|exact image|
         exact range|exact ready|].
      eapply (GzipStrerrorCallAU.report resv false); [exact image|exact shadows|apply unsigned_lit; pose proof (@ATOP_hi rc); lia|
        pose proof (@ATOP_hi rc); lia|exact (proj2 (proj2 extension))|exact rep4|exact owned4|exact above|
        exact lower|exact upper|exact bytes|exact pin4|exact inner].
  Qed.
End Finish.
