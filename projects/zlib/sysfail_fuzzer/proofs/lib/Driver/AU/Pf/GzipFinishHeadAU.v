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
Import ListNotations.
Local Open Scope Z_scope.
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
  Variables caller sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Let SP := bv_unsigned sp.
  Let X := gzfpA (bmapA (DState.d_blocks d) LBL) p g.
  Let post m := cpost D sp tp L R LB LBL FK X lo m0 st d m LBL fc B R.
  Let setup j1 j2 extra := GzipCompressedStartAU.setup_frame j1 j2 extra (wz flush) p caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  Let edits := [(p+108,p+112);(p+144,p+148)].
  Hypothesis room : 272<=D.
  Hypothesis pre : cpre D T L R m0 st d LB LBL FK caller sp tp fc lo B.
  Hypothesis pin : GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp.
  Hypothesis original : handle m0 d LBL p g.

  Definition site (link kept k10 k11 : word) (nested : bool) (a0 a1 a2 : word) m :=
    GzCompPfAU.gzc_ms1 (if nested then wz GzCompPf2AU.GZC_668 else link) SP gp tp t0 t1 t2 (wz (gz_avail_in g)) (wz (p+136)) p (if nested then wz p else a0) (if nested then wz 4 else a1) (wz flush) a3 a4 a5 a6 a7 (wz (shadow_of p+18)) (wz (p+144)) kept
      (wz (shadow_of p+13)) k10 k11 t3 t4 t5 t6 F (if nested then AddrAUS.f_gz_comp else GzCompPf2AU.GZC_688) fc m.

  Local Lemma store m1 m2 cs :
    post m1 -> rw_cells psegsAUS m1 (SP-272) cs -> munch edits m1 m2 ->
    wmono psegsAUS m1 m2 -> mem_inv psegsAUS m2 ->
    post m2 /\ rw_cells psegsAUS m2 (SP-272) cs.
  Proof.
    intros before saved changed mono valid. pose proof original as (_ & rep0 & _ & _ & owned).
    destruct (entry D T 272 L R m0 st d LB LBL FK caller sp tp fc lo B p g ltac:(lia) pre rep0 owned)
      as (_ & _ & (low & _ & _ & _ & _) & _ & _ & _ & _ & (pos & top) & floor & _).
    fold SP in low. pose proof (proj1 (proj2 (proj2 (proj1 before)))) as stack.
    assert (stack2 : Frame.stk psegsAUS m2 lo SP).
    { eapply Frame.stk_transport_disjoint; [exact stack|exact changed|exact mono|]. cbn [edits Frame.disjoint_from fst snd]. intuition lia. }
    assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
    { intros a hit. exact (proj2 (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) original hit)). }
    destruct rep0 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (k & mapped & addr & span) & _).
    assert (windows : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) lo SP X edits).
    { constructor; [|constructor; [|constructor]]; right; split.
      all: first [exists k; split; [apply in_or_app; left; apply in_map; apply in_or_app; right; eapply bmapA_In; exact mapped|cbn [fst snd]; lia]|
        intros a within; left; cbn [fst snd] in within; lia]. }
    split.
    - eapply (GzipErrorDeniedAU.stores_after resv D T L R R m0 m1 m2 st st d d LB LBL LBL FK caller sp tp fc fc lo B X edits);
        first [exact pre|exact pin|exact before|exact own|reflexivity|lia|exact changed|exact mono|exact windows|exact valid|exact stack2].
    - eapply Frame.rw_cells_transport; [exact saved|exact changed|exact mono|]. cbn [edits Frame.disjoint_from fst snd]. intuition lia.
  Qed.

  Let blank := GzipFinishModel.inner_handle g.
  Let inner := GzipOutputWriteAU.needed.
  Let ret := wz GzCompPf2AU.GZC_668.
  Let stackptr := wz (SP-272).
  Let point m := GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d g p m d blank fc.

  Definition prepared link kept k10 k11 j1 j2 extra ms :=
    exists (nested : bool) m b0 b1 b2,
      (if nested then flush<>4 \/ gz_avail_in g<>0 else flush=4 /\ gz_avail_in g=0) /\
      point m /\ rw_cells psegsAUS m (SP-272) (setup j1 j2 extra) /\
      cpre inner T L R m st d LB LBL FK ret stackptr tp fc lo B /\
      cpre D T L R m st d LB LBL FK caller sp tp fc lo B /\
      GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp /\
      GzipLoopSourceAU.baseline L R m d LB LBL FK stackptr tp p blank blank [] /\
      ms=site link kept k10 k11 nested b0 b1 b2 m.


  Local Lemma after_stores link kept k10 k11 (nested : bool) m1 m2 j1 j2 extra b0 b1 b2 :
    272+inner <= D -> gz_size g<>0 -> 0<=gz_avail_in g<2^31 ->
    (if nested then flush<>4 \/ gz_avail_in g<>0 else flush=4 /\ gz_avail_in g=0) ->
    GzipCompressErrorStateAU.state m0 d LBL g m1 d LBL g p -> post m1 ->
    rw_cells psegsAUS m1 (SP-272) (setup j1 j2 extra) ->
    munch edits m1 m2 -> wmono psegsAUS m1 m2 -> mem_inv psegsAUS m2 ->
    rw_cells psegsAUS m2 (p+108) [C4 (wz 0)] -> rw_cells psegsAUS m2 (p+144) [C4 (wz 0)] ->
    prepared link kept k10 k11 j1 j2 extra (site link kept k10 k11 nested b0 b1 b2 m2).
  Proof.
    intros fits size bounds branch saved post1 before changed mono valid finish0 avail0.
    destruct (store _ _ _ post1 before changed mono valid) as [post2 frame].
    pose proof (GzipFinishBlankAU.after L R _ L R _ LB LBL FK m1 m2 d g p
      (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post1)))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post2)))))) (proj1 saved) size (proj1 bounds) changed mono finish0 avail0) as cleared.
    assert (ready : point m2).
    { split; [exact post2|]. split; [exact (GzipCompressErrorStateAU.compose _ _ _ _ _ _ _ _ _ _ _ _ _ saved cleared eq_refl)|].
      repeat split; reflexivity. }
    pose proof original as (_ & rep & _ & _ & owned).
    destruct (entry D T 272 L R m0 st d LB LBL FK caller sp tp fc lo B p g ltac:(clear -room; lia) pre rep owned) as (_ & _ & (low & _) & _).
    fold SP in low.
    assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
    { intros a h. exact (proj2 (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) original h)). }
    pose proof (proj1 (proj2 (proj2 (proj1 post2)))) as stack.
    pose proof (proj1 (Frame.stk_split psegsAUS m2 lo (SP-272) SP stack ltac:(lia))) as below.
    assert (positive : 0<inner) by (apply Z.ltb_lt; reflexivity).
    destruct (GzipErrorDeniedAU.nested_call resv inner T positive D T 272 L R R m0 m2 st st d d
      LB LBL FK caller ret sp tp fc lo B X fits ltac:(lia) eq_refl (Z.le_refl _) ltac:(lia) eq_refl
      pre pin post2 own eq_refl eq_refl eq_refl below) as (nested_pre & nested_pin & current).
    exists nested,m2,b0,b1,b2.
    split; [exact branch|]. split; [exact ready|]. split; [exact frame|]. split; [exact nested_pre|].
    split; [exact current|]. split; [exact nested_pin|]. split; [|reflexivity]. intros a ptr nonempty. change (0<0) in nonempty. lia.
  Qed.

  Lemma at_flag link r8 r18 r19 r21 r26 r27 b0 b1 b2 m1 j1 j2 extra ext :
    272+inner<=D -> gz_size g<>0 -> gz_direct g=0 -> gz_finish g<>0 -> 0<=flush<=5 ->
    GzipLoopSourceAU.baseline L R m0 d LB LBL FK sp tp p g g ext ->
    GzipLoopRoundAU.checkpoint D sp tp L R LB LBL FK lo B m0 st d g p m1 d g fc ->
    rw_cells psegsAUS m1 (SP-272) (setup j1 j2 extra) ->
    evtF psegsAUS R (prepared link r21 r26 r27 j1 j2 extra)
      (GzipResetStartAU.site GzCompPf2AU.GZC_592 link SP gp tp t0 t1 t2 r8 p flush b0 b1 b2 a3 a4 a5 a6 a7
        r18 r19 r21 r26 r27 t3 t4 t5 t6 F fc m1).
  Proof.
    intros fits size direct pending flags input (post1 & state1 & _) frame.
    pose proof (proj1 (GzipLoopRunAU.input_facts D lo B p flush L R LB LBL FK m0 st d g caller sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 flags original ext size input)) as bounds.
    pose proof original as (_ & rep0 & _ & _ & owned).
    destruct (entry D T 272 L R m0 st d LB LBL FK caller sp tp fc lo B p g ltac:(lia) pre rep0 owned)
      as (_ & _ & (low & _ & _ & _ & _) & [img extent] & apart & _ & fp & (pos & top) & floor & _).
    fold SP in low,extent,apart,frame. pose proof (proj1 state1) as (mode & rep1 & _).
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep1) as (_ & _ & avail & _ & block).
    destruct (GzipFlagStoreAU.fields _ _ _ _ _ _ rep1 mode) as [_ fin].
    pose proof (proj1 (proj2 (proj1 post1))) as inv.
    unfold GzipResetStartAU.site.
    pose proof (GzipCompEntryAU.gzcm_cells_nthAU psegsAUS m1 (SP-272) _ 3 frame ltac:(cbn; lia)) as flush_slot.
    change (rw_cells psegsAUS m1 (SP-272+120) [C8 (wz flush)]) in flush_slot.
    replace (SP-272+120) with (SP-152) in flush_slot by ring.
    eapply (GzCompPf2AU.gzc_p592AU R _ p flush (gz_avail_in g) SP m1 F fc);
      [exact img|eapply rng_sub; [exact extent|lia|lia]|exact inv|exact pos|exact block|exact fp|exact apart|exact flush_slot|exact flags|exact fin|exact avail|exact bounds| |].

    - intros fl empty m2 arg changed mono valid block2 zero avail2. apply evtF_done.
      rewrite empty in avail2. eapply (after_stores link r21 r26 r27 false m1 m2 j1 j2 extra arg b1 b2);
        first [exact fits|exact size|exact bounds|exact (conj fl empty)|exact state1|exact post1|exact frame|exact changed|exact mono|exact valid|exact zero|exact avail2].
    - intros recursive m2 changed mono valid block2 zero avail2. apply evtF_done.
      eapply (after_stores link r21 r26 r27 true m1 m2 j1 j2 extra b0 b1 b2);
        first [exact fits|exact size|exact bounds|exact recursive|exact state1|exact post1|exact frame|exact changed|exact mono|exact valid|exact zero|exact avail2].
  Qed.
End Pending.
