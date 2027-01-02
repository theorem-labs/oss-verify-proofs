(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallInstSA GzRepsCA GzOpenSA GzWriteSA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPf2A GzErrNullA GzipCompEntryA GzipRuntimePinA
  GzipCompressedStartA GzipDeflateLandingA GzipDirectFailureStateA GzipLoopFinishA GzipLoopLiftA GzipLoopRoundA GzipLoopRunA GzipOutputHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA GzipDiagnosticA GzipCompressionReturnA.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation frame := 288.
Section Return.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation cpre := (@GzOpenSA.cpreA rc (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation entry := (GzipCompEntryA.gzcm_entryA (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    GzCallInstSA.gzc_sys_pre_lawA (GzCallInstSA.gzc_aheap_below_lawA AI) (GzCallInstSA.gzc_aheap_fp_lawA AI)
    GzCallInstSA.gzc_rt_shbase_lawA (GzCallInstSA.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation finished := (@GzWriteSA.gz_c_post_cA rc (Heap.AHEAP AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
    GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

  Lemma from_ending D T lo B p flush L R LB LBL FK m0 st d0 g0
      caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 last h tail d1 ms :
    frame + GzStackDepthsSA.GZERROR_STACK_SA <= D -> GzOpenS.GZERROR_TICKS <= T ->
    cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B ->
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp -> handle m0 d0 LBL p g0 ->
    d1 = ZliftSKitP.zexit (ZHooksS.gs0 d1) d0 ->
    GzipLoopRunA.ending D lo B p flush L R LB LBL FK m0 st d0 g0 caller sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 last GzWrite_m.CoCorrupt h tail d1 ms ->
    GzipLoopLiftA.terminal (ModelA.amallocD resv) ModelA.afreeD R d0 st
      (finished D caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m0 R g0 d0)
      flush GzWrite_m.CoCorrupt h tail (ZHooksS.gs0 d1) ms.
  Proof.
    intros room ticks pre pin original ex (start & ext & made & first & layout & _ & step & returned).
    unfold GzipLoopRoundA.returned in returned. rewrite step in returned.
    destruct returned as (m & F & fc & (post & state & sched & cfg & alloc & blocks & size & self & ids) &
      _ & _ & _ & cells & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->).
    set (SP := bv_unsigned sp) in *.
    set (cs := first ++ C8 (wz (-2)) :: last) in *.
    destruct ((proj2 (proj1 layout)) (wz (-2))) as (_ & shape & fields). fold cs in shape,fields.
    destruct (GzipLoopFinishA.frame_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape cells) as (_ & _ & junk & restored).
    assert (pointer : rw_cells psegsAS m (SP-160) [C8 (wz p)]).
    { apply (GzipCompressedStartA.read_field m SP cs 160 p); [|exact cells].
      unfold GzipCompressedStartA.fields in fields. apply (proj1 (Forall_forall _ _) fields (160,p)). cbn [In]; tauto. }
    pose proof original as (_ & rep0 & _ & _ & owned0).
    assert (positive : 0 < GzStackDepthsSA.GZERROR_STACK_SA) by (apply Z.ltb_lt; reflexivity).
    destruct (entry D T frame L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep0 owned0)
      as (_ & _ & (low & _) & (img & extent) & _ & _ & _ & (pos & top) & _).
    fold SP in low,extent.
    set (X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0).
    assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
    { intros a hit. exact (proj2 (GzipOutputHandleA.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) original hit)). }
    pose proof (proj1 (proj2 (proj2 (proj1 post)))) as stack.
    destruct (Frame.stk_split psegsAS m lo (SP-frame) SP stack ltac:(lia)) as [inner_stack _].
    assert (pre_fc : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc lo B).
    { destruct pre as [data (thread & aligned & even & _ & facts)].
      exact (conj data (conj thread (conj aligned (conj even (conj (proj1 (proj2 post)) facts))))). }
    destruct (GzipErrorDeniedA.nested_error resv D T frame L R R m0 m st st d0 d1 LB LBL FK caller (wz GzCompPf2A.GZC_1660)
      sp tp fc lo B X room ltac:(lia) eq_refl ticks ltac:(lia) eq_refl pre_fc pin post own sched cfg alloc inner_stack)
      as (inner & pin1 & current).
    pose proof (proj1 state) as (_ & rep & _ & ((well & extra) & cursor) & owned).
    assert (sub : forall a, GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d1) LBL) p h a -> X a).
    { intros a hit. pose proof (GzipDirectFailureStateA.window d1 d1 LBL p h [] 0 false a eq_refl owned hit) as cover.
      unfold X,gzfpA in *. now rewrite blocks,ids,self in cover. }
    cbn [GzipLoopLiftA.terminal]. rewrite <-ex. apply GzErrNullA.implMDA_prefixE.
    unfold GzipLoopRoundA.registers,GzipDeflateLandingA.loop_machine,GzipDeflateLandingA.destination.
    eapply (GzCompPf2A.gzc_p1640A R _ p SP); [exact img|eapply rng_sub; [exact extent|lia|lia]|exact pointer|].
    apply evtF_done. eapply (GzipCompressionReturnA.finish_diagnostic resv GzipCompressionReturnA.Corrupt _ D T)
      with (junk:=junk) (m:=m) (g:=h); first [exact current|exact post|exact sub|exact own|exact blocks|exact state|
        exact size|exact room|exact img|exact extent|exact restored|idtac].
    eapply GzipDiagnosticA.corrupt; first [exact pos|exact rep|exact owned|exact pin1|exact inner|
      exact (proj2 (proj2 extra))|reflexivity|idtac].
    - apply unsigned_lit. pose proof (@ATOP_hi rc); lia.
    - intros a hit. exact (GzipDirectFailureStateA.above_image AI L R _ LB LBL FK m d1 d1 p h [] 0 false a
        (proj1 (proj1 current)) eq_refl (proj1 state) hit).
  Qed.
End Return.
