(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m ZHooksS GzipOutputState GzipWriteErrorFlags.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzDeflCvSA GzCallInstSA GzRepsCA GzWriteSA
  GzDpostSeqA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipWriteCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA GzCompPf2A GzipWriteDispatchA GzipDirectInputA GzipFlagStoreA GzCompPf6A GzCompPf8A GzipWriteSetupA GzipOutputWriteA GzipLoopRoundA GzipLoopSourceA GzipLoopHeadA GzipOutputReuseA GzipCompressedStartA
  GzipCompEntryA GzipStreamWindowA GzipOutputHandleA GzipCompressErrorStateA GzipRuntimePinA.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Section Diagnostic.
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


  #[local] Abbreviation point := GzipLoopRoundA.checkpoint.


  #[local] Abbreviation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
  Variables D T lo B p flush ret : Z.
  Variables (L : NativeLayout.alayout) (R : footprint) (LB LBL : list (AsanCtrl.aptr*Z*Z)) (FK : list NativeLayout.ablock).
  Variables (m0 : word -> option byte) (st : ModelA.PStateA) (d0 d : ds) (g0 g : gzst) (ext : list Z).
  Variables caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word.
  Variables (fc0 : bv 32) (last : list cell).
  Let SP := bv_unsigned sp.
  Let shape first := GzipCompressedStartA.layout first last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  Let point_at := point D sp tp L R LB LBL FK lo B m0 st d0 g0 p.
  Let X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0.
  Let e := DslZlibS.zt_errno (DState.d_t d).
  Let updated := GzCompModelL.comp_wrg flush ret e g.
  Hypothesis fits : GzipOutputWriteA.needed <= D.
  Hypothesis flags : 0<=flush<=5.
  Hypothesis signed : -2^31 <= ret < 2^31.
  Hypothesis pre : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B.
  Hypothesis pin : GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m0 tp.
  Hypothesis original : handle m0 d0 LBL p g0.

  Definition report_pc := GzCompPf2A.GZC_1616.
  Definition reported m fc cs F ms :=
    exists m4 text t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 u1 u2 u3 u4 u5 u6 u7 u8 u9 t3 t4 t5 t6,
      wmono psegsAS m m4 /\ cpost D sp tp L R LB LBL FK X lo m0 st d m4 LBL fc B R /\
      rw_cells psegsAS m4 (SP-288) cs /\
      (forall x, (exists k, In k (LB++LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k+ab3_size k) ->
        ~ (p+76 <= bv_unsigned x < p+80) -> ~ (p+104 <= bv_unsigned x < p+112) -> m4 x=m x) /\
      rw_cells psegsAS m4 (p+76) [C4 (if e=?11 then wz 1 else wz 0)] /\
      rw_cells psegsAS m4 (p+104) [C4 (wz (gz_reset updated))] /\
      rw_cells psegsAS m4 (p+108) [C4 (wz (gz_finish updated))] /\
      AddrAS.d_errmsgstr <= bv_unsigned text /\
      bv_unsigned text+Z.of_nat (length (StrError.strerror_m e))+1 <= AddrAS.d_errmsgstr+AddrAS.dz_errmsgstr /\
      bytes_at psegsAS m4 (bv_unsigned text) (map (Z_to_bv 8) (StrError.strerror_m e++[0])) /\
      ms=GzCompPfA.gzc_any (wz report_pc) SP gp tp t0 t1 t2 (wz p) u1 text a1 a2 a3 a4 a5 a6 a7 u2 u3 u4 u5 u6 u7 u8 u9
        (wz (shadow_of (GzCallInstSA.gzc_errno_addrA tp))) (wz (GzCallInstSA.gzc_errno_addrA tp)) t3 t4 t5 t6 F report_pc fc m4.

  Lemma run m fc first F ms :
    let cs := first ++ C8 (wz ret) :: last in
    shape first -> rw_cells psegsAS m (SP-288) cs ->
    GzipWriteDispatchA.error_site D lo B p L R LB LBL FK m0 st d0 g0 ext sp gp tp F g d m fc ms ->
    evtF psegsAS R (reported m fc cs F) ms.
  Proof.
    intros cs layout frame (before & _ & calibrated & again0 & errno & base & q & t0 & t1 & t2 &
      a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->).
    destruct before as (post & saved & sched & cfg & alloc & blocks & old_size & self & ids).
    pose proof (proj1 saved) as (mode & rep & have & well & owned). pose proof original as (_ & rep0 & _ & _ & own0).
    assert (room : 288 <= D) by (pose proof fits; assert (288 <= GzipOutputWriteA.needed) by (apply Z.leb_le; reflexivity); lia).
    destruct (entry D T 288 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep0 own0)
      as (_ & _ & (low & _ & _ & _ & _) & _ & _ & _ & fp & (pos & top) & floor & _).
    fold SP in low. destruct (GzipCompEntryA.gzcm_fieldsA _ _ _ _ _ _ rep) as (_ & _ & _ & _ & block).
    destruct (GzipDirectInputA.write_fields _ _ _ _ _ _ rep) as (_ & again & _). rewrite again0 in again.
    destruct (GzipFlagStoreA.fields _ _ _ _ _ _ rep mode) as [reset finish].
    assert (own : forall a, X a -> exists k, In k (LB++LBL) /\ ab3_addr k <= a < ab3_addr k+ab3_size k).
    { intros a hit. exact (proj2 (GzipOutputHandleA.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) original hit)). }
    pose proof (proj1 (proj2 (proj1 post))) as inv.
    pose proof (proj1 (proj2 (proj2 (proj1 post)))) as stack.
    destruct (Frame.stk_split psegsAS m lo (SP-288) SP stack ltac:(lia)) as [stk _].
    destruct (proj1 layout) as [slot record]. destruct (record (wz ret)) as [width [_ fields]].
    destruct (GzipCompEntryA.gzcm_cells_splitA psegsAS m (SP-288) first _ last frame) as (_ & ret_cell & _).
    rewrite slot in ret_cell. replace (SP-288+152) with (SP-136) in ret_cell by ring.
    pose proof (GzipRuntimePinA.zero_pin _ _ _ _ pin) as zero_pin.
    unfold GzipOutputWriteA.result_machine.
    eapply (GzipWriteCallsA.write_error_at resv D T fits _ caller sp tp fc0 fc m0 st d0 L R R LB LBL FK lo B X
      p flush ret (wz (gz_reset g)) (wz (gz_finish g)) cs m d F);
      first [exact pre|exact zero_pin|exact post|exact own|intros x hit; now left|exact sched|exact cfg|exact alloc|
        exact pos|exact top|exact block|exact fp|exact frame|solve [unfold cs; lia]|exact stk|exact inv|
        exact calibrated|exact again|exact reset|exact finish|exact flags|exact signed|exact errno|idtac].
    - change (cells_size cs = 288%nat). unfold cs. lia.
    - fold SP. unfold GzipCompressedStartA.fields in fields.
      repeat first [exact ret_cell | match goal with |- rw_cells _ _ (SP-?off) [C8 (wz ?v)] =>
        apply (GzipCompressedStartA.read_field m SP cs off v); [apply (proj1 (Forall_forall _ _) fields (off,v)); cbn [In]; tauto | exact frame] end | split].
    - intros m4 text y0 y1 y2 b1 b2 b3 b4 b5 b6 b7 y3 y4 y5 y6 mono inv4 block4 post4 fr4 stk4
        fa fr ff keep lower upper bytes. apply evtF_done.
      eexists m4,text,y0,y1,y2,b1,b2,b3,b4,b5,b6,b7,_,_,_,_,_,_,_,_,_,y3,y4,y5,y6.
      split; [exact mono|]. split; [exact post4|]. split; [exact fr4|]. split; [exact keep|].
      unfold updated. rewrite <-GzipWriteErrorFlags.model. unfold GzipWriteErrorFlags.writer.
      split; [exact fa|]. split; [destruct ((flush=?4) && (ret=?1))%bool in fr |- *; exact fr|].
      split; [destruct ((flush=?4) && negb (ret=?1))%bool in ff |- *; exact ff|].
      split; [exact lower|]. split; [exact upper|]. split; [exact bytes|reflexivity].
  Qed.
End Diagnostic.
