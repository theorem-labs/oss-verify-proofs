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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPf6AU GzCompPf8AU GzipWriteSetupAU GzipOutputWriteAU GzipLoopRoundAU GzipLoopSourceAU GzipLoopHeadAU GzipOutputReuseAU GzipCompressedStartAU
  GzipCompEntryAU GzipStreamWindowAU GzipOutputHandleAU GzipCompressErrorStateAU GzipRuntimePinAU.
Import ListNotations.
Local Open Scope Z_scope.
Module NativeLayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Section Dispatch.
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
  Variable F0 : bvmap 5 word.
  Let SP := bv_unsigned sp.
  Let shape first := GzipCompressedStartAU.layout first last p flush caller s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  Let frame first := first ++ C8 (wz ret) :: last.
  Let point_at := point D sp tp L R LB LBL FK lo B m0 st d0 g0 p.
  Let source h := GzipLoopSourceAU.baseline L R m0 d0 LB LBL FK sp tp p g0 h ext.
  Hypothesis fits : GzipOutputWriteAU.needed <= D.
  Hypothesis flags : 0 <= flush <= 5.
  Hypothesis signed : -2^31 <= ret < 2^31.
  Hypothesis pre : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B.
  Hypothesis pin : GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m0 tp.
  Hypothesis original : handle m0 d0 LBL p g0.
  Hypothesis size : gz_size g <> 0.
  Hypothesis direct : gz_direct g = 0.
  Hypothesis exit : d = ZliftSKitP.zexit (ZHooksS.gs0 d) d0.
  Hypothesis input : source g.

  Definition written (ok : bool) h (d1 : ds) :=
    if GzipOutputState.need (gz_avail_out g) flush ret then
      GzWrite_m.wr_out (ZHooksS.hooksS ZHooksD.G0) (GzipOutputWriteAU.fuel g) g (ZHooksS.gs0 d) = Prog.MRet ((ok,h),ZHooksS.gs0 d1)
    else ok=true /\ h=g /\ d1=d.

  Definition error_site h d1 m1 fc ms :=
    point_at m1 d1 h fc /\ source h /\ GzipWriteSetupAU.calibrated m1 SP p (bv_unsigned tp-164) /\ gz_again h = 0 /\ 0 <= DslZlibS.zt_errno (DState.d_t d1) < 2^31 /\
        exists base q t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
          ms=GzipOutputWriteAU.result_machine false SP gp tp t0 t1 t2 p (base+gz_next h) (base+q) (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F0 fc m1.

  Definition issued ms :=
    exists ok h d1 m1 fc first,
      written ok h d1 /\ d1=ZliftSKitP.zexit (ZHooksS.gs0 d1) d0 /\ shape first /\
      rw_cells psegsAUS m1 (SP-272) (frame first) /\
      if ok then
        point_at m1 d1 (GzCompModelL.comp_g2 h) fc /\ source (GzCompModelL.comp_g2 h) /\
        0 < gz_avail_out (GzCompModelL.comp_g2 h) /\ gz_size h <> 0 /\ gz_direct h=0 /\
        exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6,
          ms=GzipLoopHeadAU.after GzipOutputState.Call ra SP gp tp t0 t1 t2 p 0 0 flush a0 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F0 fc m1
      else error_site h d1 m1 fc ms.

  Local Lemma room : 272 <= D.
  Proof. pose proof fits. assert (272 <= GzipOutputWriteAU.needed) by (apply Z.leb_le; reflexivity). lia. Qed.

  Lemma after_test h d1 m fc first ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 scratch other old0 old1 t3 t4 t5 t6 :
    written true h d1 -> d1=ZliftSKitP.zexit (ZHooksS.gs0 d1) d0 -> shape first -> source h ->
    gz_size h <> 0 -> gz_direct h=0 -> point_at m d1 h fc -> rw_cells psegsAUS m (SP-272) (frame first) ->
    evtF psegsAUS R issued (GzipOutputReuseAU.at_test ra SP gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 scratch other old0 old1 t3 t4 t5 t6 F0 fc m).
  Proof.
    intros wr ex layout baseline sz dir before fr.
    destruct (proj2 (proj1 layout) (wz ret)) as (width & _ & fields).
    pose proof (proj1 (proj1 (proj2 before))) as current.
    destruct (GzipStreamWindowAU.buffers _ _ m d1 LB LBL p h current sz dir)
      as (? & ? & ? & ? & ? & q & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & nx & upper & _ & _ & ao & _).
    assert (cap : 0 < gz_avail_out (GzCompModelL.comp_g2 h)).
    { unfold GzCompModelL.comp_g2. destruct (gz_avail_out h =? 0) eqn:zero.
      - change (0 < gz_size h). lia.
      - apply Z.eqb_neq in zero. lia. }
    eapply evtF_cut; [eapply GzipOutputReuseAU.run; first [exact room|exact sz|exact dir|exact pre|exact pin|
      exact original|exact before|exact fr|exact width|exact fields]|].
    intros ms (m1 & u & v & next & fr1 & _ & _ & dest). apply evtF_done. exists true,h,d1,m1,fc,first.
    split; [exact wr|]. split; [exact ex|]. split; [exact layout|]. split; [exact fr1|].
    split; [exact next|]. split; [apply GzipLoopSourceAU.reuse; exact baseline|].
    split; [exact cap|]. split; [exact sz|]. split; [exact dir|].
    exists ra,t0,t1,t2,u,v,a2,a3,a4,a5,a6,a7,scratch,t3,t4,t5,t6. exact dest.
  Qed.

  Lemma send m fc first b os k q ra t0 t1 t2 u v a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 :
    GzipOutputState.need (gz_avail_out g) flush ret = true -> gz_next g < q ->
    gz_out g=Some(b,os) -> bmapA (DState.d_blocks d) LBL b=Some k -> gz_next_out g=GpBuf q ->
    point_at m d g fc -> shape first -> rw_cells psegsAUS m (SP-272) (frame first) ->
    evtF psegsAUS R issued (GzipLoopHeadAU.after GzipOutputState.Send ra SP gp tp t0 t1 t2 p
      (ab3_addr k+gz_next g) (ab3_addr k+q) flush u v a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F0 fc m).
  Proof.
    intros needed pending out mapped next point0 layout fr.
    eapply evtF_cut; [eapply GzipWriteSetupAU.run; first [exact room|exact pre|exact pin|exact original|exact point0|exact layout|exact fr]|].
    intros ms (m1 & first1 & v0 & v1 & before & shape1 & fr1 & calibrated & _ & _ & ->).
    destruct (proj2 (proj1 shape1) (wz ret)) as (width & _).
    eapply evtF_cut; [eapply GzipOutputWriteAU.run; first [exact fits|exact size|exact direct|exact pending|exact out|exact mapped|
      exact next|exact pre|exact original|exact before|exact exit|exact fr1|exact width|exact calibrated]|].
    intros ms (ok & n & m2 & d2 & u0 & u1 & u2 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 &
      status & wr & ex & point2 & fr2 & calibrated2 & _ & dest).
    assert (baseline : source (gz_set_next n (gz_set_again 0 g))) by (apply (GzipLoopSourceAU.output _ _ _ _ _ _ _ _ _ _ _ _ _ (GzipOutputState.Wrote n)); exact input).
    assert (model : written ok (gz_set_next n (gz_set_again 0 g)) d2) by (unfold written; now rewrite needed).
    destruct ok.
    - subst n ms. eapply after_test; [exact model|exact ex|exact shape1|exact baseline|exact size|exact direct|exact point2|exact fr2].
    - destruct status as (_ & errno & ->). apply evtF_done.
      exists false,(gz_set_next n (gz_set_again 0 g)),d2,m2,fc,first1.
      split; [exact model|]. split; [exact ex|]. split; [exact shape1|]. split; [exact fr2|].
      split; [exact point2|]. split; [exact baseline|]. split; [exact calibrated2|]. split; [reflexivity|]. split; [exact errno|].
      exists (ab3_addr k),q,u0,u1,u2,u11,u12,u13,u14,u15,u16,u17,u28,u29,u30,u31. exact dest.
  Qed.

  Lemma run m fc first ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 :
    point_at m d g fc -> shape first -> rw_cells psegsAUS m (SP-272) (frame first) ->
    evtF psegsAUS R issued (GzipCompressedStartAU.head ra SP gp tp t0 t1 t2 p (gz_avail_out g) flush
      a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F0 fc m).
  Proof.
    intros before layout fr.
    pose proof (proj1 before) as post. pose proof (proj1 (proj2 before)) as saved.
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post)))))) as heap.
    pose proof original as (_ & rep & _ & _ & owned).
    destruct (entry D T 272 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(pose proof room; lia) pre rep owned)
      as (_ & _ & _ & (img & extent) & _ & _ & fp & (pos & _) & _).
    eapply evtF_cut; [eapply GzipLoopHeadAU.route; first [exact heap|exact (proj1 saved)|exact size|exact direct|exact flags|
      exact signed|exact img|exact extent|exact fp|exact pos|exact fr|exact (proj1 (proj1 layout))]|].
    intros ms (b & os & k & q & u & v & out & mapped & next & dest).
    unfold GzipOutputState.choose in dest.
    destruct (GzipOutputState.need (gz_avail_out g) flush ret) eqn:needed.
    - destruct (gz_next g <? q) eqn:pending.
      + subst ms. eapply send with (b:=b) (os:=os); [exact needed|now apply Z.ltb_lt|exact out|exact mapped|exact next|exact before|exact layout|exact fr].
      + assert (wr : written true g d).
        { unfold written. rewrite needed. apply GzCompModelL.wr_out_done.
          unfold GzCompModelL.wno,GzCompModelL.wnx. rewrite next. now apply Z.ltb_ge in pending. }
        subst ms. eapply after_test; [exact wr|exact exit|exact layout|exact input|exact size|exact direct|exact before|exact fr].
    - assert (nz : gz_avail_out g <> 0).
      { intro zero. unfold GzipOutputState.need in needed. rewrite zero in needed. discriminate. }
      assert (same : GzCompModelL.comp_g2 g=g) by (unfold GzCompModelL.comp_g2; now rewrite (proj2 (Z.eqb_neq _ _) nz)).
      destruct (GzipStreamWindowAU.buffers _ _ m d LB LBL p g (proj1 saved) size direct)
        as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ao & _).
      apply evtF_done. exists true,g,d,m,fc,first. split; [unfold written; rewrite needed; auto|].
      split; [exact exit|]. split; [exact layout|]. split; [exact fr|]. rewrite same.
      split; [exact before|]. split; [exact input|]. split; [lia|]. split; [exact size|]. split; [exact direct|].
      exists ra,t0,t1,t2,u,v,a2,a3,a4,a5,a6,a7,scratch,t3,t4,t5,t6. exact dest.
  Qed.

  Lemma model fuel ok h d1 :
    written ok h d1 ->
    GzWrite_m.dloop (ZHooksS.hooksS ZHooksD.G0) (S fuel) g ext flush ret (ZHooksS.gs0 d) =
      if ok then GzCompModelL.dl_defl fuel h ext flush (ZHooksS.gs0 d1)
      else Prog.MRet ((GzWrite_m.CoWrite ret,h,ext),ZHooksS.gs0 d1).
  Proof.
    unfold written. destruct (GzipOutputState.need (gz_avail_out g) flush ret) eqn:request.
    - intros wr. eapply GzCompModelL.dloop_wr; [exact request|exact wr].
    - intros (-> & -> & ->). apply GzCompModelL.dloop_nowr. exact request.
  Qed.

  Definition advanced ms :=
    (exists h d1 first,
       let start := GzCompModelL.comp_g2 h in
       written true h d1 /\ d1=ZliftSKitP.zexit (ZHooksS.gs0 d1) d0 /\ shape first /\
       (let '(h',rest,_,_) := GzWrite_m.defl_step start ext flush in
          GzipLoopSourceAU.baseline L R m0 d0 LB LBL FK sp tp p g0 h' rest) /\
       GzipLoopRoundAU.returned D L R LB LBL FK lo B m0 st d0 g0 p d1 start ext flush sp gp tp first last ms)
    \/ exists h d1 m1 fc first, written false h d1 /\ d1=ZliftSKitP.zexit (ZHooksS.gs0 d1) d0 /\ shape first /\
         rw_cells psegsAUS m1 (SP-272) (frame first) /\ error_site h d1 m1 fc ms.

  Lemma call ms : issued ms -> evtF psegsAUS R advanced ms.
  Proof.
    intros (ok & h & d1 & m1 & fc & first & wr & ex & layout & fr & status). destruct ok.
    - destruct status as (before & src & cap & sz & dir & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
        scratch & t3 & t4 & t5 & t6 & ->).
      set (start := GzCompModelL.comp_g2 h) in *.
      assert (properties : gz_size start <> 0 /\ gz_direct start=0).
      { unfold start,GzCompModelL.comp_g2. destruct (gz_avail_out h=?0); exact (conj sz dir). }
      pose proof original as (_ & rep & _ & _ & owned).
      destruct (entry D T 272 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(pose proof room; lia) pre rep owned)
        as (_ & _ & (low & _ & high & upper & _) & _).
      fold SP in low,high,upper.
      assert (inner : bv_unsigned (wz (SP-272)) <= bv_unsigned sp).
      { change (bv_unsigned (wa (SP-272)) <= SP). rewrite wa_unsigned; [lia|].
        pose proof (bv_unsigned_in_range 64 sp). pose proof (proj1 (proj1 (proj2 (proj2 (proj1 (proj1 before)))))) as floor_lo. unfold SP in *; lia. }
      pose proof (proj2 (proj1 layout) (wz ret)) as (width & _).
      destruct (GzipStreamWindowAU.buffers _ _ m1 d1 LB LBL p start (proj1 (proj1 (proj2 before))) (proj1 properties) (proj2 properties))
        as (z & ds' & b & os & k & q & inp & tail & stream & _).
      assert (depth : 272+GzStackDepthsSA.DEFL_STACK_SA <= D).
      { pose proof fits. assert (272+GzStackDepthsSA.DEFL_STACK_SA <= GzipOutputWriteAU.needed) by (apply Z.leb_le; reflexivity). lia. }
      eapply evtF_cut.
      + eapply GzipLoopRoundAU.at_call; [exact depth|exact flags|exact (proj1 properties)|exact (proj2 properties)|
          exact pre|exact pin|exact original|exact before| |exact fr|exact (proj1 (proj1 layout))|exact width].
        eapply (GzipLoopSourceAU.at_call resv D T L R st LB LBL FK sp tp caller fc0 fc lo B m0 d0 g0 p m1 d1 start ext (wz (SP-272))); [pose proof room; lia|exact inner|exact cap|exact pre|exact original|exact before|exact src].
      + intros ms returned. apply evtF_done. left. exists h,d1,first.
        split; [exact wr|]. split; [exact ex|]. split; [exact layout|]. split; [|exact returned].
        fold start. destruct (GzWrite_m.defl_step start ext flush) as [[[h' rest] code] n] eqn:result.
        unfold GzipLoopRoundAU.returned in returned. fold start in returned. rewrite result in returned.
        destruct returned as (? & ? & ? & _ & _ & consumed & _).
        eapply GzipLoopSourceAU.advance; [exact stream|exact result|exact consumed|exact src].
    - apply evtF_done. right. exists h,d1,m1,fc,first. exact (conj wr (conj ex (conj layout (conj fr status)))).
  Qed.

  Lemma step m fc first ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 :
    point_at m d g fc -> shape first -> rw_cells psegsAUS m (SP-272) (frame first) ->
    evtF psegsAUS R advanced (GzipCompressedStartAU.head ra SP gp tp t0 t1 t2 p (gz_avail_out g) flush
      a1 a2 a3 a4 a5 a6 a7 scratch t3 t4 t5 t6 F0 fc m).
  Proof. intros before layout fr. eapply evtF_cut; [eapply run; eassumption|exact call]. Qed.
End Dispatch.
