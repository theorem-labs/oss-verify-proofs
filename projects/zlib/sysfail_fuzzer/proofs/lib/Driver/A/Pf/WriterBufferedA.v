(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDriverInputA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzCallA GzCallInstSA GzRepsCA GzWriteSA GzHandleSA GzWDepthBindA GzStackDepthsSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterBindingA WriterDirectCellsA WriterLoopFrameA WriterPositionWalkA WriterDirectA WriterBufferWalkA GzWritePf2A GzWritePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import WriterBufferModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeR6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation ablk3 := (AsanCtrl.aptr * Z * Z)%type.
Local Notation dstate := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation handle := (GzWriteSA.gz_whandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation wz := (Z_to_bv 64).
Local Notation tpw := (wz GzCallInstSA.gzc_RATPA).
Local Notation depth := (GzWriteSA.GZWRITE_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
  GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA).
Local Notation ANY := GzWritePfA.gzw_any.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterCopyPassA WriterLoopReturnA WriterLoopModelA GzWriteIdlePfA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunFacts StrError GzCompRunPf SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Section Buffered.
  Context {rc:runConstT}.
  Variables (resv:list (Z*Z)) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word)
    (fc:bv 32) (m:mem) (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) (R:footprint) (st:ModelA.PStateA) (d:dstate)
    (LB blocks:list ablk3) (FK:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (p:Z) (g:gzst) (buf len:Z) (src:list Z) (lo B:Z).
  Local Notation INV := (WriterBindingA.world resv ra sp tpw fc m L R st d LB blocks FK p g lo B).
  Local Notation spz := (bv_unsigned sp).
  Local Notation sc := (spz-160).
  Variables (j:list byte) (v8 v16:word).
  Local Notation FRAME := (WriterLoopFrameA.loop_frame p len j v8 v16 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Local Notation Q := (@GzWriteSA.gz_w_postA rc (GzCallInstSA.gzc_AHEAPA AInstanceFSA.AI_SA)
    (GzCallInstSA.gzc_apresA AInstanceFSA.AI_SA) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA
    GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA depth handle ra sp gp tpw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L LB blocks FK lo B p m R g d).

  Local Notation lift c := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 c).
  Local Notation loop hk fuel h bytes n := (wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel h bytes n len).
  Local Notation client := (GzCallInstSA.gzc_aclientA AInstanceFSA.AI_SA).
  Local Notation BASECOPY := (WriterCopyPassA.pass resv ra sp gp fc m L R st d LB blocks FK p g buf len src lo B).
  Local Notation FIN := (WriterLoopReturnA.success resv ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
    m L R st d LB blocks FK p g len src lo B j v8 v16).
  Local Notation FAIL := (WriterLoopReturnA.failure resv ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
    m L R st d LB blocks FK p g len src lo B j v8 v16).
  Hypotheses (HL:0<len<2^31) (BUF:0<buf) (LS:len<=zlen src) (BY:byte_list src)
    (B0:bytes_at psegsAS m buf (zbytes (zfirst len src)))
    (KEEP:GzCallA.gz_str_keptA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA client
        (GzCallA.gz_blocksA LB blocks FK) sp tpw buf len)
    (SEP:forall x,buf<=x<buf+len -> ~gzfpA (bmapA (DState.d_blocks d) blocks) p g x)
    (HULL:WriterDirectA.gwdA_hull GzCallInstSA.gzc_glob_shzA client buf len)
    (ASAN:TrampSysStmt2SA.buf_asanA m R buf len).
  Local Notation COPY := (BASECOPY HL BUF LS BY B0 KEEP SEP HULL ASAN).
  Local Notation CTX := (WriterBindingA.context resv ra sp fc m L R st d LB blocks FK p g src lo B).
  Local Notation slices := (WriterLoopFrameA.slices p len j v8 v16 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Local Notation start off n x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 reg21 x28 x29 x30 x31 F fcc mc :=
     (ANY x1 spz gp tpw x5 x6 x7 (wz (shadow_of p+17)) (wz p) x10 x11 x12 x13 x14 x15 x16 x17
       (wz (shadow_of p+6)) (wz (p+144)) (wz (buf+off)) reg21 (wz (p+48)) (wz (p+16)) (wz (p+136)) (wz (shadow_of p+18))
       (wz (shadow_of p+2)) (wz n) x28 x29 x30 x31 F GzWritePf2A.GZW_284 fcc mc).

  Lemma fits f off n mc Rc stc dc bc gc fcc F
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 reg21 x28 x29 x30 x31:word) :
    INV mc Rc stc dc bc gc fcc -> handle mc dc bc p gc -> DState.d_alloc_n dc<2^31 ->
    0<=off -> 0<n -> off+n<=len -> gz_size gc<>0 -> gz_pos gc+gz_skip gc+gz_have gc+n<=GZ_OFF_MAX ->
    rw_cells psegsAS mc sc FRAME -> gzw_copyA gc n=n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA Rc (lift (fun hk=>loop hk (S f) gc (zskip off src) n) dc) stc Q
       (start off n x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 reg21 x28 x29 x30 x31 F fcc mc).
  Proof.
    intros IV HD AN OF N END NZ POS FR K. eapply (bufA_done resv);[lia|].
    destruct (slices mc spz FR) as (_ & _ & C120 & C112).
    eapply (COPY mc Rc stc dc bc gc fcc F _ x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 reg21 x28 x29 x30 x31 off n FRAME);
      [exact IV|exact HD|exact AN|exact OF|exact N|exact END|exact NZ|exact POS|exact FR|reflexivity|exact C112|exact C120|].
    intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' I' H' FR'. split;[|intros NO;contradiction].
    intros _ y. eapply FIN; eassumption.
  Qed.

  Variable compress:PinnedGzipCloseA.compress resv.
  Local Notation COMP := (WriterBindingA.compress_call resv compress ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fc m L R st d LB blocks FK p g src lo B).

  Local Ltac use_walk :=
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA ?R0 ?c ?s ?q ?ms =>
      let pt := constr:(fun ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R0 c s q ms') in
      eapply (WriterDirectA.gwdA_impl_evt _ R0 c s q pt ms);[|intros ms' H;exact H]
    end.

  Lemma loop_entry f mc Rc stc dc bc gc fcc F
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 reg21 x28 x29 x30 x31:word) :
    INV mc Rc stc dc bc gc fcc -> handle mc dc bc p gc -> DState.d_alloc_n dc+GzWriteSA.GZCOMP_TICKS_A<2^31 ->
    len<gz_size gc -> gz_pos gc+gz_skip gc+gz_have gc+len<=GZ_OFF_MAX -> rw_cells psegsAS mc sc FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA Rc (lift (fun hk=>loop hk (S (S f)) gc src len) dc) stc Q
       (start 0 len x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 reg21 x28 x29 x30 x31 F fcc mc).
  Proof.
    intros IV HD TICKS LEN POS FR.
    pose proof (WriterDirectA.gwdA_wc _ _ _ _ _ _ _ HD) as HC.
    pose proof HD as (_ & REP & HAV & (WW & _) & _).
    assert (TICKVAL:0<GzWriteSA.GZCOMP_TICKS_A) by (vm_compute;reflexivity).
    assert (ALLOC:DState.d_alloc_n dc < 2^31) by lia.
    assert (NZ:gz_size gc<>0) by lia.
    destruct (Z.eq_dec (gzw_copyA gc len) len) as [FIT | PART].
    { change src with (zskip 0 src) at 1. eapply fits;try solve [eassumption|lia]. }
    set (k:=gzw_copyA gc len) in *.
    set (gn:=gzw_bstepA gc src len).
    set (n:=len-k).
    destruct (bufA_facts gc src len WW NZ ltac:(lia) LS BY) as (WWN & BLKS & SIZE & KR).
    fold gn k in WWN,BLKS,SIZE,KR.
    assert (NOK:gz_size gn<>0) by lia.
    assert (REML:0<n<=len) by (unfold n;lia).
    assert (SKIP:n<=zlen (zskip k src)) by (unfold zlen,zskip,n in *;rewrite length_skipn;lia).
    assert (BYS:byte_list (zskip k src)) by (now apply bufA_byte_list_zskip).
    pose proof HD as (_ & REP0 & _).
    destruct (GzWriteIdlePfA.gzwi_cellsA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA mc _ p gc REP0) as (_ & _ & _ & GR & _).
    assert (POS0:0<=gz_pos gc).
    { clear - GR HAV. unfold gz_ranges,gz_posbound in GR. intuition lia. }
    assert (SK0:0<=gz_skip gc) by (pose proof (proj1 WW) as (_ & _ & _ & _ & K0 & _);exact K0).
    destruct (WriterLoopModelA.step_position gc src len HAV POS0 SK0 KR POS) as (GN_POS & GN_SKIP & GN_HAVE).
    fold k gn in GN_POS,GN_SKIP,GN_HAVE.
    destruct (CTX mc Rc stc dc bc gc fcc IV HC ALLOC) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS).
    set (K := fun (x:Z*gzst*list Z) hk=>wbkA (S f) (zskip k src) n len (fst x) hk).
    apply (bufA_pass_eq resv);[lia|].
    eapply (bufA_run_eq resv _ (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gn [] ZW_NO_FLUSH)
                                   (fun x=>K x hk))).
    { exact (WriterLoopModelA.continuation_eq (fun rg hk => wbkA (S f) (zskip k src) n len rg hk)
                gn (ZHooksS.gs0 dc) WWN NOK SYS). }
    use_walk. destruct (slices mc spz FR) as (_ & _ & C120 & C112).
    eapply (COPY mc Rc stc dc bc gc fcc F _ x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 reg21 x28 x29 x30 x31 0 len FRAME);
      [exact IV|exact HD|exact ALLOC|lia|lia|lia|exact NZ|exact POS|exact FR|reflexivity|exact C112|exact C120|].
    intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 IV1 HD1 FR1.
    change (handle m1 dc bc p gn) in HD1. change (INV m1 Rc stc dc bc gn fcc) in IV1.
    split;[intros E;exfalso;apply PART;exact E|intros _]. apply evtF_done.
    eapply (COMP m1 Rc stc dc bc gn fcc [] K (GzCompRunPf.dr_rel gn (gz_blks gn)) GzWritePf2A.GZW_492 FRAME).
    - exact IV1.
    - exact (WriterDirectA.gwdA_wc _ _ _ _ _ _ _ HD1).
    - apply GzipDriverInputA.strict. exact (proj1 WWN).
    - exact TICKS.
    - vm_compute;split;[congruence|reflexivity].
    - vm_compute;reflexivity.
    - intros addr EXT NONZERO. exfalso. pose proof (proj1 WWN) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & WELL).
      destruct (WELL NOK) as (_ & _ & [[E _]|(q & QBUF & _)] & _);[lia|congruence].
    - reflexivity.
    - exact NOK.
    - exact (WriterLoopModelA.drain gn WWN NOK).
    - intros [[r g2] e2] kept ((WW2 & _ & (_ & SZ2 & _) & _) & _). unfold K;cbn [fst snd].
      cbn [fst snd] in WW2,SZ2. apply WriterLoopModelA.continuation;[exact WW2|lia|exact REML|exact SKIP|exact BYS].
    - intros x;unfold K;apply bufA_wbk_lfr.
    - intros [[r g2] e2] kept ((_ & PERM & (S0 & _) & _) & _);exact (conj PERM S0).
    - exact FR1.
    - reflexivity.
    - intros r g2 e2 kept m2 R2 st2 d2 b2 fc2 u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F2
        IV2 HC2 STRONG DR T2 FR2. pose proof (STRONG HD1) as HD2.
      pose proof (GzCompRunPf.ntk_le1 (r,g2,e2)) as NT.
      assert (AN2:DState.d_alloc_n d2<2^31) by (unfold GzWriteSA.GZCOMP_TICKS_A in TICKS;lia).
      destruct DR as ((WW2 & _ & CR & _ & RR) & DRAIN).
      destruct CR as (CGSELF & CGSIZE & CGWANT & CGIN & CGSKIP & CGD & CGAV & CGNEXT & CGL & CGPOS & CGH).
      cbn [fst snd] in *. unfold K;cbn [fst snd]. rewrite Z.add_0_r.
      destruct (CTX m2 R2 st2 d2 b2 g2 fc2 IV2 HC2 AN2) as (_ & _ & _ & RI & _).
      destruct RR as [[-> _]|[-> _]].
      + apply bufA_wbk_ok;[discriminate|].
        use_walk. eapply (GzWritePf2A.gzw_p492A R2 _ 0 spz m2 F2 fc2);[exact RI|left;reflexivity|discriminate|].
        intros _. apply evtF_done.
        eapply (fits f k n m2 R2 st2 d2 b2 g2 fc2);try solve [assumption|lia].
        eapply WriterLoopModelA.fit_empty;[exact (proj1 WW2)|lia|now apply DRAIN|lia].
      + apply bufA_wbk_fail.
        eapply (GzWritePf2A.gzw_p492A R2 _ (-1) spz m2 F2 fc2);[exact RI|right;reflexivity| |discriminate].
        intros _. eapply (FAIL m2 R2 st2 d2 b2 g2 fc2 F2 n);try solve [assumption|lia].

  Qed.
End Buffered.


Theorem buffered {rc:runConstT} resv (comp:PinnedGzipCloseA.compress resv) : WriterBindingA.buffered resv.
Proof.
  intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m L R st d LB bs FK p g buf len src lo B
    mc Rc stc dc bc gc fcc j w8 w16 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 F
    (PRE & PIN & MI & ST & CP & BK & LK & HD & NZ & PINC & QUOTA & HL & BUF & LS & BY & B0 & BCM & KEEP & AC
      & SEP & SEPC & POS & HULL & H0 & DS & DC & SELF & NEWS & ASAN) SMALL FR.
  pose proof (proj1 (proj2 PRE)) as TP;subst tp.
  assert (IV:WriterBindingA.world resv ra sp tpw fc m L R st d LB bs FK p g lo B mc Rc stc dc bc gc fcc).
  { exact (conj PRE (conj PIN (conj MI (conj ST (conj CP (conj BK (conj LK (conj PINC
      (conj (proj1 QUOTA) (conj H0 (conj DS (conj DC (conj SELF NEWS))))))))))))). }
  pose proof (proj2 PRE) as (_ & _ & _ & _ & _ & _ & _ & _ & AN & _).
  assert (TICKS:DState.d_alloc_n dc + GzWriteSA.GZCOMP_TICKS_A < 2^31).
  { change (DState.d_alloc_n d+GzWriteSA.GZWRITE_TICKS_A<2^31) in AN.
    unfold GzWriteSA.GZCOMP_TICKS_A, GzWriteSA.GZ_RUN_TICKS_A in *.
    change (DState.d_alloc_n d+24<2^31) in AN;lia. }
  pose proof (loop_entry resv ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m L R st d LB bs FK p g buf len src lo B
      j w8 w16 HL BUF LS BY B0 KEEP SEP HULL ASAN comp (Z.to_nat (2*len)) mc Rc stc dc bc gc fcc F
      x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 IV HD TICKS SMALL POS FR) as RUN.
  now rewrite Z.add_0_r in RUN.
Qed.

Theorem write {rc:runConstT} resv (comp:PinnedGzipCloseA.compress resv) (init:PinnedGzipCloseA.initialize resv) :
  WriterBindingA.write resv.
Proof. exact (WriterBindingA.implementation resv comp init (buffered resv comp)). Qed.
