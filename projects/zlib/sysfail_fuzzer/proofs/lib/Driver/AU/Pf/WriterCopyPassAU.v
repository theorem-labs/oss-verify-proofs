(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzCallAU GzCallInstSAU GzRepsCAU GzWriteSAU GzHandleSAU StrErrorStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterBindingAU WriterCommitAU WriterAreasAU WriterAppendHandleAU WriterBufferInputAU WriterDirectAU GzWritePf4AU WriterCopyUpdatesAU GzWritePf2AU GzWritePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import WriterBufferModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation ablk3 := (AsanCtrl.aptr * Z * Z)%type.
Local Notation dstate := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation handle := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation wz := (Z_to_bv 64).
Local Notation tpw := (wz GzCallInstSAU.gzc_RATPA).
Local Notation depth := (GzWriteSAU.GZWRITE_DEPTH_AU GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA
  GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA).
Local Notation ANY := GzWritePfAU.gzwu_any.

Section Copy.
  Context {rc:runConstT}.
  Variables (resv:list (Z*Z)) (ra sp gp:word) (fc:bv 32) (m:mem) (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (R:footprint)
    (st:ModelA.PStateA) (d:dstate) (LB blocks:list ablk3) (FK:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (p:Z) (g:gzst)
    (buf len:Z) (src:list Z) (lo B:Z).
  Local Notation INV := (WriterBindingAU.world resv ra sp tpw fc m L R st d LB blocks FK p g lo B).
  Local Notation client := (GzCallInstSAU.gzc_aclientA AInstanceFSAU.AI_SA).
  Local Notation cells0 := (GzCallAU.gz_blocksA LB blocks FK).
  Local Notation spz := (bv_unsigned sp).
  Local Notation sc := (spz-160).
  Local Notation floor := (sc-4096).
  Hypothesis HL: 0 < len < 2^31.
  Hypothesis BUF: 0 < buf.
  Hypothesis LS: len<=zlen src.
  Hypothesis BY:byte_list src.
  Hypothesis B0: bytes_at psegsAUS m buf (zbytes (zfirst len src)).
  Hypothesis KEEP: GzCallAU.gz_str_keptA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA client cells0 sp tpw buf len.
  Hypothesis SEP: forall x,buf<=x<buf+len -> ~ gzfpA (bmapA (DState.d_blocks d) blocks) p g x.
  Hypothesis HULL: WriterDirectAU.gwdA_hull GzCallInstSAU.gzc_glob_shzA client buf len.
  Hypothesis ASAN: TrampSysStmt2SAU.buf_asanA m R buf len.

  Lemma pass (mc:mem) Rc stc dc bc gc fcc (F:bvmap 5 word) (Q:machine_state->Prop)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 s4 s6 x28 x29 x30 x31:word)
      off n stack :
    let cur:=buf+off in let k:=gzw_copyA gc n in let remsrc:=zskip off src in
    INV mc Rc stc dc bc gc fcc -> handle mc dc bc p gc -> DState.d_alloc_n dc < 2^31 ->
    0<=off -> 0<n -> off+n<=len -> gz_size gc<>0 -> gz_pos gc+gz_skip gc+gz_have gc+n<=GZ_OFF_MAX ->
    rw_cells psegsAUS mc sc stack -> Z.of_nat (cells_size stack)<=160 ->
    rw_cells psegsAUS mc (spz-112) [c8 (p+48)] -> rw_cells psegsAUS mc (spz-120) [c8 (shadow_of p+5)] -> rw_cells psegsAUS mc (spz-128) [c8 (p+40)] ->
    (forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) m',
       INV m' Rc stc dc bc (gzw_bstepA gc remsrc n) fcc ->
       handle m' dc bc p (gzw_bstepA gc remsrc n) -> rw_cells psegsAUS m' sc stack ->
       (k=n -> forall y1 y2 y3:word,
         evtF psegsAUS Rc Q (ANY (wz GzWritePf2AU.GZWU_484) spz gp tpw t0 t1 t2 (wz (shadow_of p+17)) (wz p)
           y1 y2 y3 a3 a4 a5 a6 a7 (wz (shadow_of p+6)) (wz (p+144)) (wz (cur+k)) (wz cur) (wz (p+136))
           (wz (p+16)) (wz k) (wz (shadow_of p+18)) (wz (shadow_of p+2)) (wz (n-k)) t3 t4 t5 t6 F GzWritePfAU.GZWU_912 fcc m')) /\
       (k<>n -> forall y3:word,evtF psegsAUS Rc Q (ANY (wz GzWritePf2AU.GZWU_588) spz gp tpw t0 t1 t2 (wz (shadow_of p+17)) (wz p)
           (wz p) (wz 0) y3 a3 a4 a5 a6 a7 (wz (shadow_of p+6)) (wz (p+144)) (wz (cur+k)) (wz cur) (wz (p+136))
           (wz (p+16)) (wz k) (wz (shadow_of p+18)) (wz (shadow_of p+2)) (wz (n-k)) t3 t4 t5 t6 F AddrAUS.f_gz_comp fcc m'))) ->
    evtF psegsAUS Rc Q (ANY x1 spz gp tpw x5 x6 x7 (wz (shadow_of p+17)) (wz p) x10 x11 x12 x13 x14 x15 x16 x17
       (wz (shadow_of p+6)) (wz (p+144)) s4 (wz cur) s6 (wz (p+16)) (wz (p+136)) (wz (shadow_of p+18))
       (wz (shadow_of p+2)) (wz n) x28 x29 x30 x31 F GzWritePf2AU.GZWU_292 fcc mc).
  Proof.
    cbv zeta. intros IV HD AN OF N END NZ POS FR FRS C112 C120 C128 CONT.
    pose proof (WriterDirectAU.gwdA_wc _ _ _ _ _ _ _ HD) as HC.
    destruct (WriterBindingAU.context resv ra sp fc m L R st d LB blocks FK p g src lo B mc Rc stc dc bc gc fcc IV HC AN)
      as (MI & ST & GEO & ROOM & FS & PA & FP & BLK & P & PH & AL & LOW & BOUNDS & SYS).
    pose proof GEO as (SPAN & SPL & TOP & HI & IMG).
    pose proof BLK as (_ & _ & PM).
    pose proof (WriterBindingAU.input resv ra sp fc m L R st d LB blocks FK p g buf len src lo B HL B0 KEEP SEP HULL ASAN
                mc Rc stc dc bc gc fcc IV HC AN) as (SRC & OWN & AS & APART).
    destruct (WriterBufferInputAU.from_handle _ _ mc dc bc p gc n HD NZ N) as (b & s & ob & CEL).
    pose proof CEL as (IG & M & NE & SZ & DISJ & H0 & FIT & PAIR & SR & ZERO & ZNZ & HAVE & NEXT & AV & INB & SIZE & PS & (junk & D0) & SH).
    pose proof HD as (_ & _ & _ & (WW & _) & (_ & MAP & _)).
    assert (IB:In b (gz_blks gc)) by (unfold gz_blks;rewrite IG;cbn;auto).
    destruct (MAP b IB) as (ob' & MAP' & IN). rewrite M in MAP';injection MAP' as <-.
    assert (BC:forall ob,In ob bc -> 0<=ab3_addr ob /\ 0<=ab3_size ob /\ ab3_addr ob+ab3_size ob<=ATOP)
      by (intros obj I;apply BOUNDS,in_or_app;auto).
    pose proof (BC ob IN) as (A0 & S0 & BMAX).
    pose proof (bufA_copy gc n (proj1 WW) NZ ltac:(lia)) as (HS & KE & _).
    set (k:=gzw_copyA gc n) in *. set (h:=gzw_haveA gc) in *. set (a:=ab3_addr ob) in *.
    assert (K:0<=k<=n) by lia.
    assert (RPOS:0<=gz_avail_in gc).
    { pose proof (proj1 WW) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W). destruct (W NZ) as (_ & _ & WI & _).
      destruct WI as [[E _]|(q & EQ & Q0 & NZQ & QEND)];lia. }
    set (nin:=gz_ptr_val a (WriterAppendHandleAU.next gc)) in *.
    pose proof IV as (_ & _ & _ & _ & ((_ & _ & _ & _ & HEAP0 & _) & _) & _).
    assert (Apositive: 0<a).
    { assert (INALL: In (GzCallAU.to_ablockS ob) (GzCallAU.gz_blocksA LB bc FK)).
      { apply in_or_app;left;apply in_map,in_or_app;auto. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AInstanceFSAU.AI_SA _ _ _ _ _ _ HEAP0 INALL) as (ADDR & _).
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI<=a) in ADDR. assert (0<OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by (vm_compute;reflexivity). lia. }
    assert (N0:0<nin).
    { destruct (Z.eq_dec (gz_avail_in gc) 0);[rewrite ZERO by assumption;lia|].
      destruct (WriterAppendHandleAU.buffered_input gc (zskip off src) n b s WW NZ IG N) as (_ & SOME & _).
      - unfold zlen,zskip in *;rewrite length_skipn;lia.
      - destruct (SOME n0) as (q & EQ). pose proof (proj1 WW) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W).
        destruct (W NZ) as (_ & _ & WI & _). destruct WI as [[E _]|(qq & EQQ & QG & _ )];[lia|].
        rewrite EQ in EQQ;injection EQQ as <-. rewrite ZNZ by assumption. rewrite EQ;cbn;lia. }
    assert (DDEP:4256<=depth) by (vm_compute;discriminate).
    assert (HIGH:HIGHMEM_LO<=floor) by (pose proof ATOP_lo;unfold HIGHMEM_LO;lia).
    assert (SPVAL:bv_unsigned (wz sc)=sc) by (apply unsigned_lit;lia).
    assert (SPST:0<=sc<=2^47) by (pose proof ATOP_lo;lia).
    assert (LO:lo<=floor) by lia.
    assert (SAFE:n<=zlen (zskip off src)) by (unfold zlen,zskip in *;rewrite length_skipn;lia).
    assert (BYS:byte_list (zskip off src)) by (now apply bufA_byte_list_zskip).
    eapply (GzWritePf4AU.gzwu_p292AU Rc Q p n (gz_size gc) (gz_avail_in gc) (gz_ptr_val a (gz_next_in gc)) nin a h spz mc F fcc);
      [exact ROOM|exact FS|exact MI|exact P|exact BLK|exact FP|exact PA|exact C112|exact C120|exact C128|exact AV|lia|exact NEXT
      |exact INB|exact SIZE|exact SR|exact ZERO|exact ZNZ|exact HAVE|lia|exact Apositive|pose proof ATOP_hi;lia|exact N0|pose proof ATOP_hi;lia|lia|].
    intros m1 y13 MU1 WM1 MI1 BK1 AV1 NX1 IN1 SI1.
    replace (Z.min n (gz_size gc-h)) with k by lia. replace (h+a) with (a+h) by lia.
    assert (ST1:stk psegsAUS m1 lo spz) by (eapply WriterCommitAU.stack_up; eassumption).
    assert (IV1:INV m1 Rc stc dc bc gc fcc).
    { eapply (WriterBindingAU.store resv ra sp tpw fc m L R st d LB blocks FK p g lo B mc Rc stc dc bc gc fcc m1 gc sc
      [(p+136,p+144)]);[exact IV|exact GEO|exact AN|exact HC|lia|exact MU1|exact WM1| |exact MI1|exact ST1|reflexivity|auto].
      eapply WriterAreasAU.normalize_effect;exact HD. }
    pose proof (WriterBindingAU.inner_pre resv ra sp tpw fc m L R st d LB blocks FK p g lo B m1 Rc stc dc bc gc fcc
      4096 0 (wz GzWritePf2AU.GZWU_484) IV1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(lia))
      as (PRE & _).
    destruct PRE as ((AH1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & RT1 & _ & SS1 & _ & (STF & _) & _) &
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LTOP & _)).
    rewrite SPVAL in SS1,LTOP.
    pose proof (WriterAreasAU.store_asan mc m1 p Rc buf len ltac:(lia) PM MU1 WM1 AS) as BA1.
    destruct BA1 as [ZERO_LEN | (SSH & AW & WSH & RBUF)];[lia|].
    pose proof (proj1 AW) as BUFAM.
    assert (BUFHI: buf+len <= 2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in BUFAM;lia).
    assert (SPLIT:buf+len<=p \/ p+248<=buf).
    { destruct (Z_le_gt_dec (buf+len) p);[auto|]. destruct (Z_le_gt_dec (p+248) buf);[auto|exfalso].
      apply (APART (Z.max p buf) ltac:(lia)). left;lia. }
    assert (SRC1:bytes_at psegsAUS m1 buf (zbytes (zfirst len src))).
    { eapply bytes_at_transport;[exact SRC|exact MU1|].
      unfold zbytes,zfirst. rewrite length_map,length_firstn. cbn [disjoint_from].
      assert (len<=Z.of_nat (length src)) by exact LS. lia. }
    assert (FITS:Z.of_nat (Z.to_nat k)=k) by lia.
    assert (BL: length (zbytes (zfirst k (zskip off src)))=Z.to_nat k).
    { unfold zbytes,zfirst;rewrite length_map,length_firstn. unfold zlen in SAFE;lia. }
    pose proof (WriterAreasAU.read_prefix m1 buf src len off k OF ltac:(lia) ltac:(lia) LS SRC1) as RD.
    assert (DU: amem_rng (a+h) k /\ rng Rc (a+h) k /\
      (0<k -> shz psegsAUS m1 (a+h) k /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m1 (a+h) k /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng Rc (a+h) k)).
    { eapply (WriterAreasAU.destination L Rc (ModelA.psa_m stc) LB bc FK m1 ob h k (zlen s));
      try solve [assumption|lia].
      split;[|exact (proj2 SH)].
      eapply GzLeafStateAU.shz_agreeA;[exact A0|exact (proj1 SH)| |].
      all: intros;eapply (WriterAreasAU.normalize_shadow mc m1 p PM MU1);pose proof ATOP_hi;lia. }
    destruct DU as (DAM & DRNG & DW).
    pose proof (WriterAreasAU.slice_asan m1 Rc buf len off k ltac:(lia) ltac:(lia) OF ltac:(lia) ltac:(lia)
              (or_intror (conj SSH (conj AW (conj WSH RBUF))))) as BS.
    assert (SRNG:rng Rc (buf+off) k) by (eapply rng_sub;[exact RBUF| |];lia).
    assert (NR: (a+h+k<=buf+off \/ buf+off+k<=a+h)).
    { eapply (WriterAreasAU.handle_apart (bmapA (DState.d_blocks dc) bc) p gc (buf+off) k ob b h);
      [exact IB|exact NE|exact M|exact H0|lia|intros x X;apply APART;lia]. }
    assert (SRP:buf+off+k<=floor \/ sc<=buf+off).
    { eapply (WriterAreasAU.stack_apart L Rc (ModelA.psa_m stc) LB bc FK m1 sc floor (buf+off) k);
      [exact AH1| |lia|lia|lia].
      intros x X. specialize (OWN x ltac:(lia)). rewrite SPVAL in OWN. exact (proj1 OWN). }
    assert (D1:rw_cells psegsAUS m1 (a+h) [CB (Z.to_nat k) junk]).
    { eapply rw_cells_transport;[exact D0|exact MU1|exact WM1|].
      cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r,FITS;intuition lia. }
    assert (POS1:rw_cells psegsAUS m1 (p+16) [c8 (gz_pos gc)]).
    { eapply rw_cells_transport;[exact PS|exact MU1|exact WM1|]. cbn [disjoint_from cells_size csize c8];intuition lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflRepA.mapped_of_stkA m1 lo spz floor 4096 ST1 LO ltac:(lia) IMG) as MAPF.
    assert (RFL:rng Rc floor 4096) by (eapply rng_sub;[exact STF| |];lia).
    destruct (WriterDirectCellsAU.gwc_bounds _ _ mc dc bc p gc HC) as (_ & _ & SKPOS & POS0 & _).
    pose proof HD as (_ & _ & HV0 & _). unfold GZ_OFF_MAX in POS.
    pose proof (WriterCopyUpdatesAU.gzw_mcpy_updatesA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
      Rc Q spz p (buf+off) (a+h) n (gz_avail_in gc) (gz_pos gc) (Z.to_nat k)
      (zbytes (zfirst k (zskip off src))) junk m1 F fcc) as COPY. cbv zeta in COPY. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in COPY. rewrite FITS in COPY. eapply COPY;
      [exact BL|exact RD|lia|lia|exact NR|exact D1| |exact RT1|exact MI1|exact HIGH|exact SPST|exact SS1|exact MAPF
      |left;lia|exact SRP|exact ROOM|exact RFL|exact SRNG|exact DRNG| |exact DAM|lia|lia|exact P|exact BK1|exact FP
      |exact AV1|lia|lia|exact POS1|lia|lia|lia|lia|].
    - intro KP. destruct BS as [Z0|(SS & WW' & _ )];[lia|]. destruct (DW KP) as (DS & DW' & _);auto.
    - intro KP. destruct BS as [Z0|(_ & _ & SWS & _ )];[lia|]. destruct (DW KP) as (_ & _ & DWS);auto.
    - intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m2 MU2 WM2 MI2 BK2 DST2 AV2 PS2.
      assert (MU:munch (WriterCommitAU.windows p a h k floor sc) mc m2).
      { eapply munch_trans; eapply munch_weaken; [|exact MU1| |exact MU2]; intros x OUT;clear - OUT;cbn [WriterCommitAU.windows outside] in *;tauto. }
      assert (WM:wmono psegsAUS mc m2) by (eapply wmono_trans;eassumption).
      assert (FR2:rw_cells psegsAUS m2 sc stack).
      { eapply rw_cells_transport;[exact FR|exact MU|exact WM|].
        clear - PH P A0 BMAX H0 FIT FRS SZ K LO AL SPST. cbn [WriterCommitAU.windows disjoint_from]. intuition lia. }
      assert (NEXT2:rw_cells psegsAUS m2 (p+136) [c8 nin]).
      { eapply rw_cells_transport;[exact NX1|exact MU2|exact WM2|].
        clear - PH P A0 BMAX H0 FIT DISJ SZ K LO AL SPST. cbn [disjoint_from cells_size csize c8]. intuition lia. }
      set (gn:=gzw_bstepA gc (zskip off src) n).
      pose proof IV as (_ & _ & _ & _ & (( _ & _ & _ & _ & AH & _) & _) & _).
      assert (HN: handle m2 dc bc p gn).
      { eapply (WriterCommitAU.commit mc m2 L Rc (ModelA.psa_m stc) LB bc FK dc p gc (zskip off src) n b s ob floor sc);
        try solve [assumption|lia]. }
      assert (ST2:stk psegsAUS m2 lo spz) by (eapply WriterCommitAU.stack_up;[exact ST|exact WM|exact IMG]).
      pose proof (bufA_facts gc (zskip off src) n WW NZ N SAFE BYS) as (_ & BLKS & _).
      assert (INV2:INV m2 Rc stc dc bc gn fcc).
      { eapply (WriterBindingAU.store resv ra sp tpw fc m L R st d LB blocks FK p g lo B mc Rc stc dc bc gc fcc m2 gn floor
        (WriterCommitAU.windows p a h k floor sc)); [exact IV|exact GEO|exact AN|exact HC|lia|exact MU|exact WM| |exact MI2|exact ST2| |].
        - eapply WriterCommitAU.effects;[exact HD|exact CEL|reflexivity|reflexivity|reflexivity|lia].
        - unfold gn,gzw_bstepA,gzw_g1A;destruct (gz_avail_in gc =? 0);reflexivity.
        - unfold gn;rewrite BLKS;auto. }
      exact (CONT t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m2 INV2 HN FR2).
  Qed.
End Copy.
