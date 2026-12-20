(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBufferMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAU PinnedSequenceAU LocPin0SAU LocPin0InstSAU NativeWriteSpecAU.
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzWriteDSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePfAU WriterContinuationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWritePf GzWriteRun GzRunNoWf GzWriteRunNoWf GzWriteHeadModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzCompRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA TrampSysStmt2SAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU WriterRepFrameAU GzAvailIdlePfAU GzWriteLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWritePfAU GzWritePf2AU GzWritePf3AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA ZliftDexitA GzPostFoldAU GzFpKeepSAU GzRclientLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA GzKeepTransAU GzBufAsanKeepAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCDr DeflMuFuelC GzZeroModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzHandleSAU GzAclientDownAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WriterClientAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWritePf3AU GzWritePf5AU WriterCellsAU WriterDirectCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterHandleAU WriterDirectModelAU.
Import ListNotations.
Open Scope Z_scope.

Module HM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteHeadModelL.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HKK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation zbytesP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes.
#[local] Abbreviation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation GZMAXS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_OFF_MAX.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInputOrigin.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDriverInputAU.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Section WriterDirectAU.
  Context {rc : runConstT}.

  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation cpostA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Abbreviation whandle_cA := (GzWriteSAU.gz_whandle_cAU gz_defrep gz_infrep).
  #[local] Abbreviation w_postA :=
    (@GzWriteSAU.gz_w_postAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS).
  #[local] Abbreviation str_keptA := (GzCallAU.gz_str_keptA sched_fp errno_addrA sys_fpA aclientS).
  #[local] Abbreviation lpinA := (GzipRuntimePinAU.pin psegsAUS LOCPS).
  #[local] Abbreviation GZWD :=
    (GzWriteSAU.GZWRITE_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation GZCD :=
    (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
       STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation liftAU := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).
  #[local] Abbreviation TPW := (Z_to_bv 64 RATPA).

  Hypothesis HDW : GzWriteDSAU.GZWRITE_FRAME_AU <= GZWD.
  Hypothesis HDK : 0 < GZWD - 160.

  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis K_CL : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis K_SPUSH : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis K_EPUSH : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis K_AHF : @GzCallAU.GZA_AHEAP_FRAME rc psegsAUS AHEAPS.
  Hypothesis K_RXF : @GzCallAU.GZA_RAUXV_FRAME rc psegsAUS rauxv_okA.
  Hypothesis K_SCF : @GzCallAU.GZA_SCHED_FRAME rc psegsAUS sched_rep.
  Hypothesis K_RTF : @GzCallAU.GZA_RT_FRAME rc psegsAUS rt_cellsS.
  Hypothesis K_GLF : @GzCallAU.GZA_GLOB_FRAME rc psegsAUS glob_shzS.
  Hypothesis K_SWR : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis K_EWR : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis K_TR : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis K_MO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis K_AL : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis K_CSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis K_CA : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis K_XOS : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis K_SN : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis K_EN : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis K_LPA : GzipRuntimePinAU.call_law psegsAUS apresS RATPA LOCPS.
  Hypothesis K_LPX : GzipRuntimePinAU.controls_law sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis K_EZ : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis K_XB : @GzCallAU.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis K_OSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis K_OLOC : GzipRuntimePinAU.heap_law AHEAPS RATPA LOCPS.

  Hypothesis K_FPK : GzFpKeepSAU.FPK_A AHEAPS.
  Hypothesis K_FRESH : GzRclientLawsAU.GZA_ACLIENT_FRESH AHEAPS aclientS.
  Hypothesis K_FKA : GzPostFoldAU.GZA_AHEAP_FK_APART AHEAPS.
  Hypothesis K_NONCL : GzRclientLawsAU.GZA_APRES_NONCLIENT apresS aclientS.
  Hypothesis K_CH : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis K_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.

  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis K_AHW : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis K_APW : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis K_RXW : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis K_SCW : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis K_RTW : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis K_GLW : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis K_SKW : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.

  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.

  Hypothesis LPOS : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock),
    AHEAPS L RNG s LBs m -> In b LBs -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b.

  Hypothesis K_BAK : @GzBufAsanKeepAU.GZA_BUF_ASAN_KEEP rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS
                       sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS
                       glob_shzS atraces_okS aresv_okS aclientS.

  Hypothesis K_AWIN : GzCallAU.GZA_AHEAP_WIN AHEAPS.

  Hypothesis H_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.

  Hypothesis HCDP : 0 < GZCD.
  Hypothesis HCD8 : GZCD mod 8 = 0.

  Hypothesis HCOMP : @PinnedWriteAU.gz_comp_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                       sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV
                       gz_defrep gz_infrep aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                       GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A.

  Hypothesis K_CDN : GzAclientDownAU.GZA_ACLIENT_DOWN aclientS.
  Hypothesis K_CRL : WriterClientAU.GZA_ACLIENT_RELIST aclientS.

  Definition gwdA_stmt : Prop :=
    @WriterContinuationAU.wr_dir_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep aclientS
      DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A MEMCPY_DEPTH_A
      STRERR_DEPTH_A ERRNO_DEPTH_A.

  Definition gwdA_hull := GzipDriverInputAU.hull glob_shzS aclientS.

  Definition gwdA_inv (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32) : Prop :=
    call_preA GZWD GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B
    /\ lpinA m tp
    /\ mem_inv psegsAUS m1 /\ stk psegsAUS m1 lo (bv_unsigned sp - 160)
    /\ cpostA GZWD sp tp AL RNG LB LBL FK (GzStateBlkA.gzfpA (Lof d LBL) p g) lo m st1 d1 m1 LBL1 fc1 B RNG1
    /\ GzCallAU.gz_bkeepA d d1 LBL (GzStateBlkA.gzfpA (Lof d LBL) p g) /\ GzCallAU.gz_lkeepA d d1 LBL LBL1
    /\ lpinA m1 tp
    /\ DState.d_alloc_n d <= DState.d_alloc_n d1
    /\ whandleA m d LBL p g
    /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
    /\ gz_self g1 = gz_self g
    /\ (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).

  Lemma gwdA_wc : forall (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst),
    whandleA m d LBL p g -> whandle_cA m d LBL p g.
  Proof. intros m d LBL p g H. apply GzWriteSAU.gz_whandle_whandle_cAU. exact H. Qed.

  Lemma gwdA_spre : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (T : Z) (ra2 : word),
    gwdA_inv ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
    bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d1 + T < 2 ^ 31 ->
    call_preA GZWD T AL RNG1 m1 st1 d1 LB LBL1 FK ra2 sp tp fc1 lo B /\ lpinA m1 tp.
  Proof. intros. eapply WriterHandleAU.hnd_spreA; eassumption. Qed.

  Lemma gwdA_pre : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (D T : Z) (ra2 : word),
    gwdA_inv ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
    lo <= bv_unsigned sp - 160 ->
    0 < D -> D <= GZWD - 160 -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d1 + T < 2 ^ 31 ->
    call_preA D T AL RNG1 m1 st1 d1 LB LBL1 FK ra2 (Z_to_bv 64 (bv_unsigned sp - 160)) tp fc1 lo B
    /\ lpinA m1 tp.
  Proof. intros. eapply WriterHandleAU.hnd_preA; eassumption. Qed.

  Lemma gwdA_frame : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (Dk : Z) (m2 : mem) (RNG2 : footprint) (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (fc2 : bv 32)
      (cs : list cell),
    gwdA_inv ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
    GzRdOpsNrLeafPfAU.nrl_geoA 160 (bv_unsigned sp) lo ->
    whandle_cA m1 d1 LBL1 p g1 ->
    cpostA Dk (Z_to_bv 64 (bv_unsigned sp - 160)) tp AL RNG1 LB LBL1 FK (GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) lo
      m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
    rw_cells psegsAUS m1 (bv_unsigned sp - 160) cs -> Z.of_nat (cells_size cs) <= 160 ->
    rw_cells psegsAUS m2 (bv_unsigned sp - 160) cs.
  Proof. intros. eapply WriterHandleAU.hnd_frameA; eassumption. Qed.

  Lemma gwdA_depth : forall (Dk : Z) (sp : word) (AL : alayout) (RNG1 RNG2 : footprint) (LB LBL1 LBL2 : list ablk3)
      (FK : list ablock) (lo B : Z) (m1 m2 : mem) (st1 st2 : PStateA) (d1 d2 : DSA) (fc1 fc2 : bv 32) (p : Z)
      (g1 : gzst) (T : Z) (ra1 : word),
    GzRdOpsNrLeafPfAU.nrl_geoA 160 (bv_unsigned sp) lo -> lo <= bv_unsigned sp - GZWD ->
    call_preA (GZWD - 160) T AL RNG1 m1 st1 d1 LB LBL1 FK ra1 (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA)
      fc1 lo B ->
    whandle_cA m1 d1 LBL1 p g1 ->
    0 < Dk -> Dk <= GZWD - 160 -> (bv_unsigned sp - 160 - Dk) mod 8 = 0 ->
    cpostA Dk (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG1 LB LBL1 FK
      (GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) lo m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
    cpostA (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG1 LB LBL1 FK
      (GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) lo m1 st2 d2 m2 LBL2 fc2 B RNG2.
  Proof. intros. eapply WriterHandleAU.hnd_depthA; eassumption. Qed.

  Lemma gwdA_callI : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (m2 : mem) (RNG2 : footprint) (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (g2 : gzst) (fc2 : bv 32),
    gwdA_inv ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
    GzRdOpsNrLeafPfAU.nrl_geoA 160 (bv_unsigned sp) lo ->
    whandle_cA m1 d1 LBL1 p g1 -> DState.d_alloc_n d1 < 2 ^ 31 ->
    cpostA (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) tp AL RNG1 LB LBL1 FK
      (GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) lo m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
    GzCallAU.gz_bkeepA d1 d2 LBL1 (GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) -> GzCallAU.gz_lkeepA d1 d2 LBL1 LBL2 ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e) ->
    stk psegsAUS m2 (bv_unsigned sp - 160) (bv_unsigned sp) ->
    DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
    DState.d_alloc_n d1 <= DState.d_alloc_n d2 ->
    gz_self g2 = gz_self g1 ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
    gwdA_inv ra sp tp fc m AL RNG st d LB LBL FK p g lo B m2 RNG2 st2 d2 LBL2 g2 fc2.
  Proof. intros. eapply WriterHandleAU.hnd_callA; eassumption. Qed.

  Lemma gwdA_storeI : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (m2 : mem) (g2 : gzst) (spk : Z) (W : list (Z * Z)),
    gwdA_inv ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
    GzRdOpsNrLeafPfAU.nrl_geoA 160 (bv_unsigned sp) lo -> DState.d_alloc_n d1 < 2 ^ 31 ->
    whandle_cA m1 d1 LBL1 p g1 ->
    lo <= spk <= bv_unsigned sp ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m1 m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m1 m2 ->
    GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL1 FK) spk (bv_unsigned sp)
      (GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) W ->
    mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (bv_unsigned sp) ->
    gz_self g2 = gz_self g1 ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
    gwdA_inv ra sp tp fc m AL RNG st d LB LBL FK p g lo B m2 RNG1 st1 d1 LBL1 g2 fc1.
  Proof. intros. eapply WriterHandleAU.hnd_storeA; eassumption. Qed.

  Lemma gwdA_bytes_same : forall (m m' : mem) (a : Z) (bs : list byte),
    Mem.bytes_at psegsAUS m a bs ->
    (forall i, (i < length bs)%nat -> m' (Mem.wa (a + Z.of_nat i)) = m (Mem.wa (a + Z.of_nat i))) ->
    Mem.bytes_at psegsAUS m' a bs.
  Proof. exact GzipBufferMemoryAU.bytes_same. Qed.

  Lemma gwdA_post_bytes : forall (D : Z) (sp tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3)
      (FK : list ablock) (X : Z -> Prop) (lo B : Z) (m m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32)
      (buf len : Z) (bs : list byte),
    cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len ->
    (forall x, buf <= x < buf + len -> ~ X x) ->
    Z.of_nat (length bs) <= len ->
    Mem.bytes_at psegsAUS m buf bs -> Mem.bytes_at psegsAUS m' buf bs.
  Proof.
    intros D sp tp L RNG RNG' LB LBL LBL' FK X lo B m m' st' d' fc' buf len bs Hpost HKP HW HLN HB.
    destruct Hpost as ((_ & _ & _ & _ & _ & _ & AP & _) & _).
    pose proof HB as (B0 & B1 & _).
    apply (gwdA_bytes_same m m' buf bs HB).
    intros i Hi.
    assert (Hx : buf <= buf + Z.of_nat i < buf + len) by lia.
    destruct (HKP _ Hx) as (HC & HXS).
    refine (proj1 (K_CL _ _ _ m m' (buf + Z.of_nat i) AP _ HC _)).
    - lia.
    - intros [H | H]; [exact (HW _ Hx H) | exact (HXS H)].
  Qed.

  Lemma gwdA_len_map : forall (A B : Type) (f : A -> B) (l : list A), length (map f l) = length l.
  Proof. intros A B f l. induction l as [|x l IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

  Lemma gwdA_firstn_len : forall (A : Type) (n : nat) (l : list A), (n <= length l)%nat -> length (firstn n l) = n.
  Proof.
    intros A n. induction n as [| n IH]; intros l H; [reflexivity |].
    destruct l as [| x l]; cbn [length] in H; [lia |].
    cbn [firstn length]. rewrite IH by lia. reflexivity.
  Qed.

  Lemma gwdA_first_len : forall (n : Z) (l : list Z), 0 <= n -> Z.of_nat (length (zbytesP (GzWrite_m.zfirst n l))) <= n.
  Proof.
    intros n l Hn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes, GzWrite_m.zfirst.
    rewrite gwdA_len_map. pose proof (firstn_le_length (Z.to_nat n) l) as F. lia.
  Qed.

  Lemma gwdA_run_eq : forall {A} (m m' : GH -> SMG A) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m HKK (ZHooksS.gs0 d) = m' HKK (ZHooksS.gs0 d) ->
    implMDA RNG (liftAU m' d) st Q ms -> implMDA RNG (liftAU m d) st Q ms.
  Proof.
    intros A m m' d RNG st Q ms E H.
    rewrite (ZliftSKitP.zliftS_gs0 (ModelA.amallocD RESV) ModelA.afreeD A ZHooksD.G0 m d).
    rewrite (ZliftSKitP.zliftS_gs0 (ModelA.amallocD RESV) ModelA.afreeD A ZHooksD.G0 m' d) in H.
    rewrite E. exact H.
  Qed.

  Lemma gwdA_ret : forall (A : Type) (x : A) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    ExecF.evtF psegsAUS RNG (Q (x, d) st RNG) ms -> implMDA RNG (liftAU (fun _ => ZIface.sret x) d) st Q ms.
  Proof.
    intros A x d RNG st Q ms H.
    exact (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG A ZHooksD.G0 (fun _ => ZIface.sret x) x d st
             Q ms eq_refl H).
  Qed.

  Lemma gwdA_ret_eq : forall (m : GH -> SMG (Z * gzst)) (x : Z * gzst) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m HKK = ZIface.sret x ->
    ExecF.evtF psegsAUS RNG (Q (x, d) st RNG) ms -> implMDA RNG (liftAU m d) st Q ms.
  Proof.
    intros m x d RNG st Q ms E H.
    apply (gwdA_run_eq m (fun _ => ZIface.sret x) d RNG st Q ms);
      [exact (f_equal (fun k0 : SMG (Z * gzst) => k0 (ZHooksS.gs0 d)) E) | exact (gwdA_ret _ x d RNG st Q ms H)].
  Qed.

  Lemma gwdA_impl_evt : forall (A : Type) (RNG : footprint) (c : Monad.M PStateA A) (s : PStateA)
      (Q : A -> PStateA -> footprint -> machine_state -> Prop) (P : machine_state -> Prop) (ms : machine_state),
    ExecF.evtF psegsAUS RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q P ms H K.
    rewrite ZliftSKitA.implMDA_is_implMF.
    eapply ZliftSKitF.implMF_evt; [exact H |].
    intros ms' HP. exact (K ms' HP).
  Qed.

  Lemma gwdA_stk_up : forall (m : mem) (lo sp : Z) (cs : list cell),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m lo (sp - 160) -> rw_cells psegsAUS m (sp - 160) cs ->
    lo <= sp - 160 -> Z.of_nat (cells_size cs) = 160 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m lo sp.
  Proof.
    intros m lo sp cs ST FR LE SZ.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_release psegsAUS m lo (sp - 160) cs ST FR LE) as S.
    rewrite SZ in S. replace (sp - 160 + 160) with sp in S by lia. exact S.
  Qed.

  Lemma gwdA_frame0 : forall (m : mem) (a : Z) (j j2 : list byte)
      (w x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word),
    rw_cells psegsAUS m a (GzWritePfAU.gzwu_frame j w j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m a (GzWritePfAU.gzwu_frame0 (j ++ cbytes (C8 w) ++ j2) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
  Proof.
    intros m a j j2 w x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 H.
    unfold rw_cells, cells_at, GzWritePfAU.gzwu_frame, GzWritePfAU.gzwu_frame0 in *.
    destruct H as ((WF & BY) & WR).
    split; [split |].
    - cbn [cells_wf cell_wf] in WF |- *. destruct WF as (L & _ & JLEN & R).
      split; [rewrite !length_app, (cbytes_length (C8 w) I), L, JLEN; reflexivity | exact R].
    - cbn [cells_bytes] in BY |- *. rewrite <- !app_assoc. exact BY.
    - exact WR.
  Qed.

  Lemma gwdA_frameL0 : forall (m : mem) (a : Z) (j : list byte)
      (w40 w48 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word),
    rw_cells psegsAUS m a (GzWritePf3AU.gzwu_frameL j w40 w48 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m a
      (GzWritePfAU.gzwu_frame0 (j ++ cbytes (C8 w40) ++ cbytes (C8 w48)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
  Proof.
    intros m a j w40 w48 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 H.
    unfold rw_cells, cells_at, GzWritePf3AU.gzwu_frameL, GzWritePfAU.gzwu_frame0 in *.
    destruct H as ((WF & BY) & WR).
    split; [split |].
    - cbn [cells_wf cell_wf] in WF |- *. destruct WF as (L & R).
      split; [rewrite !length_app, (cbytes_length (C8 w40) I), (cbytes_length (C8 w48) I), L; reflexivity
             | exact (proj2 (proj2 R))].
    - cbn [cells_bytes] in BY |- *. rewrite <- !app_assoc. exact BY.
    - exact WR.
  Qed.

  Lemma gwdA_fp_blk : forall (L : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablk3) (m : mem) (a : Z),
    GzLeafStateAU.gzrepA gz_defrep gz_infrep m L p g -> GzStateBlkA.gz_in_heapA L g LBs -> GzStateBlkA.gzfpA L p g a ->
    exists k : ablk3, In k LBs /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof.
    intros L p g LBs m a Hrep (ND & HIN & INJ) HX.
    unfold GzLeafStateAU.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct HX as [HX | (b & k0 & Hb & _ & Hk0 & HR0)].
    - destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk in Hk1. injection Hk1 as <-.
      exists k. split; [exact Hin1 | lia].
    - destruct (HIN b Hb) as (k2 & Hk2 & Hin2). rewrite Hk0 in Hk2. injection Hk2 as <-.
      exists k0. split; [exact Hin2 | exact HR0].
  Qed.

  Lemma gwdA_self_blk : forall (m : mem) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst),
    whandle_cA m d LBL p g ->
    exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
      /\ LibBlkMapA.ab3_addr k <= p /\ p + 248 <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof.
    intros m d LB LBL FK p g (HM0 & Hrep & HH & HWI & HIH).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB LBL HIH) as (ND & HIN & INJ).
    unfold GzLeafStateAU.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
    rewrite Hk in Hk1. injection Hk1 as <-.
    exists k. split; [unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin1 | lia].
  Qed.

  Lemma gwdA_fp_amem : forall (AL : alayout) (RNG : footprint) (s : astateA) (m : mem) (LB LBL : list ablk3)
      (FK : list ablock) (d : DSA) (p : Z) (g : gzst),
    AHEAPS AL RNG s (GzCallAU.gz_blocksA LB LBL FK) m ->
    GzLeafStateAU.gzrepA gz_defrep gz_infrep m (Lof d LBL) p g ->
    GzStateBlkA.gz_in_heapA (Lof d LBL) g (LB ++ LBL) ->
    forall a, GzStateBlkA.gzfpA (Lof d LBL) p g a ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a 1.
  Proof.
    intros AL RNG s m LB LBL FK d p g AH Hrep HIH a HX.
    destruct (gwdA_fp_blk _ p g (LB ++ LBL) m a Hrep HIH HX) as (k & Hin & HR).
    assert (Hin' : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin. }
    destruct (K_AWIN AL RNG s _ m k a 1 AH Hin' ltac:(lia) ltac:(lia) ltac:(lia)) as (AW & _).
    destruct AW as (AM & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in AM |- *. lia.
  Qed.

  Lemma gwdA_bak : forall (sp tp : word) (AL : alayout) (RNG RNG1 : footprint) (LB LBL LBL1 : list ablk3)
      (FK : list ablock) (X : Z -> Prop) (lo B : Z) (m mE : mem) (st1 : PStateA) (d1 : DSA) (fc1 : bv 32) (buf len : Z)
      (TICKS : Z) (ra : word) (st : PStateA) (d : DSA) (fc : bv 32),
    call_preA GZWD TICKS AL RNG m st d LB LBL FK ra sp tp fc lo B -> 0 <= len ->
    cpostA GZWD sp tp AL RNG LB LBL FK X lo m st1 d1 mE LBL1 fc1 B RNG1 ->
    str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len ->
    gwdA_hull buf len ->
    (forall x, buf <= x < buf + len -> ~ X x) ->
    (forall a, X a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a 1) ->
    TrampSysStmt2SAU.buf_asanA m RNG buf len -> TrampSysStmt2SAU.buf_asanA mE RNG1 buf len.
  Proof.
    intros sp tp AL RNG RNG1 LB LBL LBL1 FK X lo B m mE st1 d1 fc1 buf len TICKS ra st d fc Hpre HL0 CPOST HKEPT0 HHULL0
           HWIN0 HAM HBA0.
    assert (D0 : 0 <= GZWD) by (pose proof HDW as HKF; unfold GzWriteDSAU.GZWRITE_FRAME_AU in HKF; lia).
    exact (K_BAK GZWD TICKS AL RNG RNG1 m mE st st1 d d1 LB LBL LBL1 FK ra sp tp fc fc1 lo B X buf len
             Hpre D0 HL0 CPOST HKEPT0 HHULL0 HWIN0 HAM HBA0).
  Qed.

  Lemma gwdA_shadow_band : forall x, 0 <= x < 2 ^ 47 -> SHB <= shadow_of x < HIGHMEM_LO.
  Proof.
    intros x Hx. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    pose proof (Z.div_pos x 8 ltac:(lia) ltac:(lia)) as D0.
    assert (D1 : x / 8 < 2 ^ 44) by (apply Z.div_lt_upper_bound; lia).
    lia.
  Qed.

  Definition gwdA_K (m m' : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst) (a1 a2 : Z) : Prop :=
    (forall a, (p <= a < p + 248 \/ GzStateBlkA.gz_blks_fpA (Lof d LBL) (GzStateBlkA.gz_ownedA g) a) ->
       ~ (a1 <= a < a2) -> m' (Mem.wa a) = m (Mem.wa a))
    /\ (forall a, (p <= a < p + 248 \/ GzStateBlkA.gz_blks_fpA (Lof d LBL) (GzStateBlkA.gz_ownedA g) a) ->
          m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)))
    /\ (forall b k, In b (gz_blks g) -> Lof d LBL b = Some k ->
          m' (Mem.wa (shadow_of (LibBlkMapA.ab3_addr k))) = m (Mem.wa (shadow_of (LibBlkMapA.ab3_addr k)))).

  Lemma gwdA_kfacts : forall (m m' : mem) (d : DSA) (LB LBL : list ablk3) (p : Z) (g : gzst) (W : list (Z * Z))
      (a1 a2 lo spz : Z),
    GzHandleSAU.gz_blkA m p ->
    GzStateBlkA.gz_in_heapA (Lof d LBL) g (LB ++ LBL) ->
    (forall k, In k (LB ++ LBL) ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> lo <= spz - 160 -> spz <= 2 ^ 47 -> HIGHMEM_LO <= spz - 160 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' ->
    (forall x, ~ (a1 <= x < a2) -> ~ (spz - 160 <= x < spz) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W x) ->
    p <= a1 -> a2 <= p + 248 ->
    gwdA_K m m' d LBL p g a1 a2.
  Proof.
    intros m m' d LB LBL p g W a1 a2 lo spz (_ & _ & RV) (_ & HIN & _) HB P0 PB HA LD G3 G4 MU OUT A1 A2.
    assert (SH0 : 0 <= SHB) by (vm_compute; intros HC; discriminate HC).
    assert (INB : forall b k, In b (gz_blks g) -> Lof d LBL b = Some k -> In k (LB ++ LBL)).
    { intros b k Hb Hk. destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-. exact Hin. }
    assert (FPB : forall a, (p <= a < p + 248 \/ GzStateBlkA.gz_blks_fpA (Lof d LBL) (GzStateBlkA.gz_ownedA g) a) ->
                0 <= a < ATOP).
    { intros a [Ha | (b & k & Hb & Hk & Hr)]; [lia |].
      pose proof (INB b k (WriterDirectCellsAU.in_tlA _ _ Hb) Hk) as Hin.
      destruct (HB k Hin) as (K0 & K1 & K2). lia. }
    assert (SHO : forall x, 0 <= x < 2 ^ 47 ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W (shadow_of x) /\ 0 <= shadow_of x < 2 ^ 64).
    { intros x Hx. pose proof (gwdA_shadow_band x Hx) as SB.
      split; [| lia].
      apply OUT.
      - unfold amem_rng in RV. intros HC. destruct RV as [RV | RV]; lia.
      - intros HC. lia. }
    unfold gwdA_K. split; [| split].
    - intros a Ha Hn. pose proof (FPB a Ha) as AR. apply MU. rewrite Mem.wa_unsigned by lia.
      apply OUT; [exact Hn | lia].
    - intros a Ha. pose proof (FPB a Ha) as AR. destruct (SHO a ltac:(lia)) as (O1 & O2).
      apply MU. rewrite Mem.wa_unsigned by exact O2. exact O1.
    - intros b k Hb Hk. pose proof (INB b k Hb Hk) as Hin. destruct (HB k Hin) as (K0 & K1 & K2).
      destruct (SHO (LibBlkMapA.ab3_addr k) ltac:(lia)) as (O1 & O2).
      apply MU. rewrite Mem.wa_unsigned by exact O2. exact O1.
  Qed.

  Lemma gwdA_frame_keep : forall (m m' : mem) (a1 a2 A : Z) (cs : list cell),
    rw_cells psegsAUS m A cs ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(a1, a2)] m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    a2 <= A ->
    rw_cells psegsAUS m' A cs.
  Proof.
    intros m m' a1 a2 A cs C MU WM LE.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(a1, a2)] m m' A cs C MU WM).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; exact LE | exact I].
  Qed.

  Lemma gwdA_store : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (m2 : mem) (g2 : gzst) (W : list (Z * Z)) (a1 a2 : Z) (cs : list cell),
    gwdA_inv ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
    whandle_cA m1 d1 LBL1 p g1 -> DState.d_alloc_n d1 < 2 ^ 31 ->
    GzRdOpsNrLeafPfAU.nrl_geoA 160 (bv_unsigned sp) lo ->
    GzHandleSAU.gz_blkA m1 p -> 0 <= p -> p + 248 <= ATOP -> ATOP <= lo ->
    (forall k, In k (LB ++ LBL1) ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
       /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m1 m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m1 m2 ->
    mem_inv psegsAUS m2 ->
    (W = [(a1, a2)] \/ W = [(bv_unsigned sp - 160, bv_unsigned sp); (a1, a2)]) ->
    p <= a1 -> a1 <= a2 -> a2 <= p + 248 ->
    rw_cells psegsAUS m2 (bv_unsigned sp - 160) cs -> Z.of_nat (cells_size cs) = 160 ->
    gz_self g2 = gz_self g1 ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
    gwdA_inv ra sp tp fc m AL RNG st d LB LBL FK p g lo B m2 RNG1 st1 d1 LBL1 g2 fc1
    /\ gwdA_K m1 m2 d1 LBL1 p g1 a1 a2.
  Proof.
    intros ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 m2 g2 W a1 a2 cs
           HI HWc AN GEO BLK P0 PB HA HB MU WM MI2 SH A1 A12 A2 FR2 CSZ SELF2 NEW2.
    pose proof GEO as (G1 & G2 & G3 & G4 & G5).
    pose proof HI as (_ & _ & _ & ST1 & _).
    pose proof HWc as (_ & _ & _ & _ & HIH1).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g1 LB LBL1 HIH1) as HIH12.
    destruct (gwdA_self_blk m1 d1 LB LBL1 FK p g1 HWc) as (k & Hkin & Hk1 & Hk2).
    assert (OUT : forall x, ~ (a1 <= x < a2) -> ~ (bv_unsigned sp - 160 <= x < bv_unsigned sp) ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W x).
    { intros x H1 H2. destruct SH as [E | E]; rewrite E;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside];
        [split; [exact H1 | exact I] | split; [exact H2 | split; [exact H1 | exact I]]]. }
    assert (DJ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from W lo (bv_unsigned sp - 160 - lo)).
    { destruct SH as [E | E]; rewrite E;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from];
        [split; [right; lia | exact I] | split; [left; lia | split; [right; lia | exact I]]]. }
    assert (HEAP : (exists k0 : ablk3, In (GzCallAU.to_ablockS k0) (GzCallAU.gz_blocksA LB LBL1 FK)
                      /\ LibBlkMapA.ab3_addr k0 <= fst (a1, a2)
                      /\ snd (a1, a2) <= LibBlkMapA.ab3_addr k0 + LibBlkMapA.ab3_size k0)
                   /\ (forall a, fst (a1, a2) <= a < snd (a1, a2) -> GzStateBlkA.gzfpA (Lof d1 LBL1) p g1 a)).
    { cbn [fst snd]. split; [exists k; split; [exact Hkin | lia] |]. intros a Ha. left. lia. }
    assert (WFX : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL1 FK) (bv_unsigned sp - 160) (bv_unsigned sp)
                    (GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) W).
    { unfold GzDpostSeqAU.gz_wfx_okA. destruct SH as [E | E]; rewrite E.
      - apply Forall_cons; [right; exact HEAP | apply Forall_nil].
      - apply Forall_cons; [left; cbn [fst snd]; lia |].
        apply Forall_cons; [right; exact HEAP | apply Forall_nil]. }
    assert (ST2 : stk psegsAUS m2 lo (bv_unsigned sp - 160))
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAUS W m1 m2 lo
                  (bv_unsigned sp - 160) ST1 MU WM DJ).
    assert (STK2 : stk psegsAUS m2 lo (bv_unsigned sp))
      by (apply (gwdA_stk_up m2 lo (bv_unsigned sp) cs ST2 FR2 ltac:(lia)); exact CSZ).
    split.
    - exact (gwdA_storeI ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 m2 g2
               (bv_unsigned sp - 160) W HI GEO AN HWc ltac:(lia) MU WM WFX MI2 STK2 SELF2 NEW2).
    - exact (gwdA_kfacts m1 m2 d1 LB LBL1 p g1 W a1 a2 lo (bv_unsigned sp) BLK HIH12 HB P0 PB HA ltac:(lia) G3 G4
               MU OUT A1 A2).
  Qed.

  Section DirRun.
    Variables (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (AL : alayout)
              (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
              (buf len : Z) (src : list Z) (lo B : Z).

    #[local] Abbreviation Q :=
      (w_postA GZWD whandleA ra sp gp TPW s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d).
    #[local] Abbreviation INV := (gwdA_inv ra sp TPW fc m AL RNG st d LB LBL FK p g lo B).
    #[local] Abbreviation FRE jj j2 :=
      (GzWritePfAU.gzwu_frame jj (wz (shadow_of p + 5)) j2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
    #[local] Abbreviation FRL jj ww :=
      (GzWritePf3AU.gzwu_frameL jj ww (wz (p + 136)) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

    Hypothesis HL : 0 < len < 2 ^ 31.
    Hypothesis HB0 : 0 < buf.
    Hypothesis HLS : len <= Z.of_nat (length src).
    Hypothesis HSRC : Forall (fun b => 0 <= b < 256) src.
    Hypothesis HBY : Mem.bytes_at psegsAUS m buf (zbytesP (GzWrite_m.zfirst len src)).
    Hypothesis HKEPT : str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp TPW buf len.
    Hypothesis HWIN : forall x, buf <= x < buf + len -> ~ GzStateBlkA.gzfpA (Lof d LBL) p g x.
    Hypothesis HHULL : gwdA_hull buf len.
    Hypothesis HBA : TrampSysStmt2SAU.buf_asanA m RNG buf len.
    Hypothesis HREG : buf+len <= Layout.al_fake AL \/ Layout.al_fake AL + Fake.FAKESZ <= buf.

    Lemma gwdA_ctx : forall (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst)
        (fc1 : bv 32),
      INV m1 RNG1 st1 d1 LBL1 g1 fc1 -> whandle_cA m1 d1 LBL1 p g1 -> DState.d_alloc_n d1 < 2 ^ 31 ->
      mem_inv psegsAUS m1 /\ stk psegsAUS m1 lo (bv_unsigned sp)
      /\ GzRdOpsNrLeafPfAU.nrl_geoA 160 (bv_unsigned sp) lo
      /\ ExecF.rng RNG1 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
      /\ ExecF.rng RNG1 (bv_unsigned sp - 160) 160
      /\ (p + 248 <= bv_unsigned sp - 160 \/ bv_unsigned sp <= p)
      /\ GzHandleSAU.gz_fpA RNG1 p /\ GzHandleSAU.gz_blkA m1 p
      /\ 0 < p /\ p + 248 <= ATOP /\ ATOP <= lo /\ lo <= bv_unsigned sp - GZWD
      /\ (forall k, In k (LB ++ LBL1) ->
            0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
            /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)
      /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)).
    Proof.
      intros m1 RNG1 st1 d1 LBL1 g1 fc1 HI HWc AN.
      pose proof HI as (Hpre & _).
      pose proof Hpre as [_ (_ & _ & RAE & _)].
      destruct (gwdA_spre ra sp TPW fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 0 ra HI RAE
                  ltac:(lia)) as (Hp1 & _).
      pose proof HWc as (HM1 & Hrep1 & HH1 & HWI1 & HIH1).
      pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g1 LB LBL1 HIH1) as HIH12.
      assert (P0 : 0 < p)
        by (eapply GzWriteIdlePfAU.gzwi_handle_posA; first [exact Hp1 | exact Hrep1 | exact HIH12 | eassumption]).
      pose proof HDW as HKF. unfold GzWriteDSAU.GZWRITE_FRAME_AU in HKF.
      destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                  rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                  GZWD 0 160 AL RNG1 m1 st1 d1 LB LBL1 FK ra sp TPW fc1 lo B p g1
                  ltac:(lia) Hp1 Hrep1 HIH12)
        as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
      unfold GzRdOpsNrLeafPfAU.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
      destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m1 _ p g1 Hrep1) as (_ & _ & BLK & _).
      assert (SW : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))).
      { pose proof Hp1 as [(_ & _ & _ & _ & _ & SP6 & _) _].
        destruct (L1 _ _ _ _ _ _ SP6) as (SC & _ & _). exact (H_SYSWF _ _ SC). }
      split; [exact MI |]. split; [exact ST |]. split; [exact GEO |]. split; [exact RIMG |]. split; [exact RSTK |].
      split; [exact APART |]. split; [exact FB |]. split; [exact BLK |]. split; [exact P0 |]. split; [exact HPB |].
      split; [exact HA |]. split; [exact LD |]. split; [exact HB | exact SW].
    Qed.

    Lemma gwdA_exit : forall (r : Z) (mF : mem) (RNGF : footprint) (stF : PStateA) (dF : DSA) (LBLF : list ablk3)
        (gF : gzst) (fcF : bv 32) (j : list byte)
        (x1 t0 t1 t2 y8 y9 y27 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 t3 t4 t5 t6 : word)
        (FF : bvmap 5 word),
      INV mF RNGF stF dF LBLF gF fcF -> whandleA mF dF LBLF p gF -> DState.d_alloc_n dF < 2 ^ 31 ->
      rw_cells psegsAUS mF (bv_unsigned sp - 160)
        (GzWritePfAU.gzwu_frame0 j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
      ExecF.evtF psegsAUS RNGF (Q ((r, gF), dF) stF RNGF)
        (GzWritePfAU.gzwu_any x1 (bv_unsigned sp) gp TPW t0 t1 t2 y8 y9 (wz r) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21
           y22 y23 y24 y25 y26 y27 t3 t4 t5 t6 FF GzWritePfAU.GZWU_1100 fcF mF).
    Proof.
      intros r mF RNGF stF dF LBLF gF fcF j x1 t0 t1 t2 y8 y9 y27 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23
             y24 y25 y26 t3 t4 t5 t6 FF HI HW AN FR0.
      destruct (gwdA_ctx mF RNGF stF dF LBLF gF fcF HI (gwdA_wc mF dF LBLF p gF HW) AN)
        as (MI & STs & GEO & RIMG & RSTK & APART & FB & BLK & P0 & PB & HA & LD & HB & SW).
      pose proof GEO as (G1 & G2 & G3 & G4 & G5).
      pose proof HI as (_ & _ & _ & ST1 & CP1 & BK1 & LK1 & _).
      eapply (GzWritePfAU.gzwu_epiAU RNGF _ (bv_unsigned sp) lo mF FF fcF j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact RIMG | exact RSTK | exact MI | exact ST1 | exact G1 | exact G3 | exact FR0 |].
      intros _. apply ExecF.evtF_done.
      unfold GzWriteSAU.gz_w_postAU. cbv beta iota.
      exists t0, t1, t2, y11, y12, y13, y14, y15, y16, y17, t3, t4, t5, t6, FF, fcF, mF, LBLF.
      rewrite Z_to_bv_bv_unsigned.
      split; [reflexivity |]. split; [exact CP1 |]. split; [exact BK1 |]. split; [exact LK1 |]. exact HW.
    Qed.

    Lemma gwdA_buf : forall (mc : mem) (RNGc : footprint) (stc : PStateA) (dc : DSA) (LBLc : list ablk3) (gc : gzst)
        (fcc : bv 32),
      INV mc RNGc stc dc LBLc gc fcc -> whandle_cA mc dc LBLc p gc -> DState.d_alloc_n dc < 2 ^ 31 ->
      Mem.bytes_at psegsAUS mc buf (zbytesP (GzWrite_m.zfirst len src))
      /\ str_keptA (GzCallAU.gz_blocksA LB LBLc FK) (Z_to_bv 64 (bv_unsigned sp - 160)) TPW buf len
      /\ TrampSysStmt2SAU.buf_asanA mc RNGc buf len
      /\ (forall x, buf <= x < buf + len -> ~ GzStateBlkA.gzfpA (Lof dc LBLc) p gc x).
    Proof.
      intros mc RNGc stc dc LBLc gc fcc HI HWc AN.
      destruct (gwdA_ctx mc RNGc stc dc LBLc gc fcc HI HWc AN)
        as (MI & STs & GEO & RIMG & RSTK & APART & FB & BLK & P0 & PB & HA & LD & HB & SW).
      pose proof GEO as (G1 & G2 & G3 & G4 & G5).
      pose proof HI as (Hpre & PIN & MI1 & ST1 & CP1 & BK1 & LK1 & PIN1 & AN1 & HWH & DS1 & DC1 & SELF1 & NEW1).
      pose proof Hpre as [(AH0 & LR0 & ND0 & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & XIDS & _)].
      pose proof CP1 as ((_ & _ & _ & _ & AH1 & LR1 & _ & _ & _ & _ & KP1 & _) & _ & ND1 & _).
      pose proof HWH as (HM0 & Hrep0 & HH0 & HWI0 & HIH0).
      pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB LBL HIH0) as HIH02.
      assert (SPKV : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160)) = bv_unsigned sp - 160)
        by (apply unsigned_lit; lia).
      assert (WINc : forall x, buf <= x < buf + len -> ~ GzStateBlkA.gzfpA (Lof dc LBLc) p gc x).
      { intros x Hx Hfp.
        destruct (GzPostFoldAU.gz_win_premiseA AHEAPS aclientS K_FPK K_FRESH K_FKA L3 _ _ _ _ _ _ d dc LB LBL LBLc FK
                    m mc p g gc (GzStateBlkA.gzfpA (Lof d LBL) p g) (GzStateBlkA.gzfpA (Lof d LBL) p g)
                    (bv_unsigned sp) AH0 AH1 LR0 ND0 LR1 ND1 KP1 BK1 XIDS SELF1 NEW1
                    (fun x0 H => H) (fun x0 H => H) ltac:(lia) x Hfp) as [HX | HN].
        - exact (HWIN x Hx HX).
        - exact (HN (proj1 (HKEPT x Hx))). }
      split.
      { exact (gwdA_post_bytes GZWD sp TPW AL RNG RNGc LB LBL LBLc FK _ lo B m mc stc dc fcc buf len _ CP1 HKEPT
                 HWIN (gwdA_first_len len src ltac:(lia)) HBY). }
      split.
      { intros x Hx. destruct (HKEPT x Hx) as (HC & HXS). split; [| exact HXS].
        rewrite SPKV. apply (K_CDN _ (bv_unsigned sp) (bv_unsigned sp - 160) x ltac:(lia)).
        apply (K_CRL LB LBL LBLc FK (bv_unsigned sp) x HC).
        intros k Hk Hr. destruct (KP1 k Hk) as [H | H]; [exact H | exfalso; exact (HWIN x Hx (H x Hr))]. }
      split; [| exact WINc].
      exact (gwdA_bak sp TPW AL RNG RNGc LB LBL LBLc FK _ lo B m mc stc dc fcc buf len _ _ _ _ _ Hpre ltac:(lia) CP1
               HKEPT HHULL HWIN (gwdA_fp_amem AL RNG _ m LB LBL FK d p g AH0 Hrep0 HIH02) HBA).
    Qed.

    Lemma gwdA_call :
      forall (mc : mem) (RNGc : footprint) (stc : PStateA) (dc : DSA) (LBLc : list ablk3) (gc : gzst) (fcc : bv 32)
             (ext : list Z) (k : Z * gzst * list Z -> GH -> SMG (Z * gzst))
             (R1 : Z * gzst * list Z -> list N -> Prop) (retpc : Z) (cs : list cell)
             (t0 t1 t2 y8 y9 a2 a3 a4 a5 a6 a7 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6 : word)
             (Fc : bvmap 5 word),
        INV mc RNGc stc dc LBLc gc fcc ->
        whandle_cA mc dc LBLc p gc ->
        GzipDriverInputAU.origin glob_shzS aclientS AL gc ->
        DState.d_alloc_n dc + GzWriteSAU.GZCOMP_TICKS_AU < 2 ^ 31 ->
        0 <= retpc < 2 ^ 64 -> retpc mod 2 = 0 ->
        (forall a, gz_next_in gc = GpAt a -> 0 < gz_avail_in gc ->
           0 < a /\ gz_avail_in gc < 2 ^ 31
           /\ Mem.bytes_at psegsAUS mc a (zbytesP (GzWrite_m.zfirst (gz_avail_in gc) ext)) /\ GzWrite_m.byte_list ext
           /\ gz_avail_in gc <= Z.of_nat (length ext)
           /\ str_keptA (GzCallAU.gz_blocksA LB LBLc FK) (Z_to_bv 64 (bv_unsigned sp - 160)) TPW a (gz_avail_in gc)
           /\ TrampSysStmt2SAU.buf_asanA mc RNGc a (gz_avail_in gc)
           /\ (forall x, a <= x < a + gz_avail_in gc -> ~ GzStateBlkA.gzfpA (Lof dc LBLc) p gc x)) ->
        ((forall a, gz_next_in gc <> GpAt a) \/ gz_avail_in gc = 0 -> ext = []) ->
        gz_size gc <> 0 ->
        GzRunFacts.gz_runLd GzCompRunPf.ntk 1 ZHooksD.G0
          (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc ext GzWrite_m.ZW_NO_FLUSH)
          (gz_blks gc) R1 ->
        (forall x kept, R1 x kept ->
           GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => k x hk) (gz_blks (snd (fst x))) (fun _ _ => True)) ->
        (forall x, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => k x hk)) ->
        (forall x kept, R1 x kept -> Permutation (gz_blks (snd (fst x))) kept /\ gz_self (snd (fst x)) = gz_self gc) ->
        rw_cells psegsAUS mc (bv_unsigned sp - 160) cs -> Z.of_nat (cells_size cs) = 160 ->
        (forall (r : Z) (g2 : gzst) (e2 : list Z) (kept : list N) (m2 : mem) (RNG2 : footprint) (st2 : PStateA)
                (d2 : DSA) (LBL2 : list ablk3) (fc2 : bv 32) (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word)
                (F2 : bvmap 5 word),
           INV m2 RNG2 st2 d2 LBL2 g2 fc2 ->
           whandle_cA m2 d2 LBL2 p g2 ->
           (whandleA mc dc LBLc p gc -> whandleA m2 d2 LBL2 p g2) ->
           R1 (r, g2, e2) kept ->
           DState.d_alloc_n dc <= DState.d_alloc_n d2 <= DState.d_alloc_n dc + GzCompRunPf.ntk (r, g2, e2) ->
           rw_cells psegsAUS m2 (bv_unsigned sp - 160) cs ->
           implMDA RNG2 (liftAU (fun hk => k (r, g2, e2) hk) d2) st2 Q
             (GzWritePfAU.gzwu_any (wz retpc) (bv_unsigned sp) gp TPW u0 u1 u2 y8 y9 (wz r) ua1 ua2 ua3 ua4 ua5 ua6 ua7
                y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 u3 u4 u5 u6 F2 retpc fc2 m2)) ->
        implMDA RNGc
          (liftAU (fun hk => ZIface.sbind
                              (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc ext
                                 GzWrite_m.ZW_NO_FLUSH)
                              (fun x => k x hk)) dc) stc Q
          (GzWritePfAU.gzwu_any (wz retpc) (bv_unsigned sp) gp TPW t0 t1 t2 y8 y9 (wz p) (wz 0) a2 a3 a4 a5 a6 a7
             y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6 Fc AddrAUS.f_gz_comp fcc mc).
    Proof.
      intros mc RNGc stc dc LBLc gc fcc ext k R1 retpc cs t0 t1 t2 y8 y9 a2 a3 a4 a5 a6 a7 y18 y19 y20 y21 y22 y23 y24
             y25 y26 y27 t3 t4 t5 t6 Fc HI HWc origin AN RA0 RA2 HGP HEXT NZ RUN KRUN KLFR KSELF FR CSZ K.
      assert (AN8 : DState.d_alloc_n dc + 8 < 2 ^ 31) by exact AN.
      destruct (gwdA_ctx mc RNGc stc dc LBLc gc fcc HI HWc ltac:(lia))
        as (MIc & STs & GEO & RIMG & RSTK & APART & FB & BLK & P0 & PB & HA & LD & HB & SW).
      pose proof GEO as (G1 & G2 & G3 & G4 & G5).
      pose proof HI as (Hpre & PIN & MI1 & ST1 & CP1 & BK1 & LK1 & PIN1 & AN1 & HWH & DS1 & DC1 & SELF1 & NEW1).
      pose proof Hpre as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & XIDS & _)].
      pose proof CP1 as (_ & _ & NDc & _).
      assert (SPKV : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160)) = bv_unsigned sp - 160)
        by (apply unsigned_lit; lia).
      assert (RAEV : bv_unsigned (Z_to_bv 64 retpc) mod 2 = 0) by (rewrite unsigned_lit by exact RA0; exact RA2).
      assert (PV : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
      assert (DCD : GZCD <= GZWD - 160)
        by (unfold GzWriteSAU.GZWRITE_DEPTH_AU, GzWriteDSAU.GZWRITE_FRAME_AU; lia).
      assert (SPC8 : (bv_unsigned sp - 160 - GZCD) mod 8 = 0) by (clear - G2 HCD8; Z.div_mod_to_equations; lia).

      destruct (gwdA_pre ra sp TPW fc m AL RNG st d LB LBL FK p g lo B mc RNGc stc dc LBLc gc fcc GZCD
                  GzWriteSAU.GZCOMP_TICKS_AU (Z_to_bv 64 retpc) HI ltac:(lia) HCDP DCD RAEV AN) as (PREc & PINc).
      destruct (gwdA_pre ra sp TPW fc m AL RNG st d LB LBL FK p g lo B mc RNGc stc dc LBLc gc fcc (GZWD - 160)
                  GzWriteSAU.GZCOMP_TICKS_AU (Z_to_bv 64 retpc) HI ltac:(lia) HDK (Z.le_refl _) RAEV AN) as (PREk & _).
      pose proof PREc as [_ (_ & _ & _ & _ & _ & _ & _ & XANc & _)].

      pose proof (HCOMP (Z_to_bv 64 retpc) (Z_to_bv 64 (bv_unsigned sp - 160)) gp TPW t0 t1 t2 y8 y9 (Z_to_bv 64 p)
                    (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6 Fc fcc mc
                    AL RNGc stc dc LB LBLc FK p gc GzWrite_m.ZW_NO_FLUSH ext lo B
                    PV eq_refl ltac:(cbv; split; discriminate) HWc HGP HEXT (fun E => False_ind _ (NZ E)) origin PINc PREc)
        as HGc.
      unfold GzWriteSAU.gz_comp_zAU in HGc.
      destruct (HM.wh_runLd_at GzCompRunPf.ntk 1
                  (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc ext
                               GzWrite_m.ZW_NO_FLUSH)
                  (gz_blks gc) R1 dc RUN SW)
        as (rz & gh2 & es & ERUN & ELOG & _ & _ & EVOK & ETK & ENT & _ & HR).
      pose proof (ZliftDexitA.zliftS_dexitA (ModelA.amallocD RESV) ModelA.afreeD RNGc (Z * gzst * list Z) ZHooksD.G0
                    (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc ext
                                 GzWrite_m.ZW_NO_FLUSH)
                    dc rz gh2 stc _ _ ERUN HGc) as HGc1.
      pose proof (ZliftTblA.zliftS_tblA (ModelA.amallocD RESV) ModelA.afreeD RNGc (Z * gzst * list Z) ZHooksD.G0
                    (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc ext
                                 GzWrite_m.ZW_NO_FLUSH)
                    dc rz gh2 stc _ _ ERUN HGc1) as HGc2.
      unfold GzWritePfAU.gzwu_any.
      eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD RESV) ModelA.afreeD RNGc (Z * gzst * list Z) (Z * gzst) ZHooksD.G0
                (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc ext
                             GzWrite_m.ZW_NO_FLUSH)
                (fun x hk => k x hk)
                dc 1 1 1 1 (gz_blks gc) R1 (fun x => gz_blks (snd (fst x))) (fun _ _ _ => True)).
      { exact SW. }
      { exact (GzRunFacts.gz_runL_of_runLd GzCompRunPf.ntk 1 1 ZHooksD.G0 _ (gz_blks gc) R1 GzCompRunPf.ntk_le1 RUN). }
      { intros x kept HRx. exact (KRUN x kept HRx). }
      { intros x. exact (KLFR x). }
      { exact HGc2. }
      intros rg0 d2 st2 RNG2 ms2 ((HQ2 & EA & DS2 & DC2 & DA2) & TBL). cbn [fst snd] in EA, DS2, DC2, DA2, TBL.
      subst rg0.
      destruct rz as [[r2 g2] e2].
      unfold GzWriteSAU.gz_c_post_cAU, GzWriteSAU.gz_w_postAU in HQ2. cbv beta iota in HQ2.
      destruct HQ2 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & LBL2
                       & -> & CPz & BKz & LKz & HWc2 & BUFK & STR & AVL2 & NIN & IBK).
      assert (NT : Z.of_nat (GzRunS.gz_ntick es) <= GzCompRunPf.ntk (r2, g2, e2)) by exact ENT.
      pose proof (GzCompRunPf.ntk_le1 (r2, g2, e2)) as NT1.
      assert (TK2 : DState.d_alloc_n d2 = DState.d_alloc_n dc + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite DA2, ETK. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; lia. }

      assert (CPk : cpostA (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) TPW AL RNGc LB LBLc FK
                      (GzStateBlkA.gzfpA (Lof dc LBLc) p gc) lo mc st2 d2 m2 LBL2 fc2 B RNG2)
        by exact (gwdA_depth GZCD sp AL RNGc RNG2 LB LBLc LBL2 FK lo B mc m2 stc st2 dc d2 fcc fc2 p gc
                    GzWriteSAU.GZCOMP_TICKS_AU (Z_to_bv 64 retpc) GEO LD PREk HWc HCDP DCD SPC8 CPz).
      pose proof CPk as ((_ & MI2 & ST2 & _) & _).
      rewrite SPKV in ST2.
      assert (FR2 : rw_cells psegsAUS m2 (bv_unsigned sp - 160) cs)
        by exact (gwdA_frame ra sp TPW fc m AL RNG st d LB LBL FK p g lo B mc RNGc stc dc LBLc gc fcc (GZWD - 160)
                    m2 RNG2 st2 d2 LBL2 fc2 cs HI GEO HWc CPk FR ltac:(lia)).
      assert (STK2 : stk psegsAUS m2 lo (bv_unsigned sp))
        by (apply (gwdA_stk_up m2 lo (bv_unsigned sp) cs ST2 FR2 ltac:(lia)); exact CSZ).
      assert (STF : stk psegsAUS m2 (bv_unsigned sp - 160) (bv_unsigned sp))
        by exact (proj2 (stk_split psegsAUS m2 lo (bv_unsigned sp - 160) (bv_unsigned sp) STK2 ltac:(lia))).

      destruct (KSELF (r2, g2, e2) _ HR) as (PERM2 & SELF2). cbn [fst snd] in PERM2, SELF2.
      assert (NEW2 : forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n dc <= Z.of_N b).
      { intros b Hb.
        exact (GzZeroModelL.kept_fresh es (DState.d_alloc_n dc) (gz_blks gc) b XANc ltac:(lia) EVOK
                 (Permutation_in _ PERM2 Hb)). }
      assert (MID : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                 ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
                 ZHooksD.blk_lookup x (DState.d_blocks dc) = Some e).
      { apply (GzKeepTransAU.gz_mid_lookupA d dc d2 (ZHooksS.gs_log gh2) (DState.d_alloc_n d) (DState.d_alloc_n dc)
                 (DState.d_alloc_n dc + 1) XIDS AN1 NDc TBL).
        intros x req Hx. rewrite ELOG in Hx. apply (proj2 (in_rev es _)) in Hx.
        pose proof (WriterDirectModelAU.gwdA_za_granted es x req Hx) as HG0.
        pose proof (GzZeroModelL.granted_ge es (DState.d_alloc_n dc) [] (gz_blks gc) x XANc ltac:(lia) EVOK HG0)
          as GE.
        pose proof (WriterDirectModelAU.gwdA_granted_lt es (DState.d_alloc_n dc) (gz_blks gc) [] x EVOK XANc
                      ltac:(lia) HG0) as GL.
        lia. }
      assert (INV2 : INV m2 RNG2 st2 d2 LBL2 g2 fc2)
        by exact (gwdA_callI ra sp TPW fc m AL RNG st d LB LBL FK p g lo B mc RNGc stc dc LBLc gc fcc m2 RNG2 st2 d2
                    LBL2 g2 fc2 HI GEO HWc ltac:(lia) CPk BKz LKz MID STF DS2 DC2 ltac:(lia) SELF2 NEW2).
      rewrite (ret_pc_even _ RA0 RA2).
      exact (K r2 g2 e2 _ m2 RNG2 st2 d2 LBL2 fc2 u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F2 INV2 HWc2 STR HR
               ltac:(lia) FR2).
    Qed.

    Lemma gwdA_back :
      forall (gb : gzst) (r : Z) (g4 : gzst) (e4 : list Z) (kept : list N)
             (m3 : mem) (RNG3 : footprint) (st3 : PStateA) (d3 : DSA) (LBL3 : list ablk3) (fc3 : bv 32)
             (j : list byte) (w40 : word)
             (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word) (F3 : bvmap 5 word),
        INV m3 RNG3 st3 d3 LBL3 g4 fc3 ->
        whandle_cA m3 d3 LBL3 p g4 ->
        GzCompRunCDr.dre_d gb src (gz_blks gb) (r, g4, e4) kept ->
        gz_avail_in gb = len -> gz_size gb <> 0 ->
        gz_pos gb + gz_skip gb + len <= GZMAXS ->
        DState.d_alloc_n d3 < 2 ^ 31 ->
        rw_cells psegsAUS m3 (bv_unsigned sp - 160) (FRL j w40) ->
        implMDA RNG3 (liftAU (fun hk => WriterDirectModelAU.wdk (Z.to_nat len) len len len (r, g4, e4) hk) d3) st3 Q
          (GzWritePfAU.gzwu_any (wz GzWritePf3AU.GZWU_796) (bv_unsigned sp) gp TPW u0 u1 u2 (wz (shadow_of p + 18)) (wz p)
             (wz r) ua1 ua2 ua3 ua4 ua5 ua6 ua7 (wz (shadow_of p + 17)) (wz (p + 144)) (wz (p + 16)) (wz len) (wz SHB)
             (wz (-1)) (wz (2 ^ 32 - 1)) (wz (shadow_of p + 2)) (wz len) (wz len) u3 u4 u5 u6 F3 GzWritePf3AU.GZWU_796
             fc3 m3).
    Proof.
      intros gb r g4 e4 kept m3 RNG3 st3 d3 LBL3 fc3 j w40 u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F3
             HI3 HWc3 HDRE EAV NZb POS AN3 FR3.
      destruct HDRE as ((DW4 & PERM & CR & EXT & RR) & DR & _).
      cbn [fst snd] in DW4, PERM, CR, EXT, RR, DR.
      destruct CR as (ESELF & ESZ & _ & _ & ESK & _ & AV & _ & _ & EPOS & _).
      rewrite EAV in AV.
      assert (NZ4 : gz_size g4 <> 0) by (rewrite ESZ; exact NZb).
      destruct (gwdA_ctx m3 RNG3 st3 d3 LBL3 g4 fc3 HI3 HWc3 AN3)
        as (MI3 & STs3 & GEO & RIMG & RSTK & APART & FB & BLK3 & P0 & PB & HA & LD & HB3 & SW3).
      pose proof GEO as (G1 & G2 & G3 & G4 & G5).
      destruct (WriterDirectCellsAU.gwc_cells_rd gz_defrep gz_infrep m3 d3 LBL3 p g4 HWc3)
        as (PBB & C16 & _ & _ & _ & C144 & _).
      set (g5 := gz_set_pos (SysState.s64 (gz_pos g4 + (len - gz_avail_in g4))) g4).

      assert (STEP : forall m4 : mem,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p + 16, p + 24)] m3 m4 ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m3 m4 -> mem_inv psegsAUS m4 ->
                rw_cells psegsAUS m4 (p + 16) [C8 (wz (gz_pos g4 + (len - gz_avail_in g4)))] ->
                INV m4 RNG3 st3 d3 LBL3 g5 fc3 /\ whandle_cA m4 d3 LBL3 p g5
                /\ rw_cells psegsAUS m4 (bv_unsigned sp - 160) (FRL j w40)).
      { intros m4 MU4 WM4 MI4 C16'.
        assert (FR4 : rw_cells psegsAUS m4 (bv_unsigned sp - 160) (FRL j w40))
          by exact (gwdA_frame_keep m3 m4 (p + 16) (p + 24) (bv_unsigned sp - 160) _ FR3 MU4 WM4 ltac:(lia)).
        destruct (gwdA_store ra sp TPW fc m AL RNG st d LB LBL FK p g lo B m3 RNG3 st3 d3 LBL3 g4 fc3 m4 g5
                    [(p + 16, p + 24)] (p + 16) (p + 24) (FRL j w40) HI3 HWc3 AN3 GEO BLK3 ltac:(lia) PB HA HB3
                    MU4 WM4 MI4 (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia) FR4 eq_refl eq_refl
                    (fun b Hb => or_introl Hb)) as (INV4 & K1 & K2 & K3).
        split; [exact INV4 |]. split; [| exact FR4].
        exact (WriterDirectCellsAU.gwd_set_pos gz_defrep gz_infrep m3 m4 d3 LBL3 p g4 (len - gz_avail_in g4) FDH FIH
                 HWc3 ltac:(lia) ltac:(lia) K1 WM4 K2 K3 C16'). }
      destruct (WriterDirectCellsAU.gwc_bounds gz_defrep gz_infrep m3 d3 LBL3 p g4 HWc3) as (_ & _ & SK4 & PO4 & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_OFF_MAX in POS.
      destruct RR as [(R0 & _) | (R1' & _)]; subst r.
      -
        pose proof (DR eq_refl) as A40.
        apply (gwdA_ret_eq (fun hk => WriterDirectModelAU.wdk (Z.to_nat len) len len len (0, g4, e4) hk)
                 (len, gz_set_next_in (GpBuf 0) g5) d3 RNG3 st3 Q _).
        { exact (WriterDirectModelAU.gwdA_wdk_done_eq (Z.to_nat len) len len len 0 g4 e4 HKK ltac:(discriminate)
                   ltac:(lia)). }
        eapply (GzWritePf3AU.gzwu_p796AU RNG3 _ p 0 len (gz_avail_in g4) (gz_pos g4) len (bv_unsigned sp) m3 F3 fc3);
          [exact RIMG | exact MI3 | exact P0 | exact BLK3 | exact FB | exact C144 | lia | lia | lia | exact C16 | lia | lia
          | left; reflexivity |].
        intros m4 MU4 WM4 MI4 BLK4 C144' C16'.
        destruct (STEP m4 MU4 WM4 MI4 C16') as (INV4 & HWc4 & FR4).
        split; [intros HC; discriminate HC |]. split; [intros _ HNE; exfalso; lia |].
        intros _ _ y11 y12 y13 y14.
        destruct (WriterDirectCellsAU.gwc_cells_rd gz_defrep gz_infrep m4 d3 LBL3 p g5 HWc4)
          as (_ & _ & _ & _ & _ & _ & (w136 & C136) & (ia & C48 & INA)).
        destruct (gwdA_ctx m4 RNG3 st3 d3 LBL3 g5 fc3 INV4 HWc4 AN3)
          as (MI4' & STs4 & GEO4 & RIMG4 & RSTK4 & APART4 & FB4 & BLK4' & P04 & PB4 & HA4 & LD4 & HB4 & SW4).
        assert (C112 : rw_cells psegsAUS m4 (bv_unsigned sp - 160 + 48) [C8 (wz (p + 136))])
          by exact (GzqRepCellsP.rw_cells_slice psegsAUS m4 (bv_unsigned sp - 160) _ 2 1 FR4).
        replace (bv_unsigned sp - 160 + 48) with (bv_unsigned sp - 112) in C112 by lia.
        eapply (GzWritePf3AU.gzwu_p1056AU RNG3 _ p ia (bv_unsigned sp) m4 F3 fc3 w136);
          [exact RIMG4 | apply (ExecF.rng_sub RNG3 _ _ (bv_unsigned sp - 112) 8 RSTK4); lia | exact MI4 | exact P0
          | exact BLK4 | exact FB4 | exact APART4 | exact C112 | exact C48 | exact C136 |].
        intros m5 y11' MU5 WM5 MI5 BLK5 C48' C136'.
        assert (FR5 : rw_cells psegsAUS m5 (bv_unsigned sp - 160) (FRL j w40))
          by exact (gwdA_frame_keep m4 m5 (p + 136) (p + 144) (bv_unsigned sp - 160) _ FR4 MU5 WM5 ltac:(lia)).
        destruct (gwdA_store ra sp TPW fc m AL RNG st d LB LBL FK p g lo B m4 RNG3 st3 d3 LBL3 g5 fc3 m5
                    (gz_set_next_in (GpBuf 0) g5) [(p + 136, p + 144)] (p + 136) (p + 144) (FRL j w40) INV4 HWc4 AN3
                    GEO4 BLK4' ltac:(lia) PB HA HB4 MU5 WM5 MI5 (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia)
                    FR5 eq_refl eq_refl (fun b Hb => or_introl Hb)) as (INV5 & K1 & K2 & K3).
        assert (HW5 : whandleA m5 d3 LBL3 p (gz_set_next_in (GpBuf 0) g5))
          by exact (WriterDirectCellsAU.gwd_exit_ok gz_defrep gz_infrep m4 m5 d3 LBL3 p g5 ia FDH FIH HWc4 NZ4 A40
                      (INA NZ4) K1 WM5 K2 K3 C136').
        eapply gwdA_exit;
          [exact INV5 | exact HW5 | exact AN3
          | exact (gwdA_frameL0 m5 (bv_unsigned sp - 160) j w40 (wz (p + 136)) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                     s11 FR5)].
      -
        apply (gwdA_ret_eq (fun hk => WriterDirectModelAU.wdk (Z.to_nat len) len len len (-1, g4, e4) hk)
                 (if gz_again g4 =? 0 then 0 else len - (len - (len - gz_avail_in g4)),
                  gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g5)) d3 RNG3 st3 Q _).
        { exact (WriterDirectModelAU.gwdA_wdk_fail_eq (Z.to_nat len) len len len g4 e4 HKK). }
        eapply (GzWritePf3AU.gzwu_p796AU RNG3 _ p (-1) len (gz_avail_in g4) (gz_pos g4) len (bv_unsigned sp) m3 F3 fc3);
          [exact RIMG | exact MI3 | exact P0 | exact BLK3 | exact FB | exact C144 | lia | lia | lia | exact C16 | lia | lia
          | right; reflexivity |].
        intros m4 MU4 WM4 MI4 BLK4 C144' C16'.
        destruct (STEP m4 MU4 WM4 MI4 C16') as (INV4 & HWc4 & FR4).
        split; [| split; intros HC; discriminate HC].
        intros _ y11 y12 y13 y14.
        destruct (WriterDirectCellsAU.gwc_cells_rd gz_defrep gz_infrep m4 d3 LBL3 p g5 HWc4)
          as (_ & _ & _ & C76 & _ & C144n & (w136 & C136) & (ia & C48 & INA)).
        destruct (WriterDirectCellsAU.gwc_bounds gz_defrep gz_infrep m4 d3 LBL3 p g5 HWc4)
          as (_ & _ & _ & _ & AGR & _ & _).
        destruct (gwdA_ctx m4 RNG3 st3 d3 LBL3 g5 fc3 INV4 HWc4 AN3)
          as (MI4' & STs4 & GEO4 & RIMG4 & RSTK4 & APART4 & FB4 & BLK4' & P04 & PB4 & HA4 & LD4 & HB4 & SW4).
        assert (AGB : 0 <= gz_again g5 < 2 ^ 31) by (destruct AGR as [E | E]; rewrite E; lia).
        eapply (GzWritePf5AU.gzwu_p964AU RNG3 _ p (gz_again g5) len (len - (len - gz_avail_in g4)) ia (bv_unsigned sp) m4
                  F3 fc3 _ w136);
          [exact RIMG4 | exact MI4 | exact P0 | exact BLK4 | exact FB4 | exact C144n | exact C48 | exact C136
          | exact C76 | exact AGB | lia | lia |].
        intros m5 MU5 WM5 MI5 BLK5 C144f C48' C136' C76'.
        assert (FR5 : rw_cells psegsAUS m5 (bv_unsigned sp - 160) (FRL j w40))
          by exact (gwdA_frame_keep m4 m5 (p + 136) (p + 148) (bv_unsigned sp - 160) _ FR4 MU5 WM5 ltac:(lia)).
        destruct (gwdA_store ra sp TPW fc m AL RNG st d LB LBL FK p g lo B m4 RNG3 st3 d3 LBL3 g5 fc3 m5
                    (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g5)) [(p + 136, p + 148)] (p + 136) (p + 148)
                    (FRL j w40) INV4 HWc4 AN3 GEO4 BLK4' ltac:(lia) PB HA HB4 MU5 WM5 MI5 (or_introl eq_refl)
                    ltac:(lia) ltac:(lia) ltac:(lia) FR5 eq_refl eq_refl (fun b Hb => or_introl Hb))
          as (INV5 & K1 & K2 & K3).
        assert (HW5 : whandleA m5 d3 LBL3 p (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g5)))
          by exact (WriterDirectCellsAU.gwd_exit_err gz_defrep gz_infrep m4 m5 d3 LBL3 p g5 ia FDH FIH HWc4 NZ4 (INA NZ4)
                      K1 WM5 K2 K3 C136' C144f).
        split.
        + intros AG0 y11'.
          assert (AG0' : gz_again g4 = 0) by exact AG0.
          assert (ER : (if gz_again g4 =? 0 then 0 else len - (len - (len - gz_avail_in g4))) = 0)
            by (rewrite AG0'; reflexivity).
          rewrite ER.
          eapply gwdA_exit;
            [exact INV5 | exact HW5 | exact AN3
            | exact (gwdA_frameL0 m5 (bv_unsigned sp - 160) j w40 (wz (p + 136)) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                       s11 FR5)].
        + intros AGN y11'.
          assert (AGN' : gz_again g4 <> 0) by exact AGN.
          assert (ER : (if gz_again g4 =? 0 then 0 else len - (len - (len - gz_avail_in g4)))
                       = len - (len - (len - gz_avail_in g4)))
            by (rewrite (proj2 (Z.eqb_neq _ _) AGN'); reflexivity).
          rewrite ER.
          eapply gwdA_exit;
            [exact INV5 | exact HW5 | exact AN3
            | exact (gwdA_frameL0 m5 (bv_unsigned sp - 160) j w40 (wz (p + 136)) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                       s11 FR5)].
    Qed.

    Lemma gwdA_slice :
      forall (mc : mem) (RNGc : footprint) (stc : PStateA) (dc : DSA) (LBLc : list ablk3) (gc : gzst) (fcc : bv 32)
             (j j2 : list byte)
             (x1 t0 t1 t2 y10 y11 y12 y13 y14 y15 y16 y17 y18 y21 y22 y23 y25 t3 t4 t5 t6 : word) (Fc : bvmap 5 word),
        INV mc RNGc stc dc LBLc gc fcc ->
        whandleA mc dc LBLc p gc -> gz_size gc <> 0 ->
        gz_pos gc + gz_skip gc + len <= GZMAXS ->
        DState.d_alloc_n dc + GzWriteSAU.GZCOMP_TICKS_AU < 2 ^ 31 ->
        rw_cells psegsAUS mc (bv_unsigned sp - 160) (FRE j j2) ->
        implMDA RNGc
          (liftAU (fun hk => GzWrite_m.wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len))
                              (gz_set_next_in (GpAt buf) gc) src len len) dc) stc Q
          (GzWritePfAU.gzwu_any x1 (bv_unsigned sp) gp TPW t0 t1 t2 (wz (shadow_of p + 18)) (wz p) y10 y11 y12 y13 y14 y15
             y16 y17 y18 (wz (p + 144)) (wz SHB) (wz buf) y21 y22 (wz (p + 136)) y23 y25 (wz len) t3 t4 t5 t6 Fc
             GzWritePf3AU.GZWU_692 fcc mc).
    Proof.
      intros mc RNGc stc dc LBLc gc fcc j j2 x1 t0 t1 t2 y10 y11 y12 y13 y14 y15 y16 y17 y18 y21 y22 y23 y25 t3 t4 t5 t6 Fc
             HI HW NZ POS AN FR.
      pose proof (gwdA_wc mc dc LBLc p gc HW) as HWc.
      assert (AN8 : DState.d_alloc_n dc + 8 < 2 ^ 31) by exact AN.
      destruct (gwdA_ctx mc RNGc stc dc LBLc gc fcc HI HWc ltac:(lia))
        as (MIc & STs & GEO & RIMG & RSTK & APART & FB & BLK & P0 & PB & HA & LD & HB & SW).
      pose proof GEO as (G1 & G2 & G3 & G4 & G5).
      destruct (WriterDirectCellsAU.gwc_cells_rd gz_defrep gz_infrep mc dc LBLc p gc HWc)
        as (PBB & _ & _ & _ & _ & C144 & (w136 & C136) & _).
      pose proof HBY as (BY0 & BY1 & _).
      assert (BLEN : Z.of_nat (length (zbytesP (GzWrite_m.zfirst len src))) = len).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes, GzWrite_m.zfirst.
        rewrite gwdA_len_map, gwdA_firstn_len by lia. lia. }
      rewrite BLEN in BY1.
      assert (WW : GzWriteRun.gz_wokw gc) by (destruct HW as (_ & _ & _ & (WWg & _) & _); exact WWg).
      set (gn := gz_set_next_in (GpAt buf) gc).
      set (gb := gz_set_avail_in len gn).

      apply (gwdA_run_eq _ (fun hk => ZIface.sbind
                                        (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gb src
                                           GzWrite_m.ZW_NO_FLUSH)
                                        (fun x => WriterDirectModelAU.wdk (Z.to_nat len) len len len x hk))
               dc RNGc stc Q _).
      { exact (f_equal (fun k0 : SMG (Z * gzst) => k0 (ZHooksS.gs0 dc))
                 (WriterDirectModelAU.gwdA_loop_eq HKK gn src len HL)). }
      set (PI := fun ms' : machine_state =>
                   implMDA RNGc
                     (liftAU (fun hk => ZIface.sbind
                                         (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gb src
                                            GzWrite_m.ZW_NO_FLUSH)
                                         (fun x => WriterDirectModelAU.wdk (Z.to_nat len) len len len x hk)) dc)
                     stc Q ms').
      apply (gwdA_impl_evt _ RNGc _ stc Q PI); [| intros ms' H; exact H].

      eapply (GzWritePf3AU.gzwu_p692AU RNGc PI p buf (bv_unsigned sp) mc Fc fcc j j2 (wz (shadow_of p + 5)) w136 (wz len)
                ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact RIMG | exact RSTK | exact MIc | exact G3 | exact G4 | exact P0 | exact BLK | exact FB | exact APART
        | exact FR | exact C136 |].
      intros m' j' w40 y10' y11' MU1 WM1 MI1 BLK1 FR1 C136'.
      destruct (gwdA_store ra sp TPW fc m AL RNG st d LB LBL FK p g lo B mc RNGc stc dc LBLc gc fcc m' gn
                  [(bv_unsigned sp - 160, bv_unsigned sp); (p + 136, p + 144)] (p + 136) (p + 144) (FRL j' w40)
                  HI HWc ltac:(lia) GEO BLK ltac:(lia) PB HA HB MU1 WM1 MI1 (or_intror eq_refl) ltac:(lia) ltac:(lia)
                  ltac:(lia) FR1 eq_refl eq_refl (fun b Hb => or_introl Hb)) as (INV1 & K1 & K2 & K3).
      assert (HWc1 : whandle_cA m' dc LBLc p gn)
        by exact (WriterDirectCellsAU.gwd_set_ni gz_defrep gz_infrep mc m' dc LBLc p gc buf FDH FIH HWc NZ ltac:(lia)
                    K1 WM1 K2 K3 C136').

      destruct (WriterDirectCellsAU.gwc_cells_rd gz_defrep gz_infrep m' dc LBLc p gn HWc1)
        as (_ & _ & _ & _ & _ & C144n & _).
      destruct (gwdA_ctx m' RNGc stc dc LBLc gn fcc INV1 HWc1 ltac:(lia))
        as (MI1' & STs1 & GEO1 & RIMG1 & RSTK1 & APART1 & FB1 & BLK1' & P01 & PB1 & HA1 & LD1 & HB1 & SW1).
      eapply (GzWritePf3AU.gzwu_p760AU RNGc PI p len (bv_unsigned sp) m' Fc fcc);
        [exact RIMG | exact MI1 | exact P0 | exact BLK1 | exact FB | exact C144n | lia |].
      intros m'' MU2 WM2 MI2 BLK2 C144''.
      assert (FR2 : rw_cells psegsAUS m'' (bv_unsigned sp - 160) (FRL j' w40))
        by exact (gwdA_frame_keep m' m'' (p + 144) (p + 148) (bv_unsigned sp - 160) _ FR1 MU2 WM2 ltac:(lia)).
      destruct (gwdA_store ra sp TPW fc m AL RNG st d LB LBL FK p g lo B m' RNGc stc dc LBLc gn fcc m'' gb
                  [(p + 144, p + 148)] (p + 144) (p + 148) (FRL j' w40) INV1 HWc1 ltac:(lia) GEO1 BLK1' ltac:(lia)
                  PB HA HB1 MU2 WM2 MI2 (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia) FR2 eq_refl eq_refl
                  (fun b Hb => or_introl Hb)) as (INV2 & K1' & K2' & K3').
      assert (HWc2 : whandle_cA m'' dc LBLc p gb)
        by exact (WriterDirectCellsAU.gwd_set_ai gz_defrep gz_infrep m' m'' dc LBLc p gn buf len FDH FIH HWc1 NZ
                    eq_refl ltac:(lia) K1' WM2 K2' K3' C144'').
      apply ExecF.evtF_done. unfold PI. cbv beta.

      destruct (gwdA_buf m'' RNGc stc dc LBLc gb fcc INV2 HWc2 ltac:(lia)) as (BYc & KEPTc & BAc & WINc).
      eapply (gwdA_call m'' RNGc stc dc LBLc gb fcc src
                (fun x hk => WriterDirectModelAU.wdk (Z.to_nat len) len len len x hk)
                (GzCompRunCDr.dre_d gb src (gz_blks gb)) GzWritePf3AU.GZWU_796 (FRL j' w40)).
      - exact INV2.
      - exact HWc2.
      - intros x ptr pos. change (GpAt buf = GpAt x) in ptr. injection ptr as <-. exact (conj HREG HHULL).
      - exact AN.
      - vm_compute; split; [intros HC; discriminate HC | reflexivity].
      - vm_compute; reflexivity.
      - intros a Ea _. assert (Ea' : GpAt buf = GpAt a) by exact Ea. injection Ea' as <-.
        change (gz_avail_in gb) with len.
        split; [exact HB0 |]. split; [lia |]. split; [exact BYc |]. split; [exact HSRC |]. split; [exact HLS |].
        split; [exact KEPTc |]. split; [exact BAc | exact WINc].
      - intros [Hn | Av]; [exfalso; exact (Hn buf eq_refl) | exfalso; assert (Av' : len = 0) by exact Av; lia].
      - exact NZ.
      - assert (DW : GzWritePf.GzWdir_q2.dwok gb src).
        { destruct WW as (WK & WX). split; [exact (GzWritePf.GzWdir_q2.wokr_of_wok gc WK) |]. split; [exact WX |].
          split; [exists buf; reflexivity |]. split; [change (gz_avail_in gb) with len; lia |].
          split; [exact HLS | exact HSRC]. }
        exact (GzCompRunCDr.comp_x_drain_d DeflMuFuelC.dloop_fuel_c gb src (gz_blks gb) DW
                 (WriterDirectModelAU.gwdA_size8 gc (proj1 WW) NZ) (Permutation_refl _)).
      - intros x kept (RC & DR & _). destruct RC as (_ & _ & _ & _ & RR). cbv beta.
        apply WriterDirectModelAU.gwdA_wdk_runL;
          [destruct RR as [(R0 & _) | (R1' & _)]; [left | right]; assumption | exact DR].
      - intros x. cbv beta. apply WriterDirectModelAU.wdk_lfr.
      - intros x kept ((_ & PERM & CR & _) & _). split; [exact PERM | exact (proj1 CR)].
      - exact FR2.
      - reflexivity.
      - intros r g4 e4 kept m3 RNG3 st3 d3 LBL3 fc3 u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F3
               INV3 HWc3 _ HDRE TK3 FR3.
        pose proof (GzCompRunPf.ntk_le1 (r, g4, e4)) as N1.
        exact (gwdA_back gb r g4 e4 kept m3 RNG3 st3 d3 LBL3 fc3 j' w40 u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5
                 u6 F3 INV3 HWc3 HDRE eq_refl NZ POS ltac:(lia) FR3).
    Qed.

    Lemma gwdA_entry :
      forall (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
             (j j2 : list byte)
             (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x25 x28 x29 x30 x31 : word)
             (F1 : bvmap 5 word),
        INV m1 RNG1 st1 d1 LBL1 g1 fc1 ->
        whandleA m1 d1 LBL1 p g1 -> gz_size g1 <> 0 ->
        gz_pos g1 + gz_skip g1 + len <= GZMAXS ->
        DState.d_alloc_n d1 + GzWriteSAU.GZCOMP_TICKS_AU < 2 ^ 31 ->
        rw_cells psegsAUS m1 (bv_unsigned sp - 160) (FRE j j2) ->
        implMDA RNG1 (WriterContinuationAU.wr_dir_zA RESV g1 buf src len d1) st1 Q
          (GzWritePfAU.gzwu_any x1 (bv_unsigned sp) gp TPW x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (p + 40)) (wz (p + 144)) (wz SHB) (wz buf) x21 x22 (wz (p + 136)) x23 x25 (wz len) x28 x29 x30 x31 F1
             GzWritePf3AU.GZWU_648 fc1 m1).
    Proof.
      intros m1 RNG1 st1 d1 LBL1 g1 fc1 j j2 x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x25 x28 x29 x30
             x31 F1 HI HW NZ POS AN FR.
      pose proof (gwdA_wc m1 d1 LBL1 p g1 HW) as HWc.
      assert (AN8 : DState.d_alloc_n d1 + 8 < 2 ^ 31) by exact AN.
      destruct (gwdA_ctx m1 RNG1 st1 d1 LBL1 g1 fc1 HI HWc ltac:(lia))
        as (MI1 & STs & GEO & RIMG & RSTK & APART & FB & BLK & P0 & PB & HA & LD & HB & SW).
      destruct (WriterDirectCellsAU.gwc_cells_rd gz_defrep gz_infrep m1 d1 LBL1 p g1 HWc)
        as (_ & _ & _ & _ & _ & C144 & _).
      destruct (WriterDirectCellsAU.gwc_bounds gz_defrep gz_infrep m1 d1 LBL1 p g1 HWc) as (SZR & _).
      pose proof (WriterDirectCellsAU.gwc_wbounds gz_defrep gz_infrep m1 d1 LBL1 p g1 HW) as AVS.
      assert (WW : GzWriteRun.gz_wokw g1) by (destruct HW as (_ & _ & _ & (WWg & _) & _); exact WWg).
      unfold WriterContinuationAU.wr_dir_zA.
      destruct (Z.eq_dec (gz_avail_in g1) 0) as [A0 | A0].
      -
        apply (gwdA_run_eq _ (fun hk => GzWrite_m.wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                          (S (Z.to_nat len)) (gz_set_next_in (GpAt buf) g1) src len len)
                 d1 RNG1 st1 Q _).
        { exact (WriterDirectModelAU.gwdA_dir_m_a0 HKK g1 buf src len A0 (ZHooksS.gs0 d1)). }
        set (PI := fun ms' : machine_state =>
                     implMDA RNG1
                       (liftAU (fun hk => GzWrite_m.wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                           (S (Z.to_nat len)) (gz_set_next_in (GpAt buf) g1) src len len) d1)
                       st1 Q ms').
        apply (gwdA_impl_evt _ RNG1 _ st1 Q PI); [| intros ms' H; exact H].
        eapply (GzWritePf3AU.gzwu_p648AU RNG1 PI p (gz_avail_in g1) (bv_unsigned sp) m1 F1 fc1);
          [exact RIMG | exact P0 | exact BLK | exact FB | exact C144 | lia | | intros HC; exfalso; exact (HC A0)].
        intros _ y10. apply ExecF.evtF_done. unfold PI. cbv beta.
        exact (gwdA_slice m1 RNG1 st1 d1 LBL1 g1 fc1 j j2 x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 (wz (p + 40)) x21
                 x22 x23 x25 x28 x29 x30 x31 F1 HI HW NZ POS AN FR).
      -
        destruct (HM.wh_runLd_at GzCompRunPf.ntk 1
                    (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 []
                                 GzWrite_m.ZW_NO_FLUSH)
                    (gz_blks g1) (GzCompRunPf.rc_rel g1 (gz_blks g1)) d1
                    (GzCompRunPf.comp_x_nz g1 GzWrite_m.ZW_NO_FLUSH (gz_blks g1) WW ltac:(cbv; split; discriminate) NZ
                       (Permutation_refl _)) SW)
          as (x0 & gh1 & es0 & Ex & _).
        apply (gwdA_run_eq _ (fun hk => ZIface.sbind
                                          (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 []
                                             GzWrite_m.ZW_NO_FLUSH)
                                          (fun x => WriterDirectModelAU.wk3 buf src len x hk))
                 d1 RNG1 st1 Q _).
        { exact (WriterDirectModelAU.gwdA_dir_m_nz HKK g1 buf src len (ZHooksS.gs0 d1) x0 gh1 A0 Ex). }
        set (PI := fun ms' : machine_state =>
                     implMDA RNG1
                       (liftAU (fun hk => ZIface.sbind
                                           (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 []
                                              GzWrite_m.ZW_NO_FLUSH)
                                           (fun x => WriterDirectModelAU.wk3 buf src len x hk)) d1)
                       st1 Q ms').
        apply (gwdA_impl_evt _ RNG1 _ st1 Q PI); [| intros ms' H; exact H].
        eapply (GzWritePf3AU.gzwu_p648AU RNG1 PI p (gz_avail_in g1) (bv_unsigned sp) m1 F1 fc1);
          [exact RIMG | exact P0 | exact BLK | exact FB | exact C144 | lia | intros HC; exfalso; exact (A0 HC) |].
        intros _. apply ExecF.evtF_done. unfold PI. cbv beta.
        eapply (gwdA_call m1 RNG1 st1 d1 LBL1 g1 fc1 [] (fun x hk => WriterDirectModelAU.wk3 buf src len x hk)
                  (GzCompRunPf.rc_rel g1 (gz_blks g1)) GzWritePf3AU.GZWU_684 (FRE j j2)).
        + exact HI.
        + exact HWc.
        + apply GzipDriverInputAU.strict. exact (proj1 WW).
        + exact AN.
        + vm_compute; split; [intros HC; discriminate HC | reflexivity].
        + vm_compute; reflexivity.
        +
          intros a Ea Av. exfalso.
          pose proof (proj1 WW) as WK. pose proof WK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & WZN).
          destruct (WZN NZ) as (_ & _ & AVL & _).
          destruct AVL as [(A00 & _) | (q & Eq & _)]; [lia | rewrite Eq in Ea; discriminate Ea].
        + intros _. reflexivity.
        + exact NZ.
        + exact (GzCompRunPf.comp_x_nz g1 GzWrite_m.ZW_NO_FLUSH (gz_blks g1) WW ltac:(cbv; split; discriminate) NZ
                   (Permutation_refl _)).
        + intros x kept (WW2 & _ & CR2 & _ & RR). cbv beta.
          apply WriterDirectModelAU.gwdA_wk3_runL;
            [exact WW2 | destruct RR as [(R0 & _) | (R1' & _)]; [left | right]; assumption
            | intros _; rewrite (proj1 (proj2 CR2)); exact NZ | exact HL | exact HLS | exact HSRC].
        + intros x. cbv beta. apply WriterDirectModelAU.wk3_lfr.
        + intros x kept (_ & PERM & CR & _). split; [exact PERM | exact (proj1 CR)].
        + exact FR.
        + reflexivity.
        +
          intros r g2 e2 kept m2 RNG2 st2 d2 LBL2 fc2 u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F2
                 INV2 HWc2 STR HRC TK2 FR2.
          pose proof (STR HW) as HW2.
          pose proof (GzCompRunPf.ntk_le1 (r, g2, e2)) as N1.
          destruct HRC as (WW2 & _ & CR & _ & RR). cbn [fst snd] in WW2, CR, RR.
          destruct CR as (_ & ESZ & _ & _ & ESK & _ & _ & _ & _ & EPOS & _).
          assert (NZ2 : gz_size g2 <> 0) by (rewrite ESZ; exact NZ).
          destruct (gwdA_ctx m2 RNG2 st2 d2 LBL2 g2 fc2 INV2 HWc2 ltac:(lia))
            as (MI2 & STs2 & GEO2 & RIMG2 & RSTK2 & APART2 & FB2 & BLK2 & P02 & PB2 & HA2 & LD2 & HB2 & SW2).
          destruct RR as [(R0 & _) | (R1' & _)]; subst r.
          *
            assert (TK0 : DState.d_alloc_n d2 = DState.d_alloc_n d1)
              by (change (GzCompRunPf.ntk (0, g2, e2)) with 0 in TK2; lia).
            apply (gwdA_run_eq _ (fun hk => GzWrite_m.wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                              (S (Z.to_nat len)) (gz_set_next_in (GpAt buf) g2) src len len)
                     d2 RNG2 st2 Q _).
            { exact (f_equal (fun k0 : SMG (Z * gzst) => k0 (ZHooksS.gs0 d2))
                       (WriterDirectModelAU.gwdA_wk3_ok_eq buf src len g2 e2 HKK)). }
            set (PI2 := fun ms' : machine_state =>
                          implMDA RNG2
                            (liftAU (fun hk => GzWrite_m.wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                                (S (Z.to_nat len)) (gz_set_next_in (GpAt buf) g2) src len len) d2)
                            st2 Q ms').
            apply (gwdA_impl_evt _ RNG2 _ st2 Q PI2); [| intros ms' H; exact H].
            eapply (GzWritePf3AU.gzwu_p684AU RNG2 PI2 0 (bv_unsigned sp) m2 F2 fc2);
              [exact RIMG2 | left; reflexivity | intros HC; discriminate HC |].
            intros _. apply ExecF.evtF_done. unfold PI2. cbv beta.
            exact (gwdA_slice m2 RNG2 st2 d2 LBL2 g2 fc2 j j2 (wz GzWritePf3AU.GZWU_684) u0 u1 u2 (wz 0) (wz (-1)) ua2 ua3
                     ua4 ua5 ua6 ua7 (wz (p + 40)) x21 x22 x23 x25 u3 u4 u5 u6 F2 INV2 HW2 NZ2 ltac:(lia)
                     ltac:(rewrite TK0; exact AN) FR2).
          *
            apply (gwdA_ret_eq (fun hk => WriterDirectModelAU.wk3 buf src len (-1, g2, e2) hk) (0, g2) d2 RNG2 st2 Q _).
            { exact (WriterDirectModelAU.gwdA_wk3_fail_eq buf src len g2 e2 HKK). }
            eapply (GzWritePf3AU.gzwu_p684AU RNG2 _ (-1) (bv_unsigned sp) m2 F2 fc2);
              [exact RIMG2 | right; reflexivity | | intros HC; discriminate HC].
            intros _.
            eapply (GzWritePfAU.gzwu_p904AU RNG2 _ (bv_unsigned sp) m2 F2 fc2); [exact RIMG2 |].
            eapply gwdA_exit;
              [exact INV2 | exact HW2 | lia
              | exact (gwdA_frame0 m2 (bv_unsigned sp - 160) j j2 (wz (shadow_of p + 5)) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                         s10 s11 FR2)].
    Qed.
  End DirRun.

  Theorem gz_write_dirA : gwdA_stmt.
  Proof using All.
    unfold gwdA_stmt, WriterContinuationAU.wr_dir_stmtA.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g buf len src lo B
           m1 RNG1 st1 d1 LBL1 g1 fc1 j j2 x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x25 x28 x29 x30 x31
           F1 HINV HGE allowed FR.
    unfold WriterContinuationAU.wr_invA in HINV.
    destruct HINV as (Hpre & PIN & MI1 & ST1 & CP1 & BK1 & LK1 & HW1 & NZ1 & PIN1 & TK1 & HL & HB0 & HLS & HSRC & HBY
                      & HBY1 & HKEPT & BA1 & HWIN & WIN1 & POS & HHULL0 & HWH & DS1 & DC1 & SELF1 & NEW1 & HBA).
    pose proof Hpre as [_ (TP & _ & _ & _ & _ & _ & _ & XAN0 & XTK & _)].
    subst tp.
    destruct GzWriteSAU.ticks_values_AU as (_ & ETW & _).
    rewrite ETW in XTK. unfold GzWriteSAU.GZ_RUN_TICKS_AU in TK1.
    assert (INV1 : gwdA_inv ra sp TPW fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1).
    { unfold gwdA_inv. split; [exact Hpre |]. split; [exact PIN |]. split; [exact MI1 |]. split; [exact ST1 |].
      split; [exact CP1 |]. split; [exact BK1 |]. split; [exact LK1 |]. split; [exact PIN1 |].
      split; [exact (proj1 TK1) |]. split; [exact HWH |]. split; [exact DS1 |]. split; [exact DC1 |].
      split; [exact SELF1 | exact NEW1]. }
    assert (HHULL : gwdA_hull buf len) by exact HHULL0.
    assert (POS' : gz_pos g1 + gz_skip g1 + len <= GZMAXS).
    { destruct HW1 as (_ & _ & HV & _). rewrite HV in POS.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_OFF_MAX with GZMAXS in POS. lia. }
    assert (AN : DState.d_alloc_n d1 + GzWriteSAU.GZCOMP_TICKS_AU < 2 ^ 31)
      by (change GzWriteSAU.GZCOMP_TICKS_AU with 8; lia).
    assert (regular : buf+len <= Layout.al_fake AL \/ Layout.al_fake AL+Fake.FAKESZ <= buf).
    { pose proof HW1 as (_ & _ & _ & [[normal _] _] & _).
      pose proof (GzipInputOrigin.direct_window _ _ g1 buf len 0 len normal NZ1 HGE allowed ltac:(lia) ltac:(lia)).
      lia. }
    eapply gwdA_entry; eassumption.
  Qed.
End WriterDirectAU.
