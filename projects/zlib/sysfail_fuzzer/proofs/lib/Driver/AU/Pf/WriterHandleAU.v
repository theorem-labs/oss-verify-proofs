(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWritePf GzWriteRun GzRunNoWf GzWriteRunNoWf GzWriteHeadModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzCompRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA TrampSysStmt2SAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzRdOpsNrPfAU GzAvailIdlePfAU GzWriteLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWritePfAU GzWritePf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA ZliftDexitA GzPostFoldAU GzFpKeepSAU GzRclientLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA GzKeepTransAU GzBufAsanKeepAU.
Import ListNotations.
Open Scope Z_scope.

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
#[local] Abbreviation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

Section WriterHandleAU.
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
  #[local] Abbreviation lpinA := (GzipRuntimePinAU.pin psegsAUS LOCPS).
  #[local] Abbreviation GZWD :=
    (GzWriteSAU.GZWRITE_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).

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

  Definition invwA (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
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

  Lemma hnd_fp_blkA : forall (L : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablk3) (m : mem) (a : Z),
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

  Lemma hnd_wcA : forall (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst),
    whandleA m d LBL p g -> whandle_cA m d LBL p g.
  Proof. intros m d LBL p g H. apply GzWriteSAU.gz_whandle_whandle_cAU. exact H. Qed.

  Lemma hnd_fpA : forall (AL : alayout) (RNG : footprint) (s : astateA) (m : mem) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst),
    AHEAPS AL RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> whandle_cA m d LBL p g ->
    (forall x, 0 <= x < 2 ^ 47 -> ~ GzStateBlkA.gzfpA (Lof d LBL) p g (shadow_of x))
    /\ (forall x, GzipRuntimePinAU.region LOCPS (Z_to_bv 64 RATPA) x -> ~ GzStateBlkA.gzfpA (Lof d LBL) p g x)
    /\ (forall x, GzStateBlkA.gzfpA (Lof d LBL) p g x -> x < ATOP).
  Proof.
    intros AL RNG s m d LB LBL FK p g AH HWH.
    pose proof HWH as (HM & Hrep & HH & HWI & HIH).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    assert (XBLK : forall x, GzStateBlkA.gzfpA (Lof d LBL) p g x ->
              exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
              /\ LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros x HX. destruct (hnd_fp_blkA _ p g (LB ++ LBL) m x Hrep HIH2 HX) as (k & Hin & HR).
      exists k. split; [| exact HR]. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin. }
    split; [| split].
    - intros x Hx HX. destruct (XBLK _ HX) as (k & Hin & HR). exact (K_OSH _ _ _ _ _ k x AH Hin Hx HR).
    - intros x Hx HX. destruct (XBLK x HX) as (k & Hin & HR).
      exact (K_OLOC _ _ _ _ _ (GzCallAU.to_ablockS k) x AH Hin HR Hx).
    - intros x HX. destruct (XBLK x HX) as (k & Hin & HR).
      destruct (L3 _ _ _ _ _ _ AH Hin) as (_ & _ & HT).
      change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in HT. lia.
  Qed.

  Lemma hnd_pinA : forall (D : Z) (sp tp : word) (AL : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3)
      (FK : list ablock) (X : Z -> Prop) (lo B : Z) (m m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32),
    tp = Z_to_bv 64 RATPA -> lpinA m tp ->
    cpostA D sp tp AL RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    (forall a, GzipRuntimePinAU.region LOCPS tp a -> ~ X a) ->
    lpinA m' tp.
  Proof.
    intros D sp tp AL RNG RNG' LB LBL LBL' FK X lo B m m' st' d' fc' HT PIN Hpost HX.
    destruct Hpost as ((_ & _ & _ & _ & _ & _ & AP2 & _) & _).
    subst tp. apply (K_LPA _ _ _ m m' PIN AP2).
    intros a Ha [H | H]; [exact (HX a Ha H) | exact (K_LPX a Ha H)].
  Qed.

  Lemma hnd_spreA : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (T : Z) (ra2 : word),
    invwA ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
    bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d1 + T < 2 ^ 31 ->
    call_preA GZWD T AL RNG1 m1 st1 d1 LB LBL1 FK ra2 sp tp fc1 lo B /\ lpinA m1 tp.
  Proof.
    intros ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 T ra2 HI HRA HAN.
    destruct HI as (Hpre & PIN & MI1 & ST1 & CP1 & BK1 & LK1 & PIN1 & AN1 & HWH & DS1 & DC1 & SELF1 & NEW1).
    pose proof Hpre as [(AH0 & _) (TP & _)].
    destruct (hnd_fpA _ _ _ m d LB LBL FK p g AH0 (hnd_wcA m d LBL p g HWH)) as (_ & XLOC & _).
    subst tp.
    assert (IMG0 : AddrAUS.img_lo <= AddrAUS.img_hi) by (vm_compute; intros HC; discriminate HC).
    assert (IMG1 : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
      by (vm_compute; intros HC; discriminate HC).
    pose proof HDW as HK. unfold GzWriteDSAU.GZWRITE_FRAME_AU in HK.
    exact (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
             rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
             aresv_okS LOCPS L1 K_SN K_EN K_LPA K_LPX K_EZ IMG0 IMG1
             GZWD GzWriteSAU.GZWRITE_TICKS_AU GZWD T AL RNG RNG1 m st d LB LBL FK ra ra2 sp (Z_to_bv 64 RATPA) fc lo B
             (GzStateBlkA.gzfpA (Lof d LBL) p g) st1 d1 m1 LBL1 fc1
             Hpre PIN CP1 XLOC ltac:(lia) HRA DS1 DC1 AN1 HAN).
  Qed.

  Lemma hnd_preA : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (D T : Z) (ra2 : word),
    invwA ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
    lo <= bv_unsigned sp - 160 ->
    0 < D -> D <= GZWD - 160 -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d1 + T < 2 ^ 31 ->
    call_preA D T AL RNG1 m1 st1 d1 LB LBL1 FK ra2 (Z_to_bv 64 (bv_unsigned sp - 160)) tp fc1 lo B
    /\ lpinA m1 tp.
  Proof.
    intros ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 D T ra2 HI HLO HD0 HD HRA HAN.
    destruct (hnd_spreA ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 T ra2 HI HRA HAN)
      as (Hp1 & PIN1').
    split; [| exact PIN1'].
    pose proof HI as (_ & _ & MI1 & ST1 & _).
    assert (PUSH := GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                      sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                      HPF L1 K_SPUSH K_EPUSH).
    apply (PUSH GZWD T D T AL RNG1 m1 m1 st1 d1 LB LBL1 FK ra2 ra2 sp tp fc1 (bv_unsigned sp - 160) lo B Hp1).
    - exact HD0.
    - lia.
    - lia.
    - exact HLO.
    - replace (bv_unsigned sp - (bv_unsigned sp - 160)) with 160 by lia. reflexivity.
    - lia.
    - exact HRA.
    - split; [intros x Hx; exact Hx | intros x _; reflexivity].
    - exact MI1.
    - exact ST1.
  Qed.

  Lemma hnd_frameA : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (Dk : Z) (m2 : mem) (RNG2 : footprint) (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (fc2 : bv 32)
      (cs : list cell),
    invwA ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
    GzRdOpsNrLeafPfAU.nrl_geoA 160 (bv_unsigned sp) lo ->
    whandle_cA m1 d1 LBL1 p g1 ->
    cpostA Dk (Z_to_bv 64 (bv_unsigned sp - 160)) tp AL RNG1 LB LBL1 FK (GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) lo
      m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
    rw_cells psegsAUS m1 (bv_unsigned sp - 160) cs -> Z.of_nat (cells_size cs) <= 160 ->
    rw_cells psegsAUS m2 (bv_unsigned sp - 160) cs.
  Proof.
    intros ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 Dk m2 RNG2 st2 d2 LBL2 fc2 cs
      HI GEO HWH1 CPk FR HCS.
    pose proof HI as (Hpre & _ & _ & _ & CP1 & _).
    pose proof Hpre as [(_ & _ & _ & _ & _ & _ & _ & _ & PG0 & _) (TP & _)].
    try unfold GzCallAU.GZA_PAGE in PG0.
    subst tp.
    pose proof GEO as (G1 & G2 & G3 & G4 & G5).
    pose proof CP1 as ((_ & _ & _ & _ & AH1 & _) & _).
    destruct (hnd_fpA _ _ _ m1 d1 LB LBL1 FK p g1 AH1 HWH1) as (_ & _ & ZTOP).
    assert (SPKV : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160)) = bv_unsigned sp - 160)
      by (apply unsigned_lit; lia).
    apply (DrvAgree.rw_cells_magree psegsAUS (fun a => bv_unsigned sp - 160 <= a < bv_unsigned sp) m1 m2 _ _);
      [| exact FR |].
    - intros x RA Hx.
      apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA rt_cellsS glob_shzS aclientS K_CL K_CA
               Dk (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG1 RNG2 LB LBL1 LBL2 FK
               (GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) lo B m1 m2 st2 d2 fc2 x CPk).
      + rewrite SPKV. clear - Hx. lia.
      + clear - Hx G3. lia.
      + intros HX. pose proof (ZTOP x HX) as HT. lia.
      + intros HXS. pose proof (K_XB x HXS) as HXB. lia.
    - intros x Hx. lia.
  Qed.

  Lemma hnd_depthA : forall (Dk : Z) (sp : word) (AL : alayout) (RNG1 RNG2 : footprint) (LB LBL1 LBL2 : list ablk3)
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
  Proof.
    intros Dk sp AL RNG1 RNG2 LB LBL1 LBL2 FK lo B m1 m2 st1 st2 d1 d2 fc1 fc2 p g1 T ra1 GEO LD Hpk HWH1
      HD0 HD H8 CPk.
    pose proof GEO as (G1 & G2 & G3 & G4 & G5).
    pose proof Hpk as [(AH1 & _ & _ & _ & _ & _ & _ & _ & PG0 & _) _].
    try unfold GzCallAU.GZA_PAGE in PG0.
    destruct (hnd_fpA _ _ _ m1 d1 LB LBL1 FK p g1 AH1 HWH1) as (ZSHD & _ & _).
    assert (SPKV : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160)) = bv_unsigned sp - 160)
      by (apply unsigned_lit; lia).
    apply (GzDpostSeqAU.gz_call_post_depthA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
             errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS K_CL K_CSH K_XOS
             (GZWD - 160) Dk (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG1 RNG2 LB LBL1 LBL2 FK
             (GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) lo B m1 m2 st2 d2 fc2).
    - exact HD0.
    - exact HD.
    - rewrite SPKV. exact H8.
    - rewrite SPKV. lia.
    - rewrite SPKV. lia.
    - reflexivity.
    - intros HLT. destruct Hpk as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ1 & SW1 & _) _].
      rewrite SPKV in SZ1, SW1 |- *.
      apply (GzDpostSeqAU.shok_sub psegsAUS m1 (bv_unsigned sp - 160 - (GZWD - 160)) (GZWD - 160)
               (bv_unsigned sp - 160 - (GZWD - 160)) (GZWD - 160 - Dk) (conj SZ1 SW1)); lia.
    - exact CPk.
    - intros x Hx. rewrite SPKV in Hx. apply ZSHD. lia.
  Qed.

  Lemma hnd_callA : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (m2 : mem) (RNG2 : footprint) (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (g2 : gzst) (fc2 : bv 32),
    invwA ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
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
    invwA ra sp tp fc m AL RNG st d LB LBL FK p g lo B m2 RNG2 st2 d2 LBL2 g2 fc2.
  Proof.
    intros ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 m2 RNG2 st2 d2 LBL2 g2 fc2
      HI GEO HWH1 HAN CPk BKk LKk MID STF DS2 DC2 AN2 SELF2 NEW2.
    pose proof HI as (Hpre & PIN & MI1 & ST1 & CP1 & BK1 & LK1 & PIN1 & AN1 & HWH & DS1 & DC1 & SELF1 & NEW1).
    pose proof Hpre as [(AH0 & LR0 & ND0 & _ & _ & _ & _ & _ & PG0 & _)
                        (TP & _ & RAE & _ & _ & _ & _ & _ & _ & _ & XIDS & _)].
    try unfold GzCallAU.GZA_PAGE in PG0.
    destruct (hnd_spreA ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 0 ra HI RAE
                ltac:(lia)) as (Hp1 & _).
    subst tp.
    pose proof GEO as (G1 & G2 & G3 & G4 & G5).
    set (X := GzStateBlkA.gzfpA (Lof d LBL) p g) in *.
    set (Xc := GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) in *.
    pose proof CP1 as ((_ & _ & _ & _ & AH1 & LR1 & _ & _ & _ & _ & KP1 & _) & _ & ND1 & _).
    destruct (hnd_fpA _ _ _ m d LB LBL FK p g AH0 (hnd_wcA m d LBL p g HWH)) as (_ & XLOC & _).
    destruct (hnd_fpA _ _ _ m1 d1 LB LBL1 FK p g1 AH1 HWH1) as (ZSHD & _ & _).
    assert (SPKV : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160)) = bv_unsigned sp - 160)
      by (apply unsigned_lit; lia).
    assert (SP8 : (bv_unsigned sp - 160) mod 8 = 0) by (clear - G2; Z.div_mod_to_equations; lia).
    pose proof CPk as ((_ & MI2 & ST2 & _) & _).
    try rewrite SPKV in ST2.
    
    assert (CPs : cpostA GZWD sp (Z_to_bv 64 RATPA) AL RNG1 LB LBL1 FK Xc lo m1 st2 d2 m2 LBL2 fc2 B RNG2).
    { apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
               rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
               aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
               GZWD (GZWD - 160) 0 AL RNG1 m1 st1 d1 LB LBL1 FK ra sp
               (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc1 fc2 lo B m1 m2 m2 Xc Xc st2 d2 LBL2 RNG2 Hp1).
      - rewrite SPKV. lia.
      - rewrite SPKV. lia.
      - exact HDK.
      - rewrite SPKV. exact SP8.
      - rewrite SPKV. split; [intros x Hx; exact Hx | intros x _; reflexivity].
      - exact CPk.
      - rewrite SPKV. split; [intros x Hx; exact Hx | intros x _; reflexivity].
      - exact MI2.
      - rewrite SPKV. exact STF.
      - intros x Hx; exact Hx.
      - intros x Hx HX. rewrite SPKV in Hx. assert (RA : 0 <= x < 2 ^ 47) by (clear - Hx G1 G3 G5; lia).
        exact (ZSHD x RA HX). }
    
    pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS K_TR K_MO K_AL
                  GZWD sp (Z_to_bv 64 RATPA) AL RNG RNG1 RNG2 LB LBL LBL1 LBL2 FK X Xc lo B m m1 m2 st1 st2 d1 d2
                  fc1 fc2 CP1 CPs) as CPT.
    assert (HY : forall a, Xc a -> X a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp) a).
    { intros a Ha.
      exact (GzPostFoldAU.gz_win_premiseA AHEAPS aclientS K_FPK K_FRESH K_FKA L3 _ _ _ _ _ _ d d1 LB LBL LBL1 FK
               m m1 p g g1 X X (bv_unsigned sp) AH0 AH1 LR0 ND0 LR1 ND1 KP1 BK1 XIDS SELF1 NEW1
               (fun x0 H => H) (fun x0 H => H) ltac:(lia) a Ha). }
    pose proof (GzPostFoldAU.gz_call_post_foldA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS aclientS K_NONCL K_CH
                  GZWD sp (Z_to_bv 64 RATPA) AL RNG LB LBL FK X Xc lo m st2 d2 m2 LBL2 fc2 B RNG2 CPT HY) as CPc.
    
    assert (BKc : GzCallAU.gz_bkeepA d d2 LBL X).
    { apply (GzPostFoldAU.gz_bkeep_foldA aclientS K_CH d d2 LB LBL FK X Xc (bv_unsigned sp)); [| exact HY].
      apply (GzKeepTransAU.gz_bkeep_transA d d1 d2 LBL LBL1 X Xc (fun a => X a \/ Xc a) BK1 BKk KP1);
        intros a H; [left | right]; exact H. }
    assert (LKc : GzCallAU.gz_lkeepA d d2 LBL LBL2)
      by exact (GzKeepTransAU.gz_lkeep_transA AHEAPS K_IDEQ d d1 d2 LBL LBL1 LBL2 LB FK AL RNG1 _ m1 LK1 LKk LR0 LR1 AH1
                  MID).
    unfold invwA.
    split; [exact Hpre |]. split; [exact PIN |]. split; [exact MI2 |]. split; [exact ST2 |].
    split; [exact CPc |]. split; [exact BKc |]. split; [exact LKc |].
    split; [exact (hnd_pinA GZWD sp (Z_to_bv 64 RATPA) AL RNG RNG2 LB LBL LBL2 FK X lo B m m2 st2 d2 fc2 eq_refl PIN
                     CPc XLOC) |].
    split; [lia |].
    split; [exact HWH |].
    split; [rewrite DS2; exact DS1 |]. split; [rewrite DC2; exact DC1 |].
    split; [rewrite SELF2; exact SELF1 |].
    intros b Hb. destruct (NEW2 b Hb) as [H | H]; [exact (NEW1 b H) | right; lia].
  Qed.

  Lemma hnd_storeA : forall (ra sp tp : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m1 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
      (m2 : mem) (g2 : gzst) (spk : Z) (W : list (Z * Z)),
    invwA ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 ->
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
    invwA ra sp tp fc m AL RNG st d LB LBL FK p g lo B m2 RNG1 st1 d1 LBL1 g2 fc1.
  Proof.
    intros ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 m2 g2 spk W
      HI GEO HAN HWH1 HSPK MU WM OK MI2 STK2 SELF2 NEW2.
    pose proof HI as (Hpre & PIN & MI1 & ST1 & CP1 & BK1 & LK1 & PIN1 & AN1 & HWH & DS1 & DC1 & SELF1 & NEW1).
    pose proof Hpre as [(AH0 & LR0 & ND0 & _ & _ & _ & _ & _ & PG0 & _)
                        (TP & _ & RAE & _ & _ & _ & _ & _ & _ & _ & XIDS & _)].
    try unfold GzCallAU.GZA_PAGE in PG0.
    destruct (hnd_spreA ra sp tp fc m AL RNG st d LB LBL FK p g lo B m1 RNG1 st1 d1 LBL1 g1 fc1 0 ra HI RAE
                ltac:(lia)) as (Hp1 & _).
    subst tp.
    pose proof GEO as (G1 & G2 & G3 & G4 & G5).
    set (X := GzStateBlkA.gzfpA (Lof d LBL) p g) in *.
    set (Xc := GzStateBlkA.gzfpA (Lof d1 LBL1) p g1) in *.
    pose proof CP1 as ((_ & _ & _ & _ & AH1 & LR1 & _ & _ & _ & _ & KP1 & _) & _ & ND1 & _).
    destruct (hnd_fpA _ _ _ m d LB LBL FK p g AH0 (hnd_wcA m d LBL p g HWH)) as (_ & XLOC & _).
    
    assert (CPs : cpostA GZWD sp (Z_to_bv 64 RATPA) AL RNG1 LB LBL1 FK Xc lo m1 st1 d1 m2 LBL1 fc1 B RNG1).
    { pose proof (@GzDpostSeqAU.gz_call_post_wrA) as WRL. unfold GzDpostSeqAU.gz_call_post_wrA_stmt in WRL.
      eapply WRL; eassumption. }
    
    pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS K_TR K_MO K_AL
                  GZWD sp (Z_to_bv 64 RATPA) AL RNG RNG1 RNG1 LB LBL LBL1 LBL1 FK X Xc lo B m m1 m2 st1 st1 d1 d1
                  fc1 fc1 CP1 CPs) as CPT.
    assert (HY : forall a, Xc a -> X a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp) a).
    { intros a Ha.
      exact (GzPostFoldAU.gz_win_premiseA AHEAPS aclientS K_FPK K_FRESH K_FKA L3 _ _ _ _ _ _ d d1 LB LBL LBL1 FK
               m m1 p g g1 X X (bv_unsigned sp) AH0 AH1 LR0 ND0 LR1 ND1 KP1 BK1 XIDS SELF1 NEW1
               (fun x0 H => H) (fun x0 H => H) ltac:(lia) a Ha). }
    pose proof (GzPostFoldAU.gz_call_post_foldA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS aclientS K_NONCL K_CH
                  GZWD sp (Z_to_bv 64 RATPA) AL RNG LB LBL FK X Xc lo m st1 d1 m2 LBL1 fc1 B RNG1 CPT HY) as CPc.
    unfold invwA.
    split; [exact Hpre |]. split; [exact PIN |]. split; [exact MI2 |].
    split; [exact (proj1 (stk_split psegsAUS m2 lo (bv_unsigned sp - 160) (bv_unsigned sp) STK2 ltac:(lia))) |].
    split; [exact CPc |]. split; [exact BK1 |]. split; [exact LK1 |].
    split; [exact (hnd_pinA GZWD sp (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK X lo B m m2 st1 d1 fc1 eq_refl PIN
                     CPc XLOC) |].
    split; [exact AN1 |].
    split; [exact HWH |].
    split; [exact DS1 |]. split; [exact DC1 |].
    split; [rewrite SELF2; exact SELF1 |].
    intros b Hb. destruct (NEW2 b Hb) as [H | H]; [exact (NEW1 b H) | right; lia].
  Qed.
End WriterHandleAU.
