(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCaseStmtSAU.


From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzWrite_m GzErrorRun GzWriteRunPf GzPathS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzWriteDSAU GzWriteSAU GzDpostSeqAU GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMallocCalleeSAU ZliftSKitA GzOpenSAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeStepSAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzInitPfAU Gz_initKitSAU GzipInitFieldsAU GzErrLitPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMemsetLawAU GzDeflInitCallSAU GzCloseCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzipInitHeadAU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import LiaTier0U.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section GzipInitNullAU.
  Context {rc : runConstT}.
   
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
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
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A : Z).

  #[local] Abbreviation DEPTH :=
    (GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A).
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis TPOS : 0 < TMALLOC_DEPTH_A.
   
  Hypothesis HMALLOC : @GzMallocCalleeSAU.malloc_spec_sAU_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                         errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                         RESV TMALLOC_DEPTH_A.
   
  Hypothesis H_ROW108 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; GzInitPfAU.GZI_112] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).

  #[local] Abbreviation gziA_Q1 :=
    (GzipInitHeadAU.gziA_Q1 AI apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS TMALLOC_DEPTH_A).
   
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : forall x, GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA (Z_to_bv 64 RATPA) x -> x < ATOP.
  Hypothesis X_OFFH : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_OFFL : GzCallAU.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis ID_EQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis F_AHEAP : @GzCallAU.GZA_AHEAP_FRAME rc psegsAUS AHEAPS.
  Hypothesis F_RAUXV : @GzCallAU.GZA_RAUXV_FRAME rc psegsAUS rauxv_okA.
  Hypothesis F_SCHED : @GzCallAU.GZA_SCHED_FRAME rc psegsAUS sched_rep.
  Hypothesis F_RT : @GzCallAU.GZA_RT_FRAME rc psegsAUS rt_cellsS.
  Hypothesis F_GLOB : @GzCallAU.GZA_GLOB_FRAME rc psegsAUS glob_shzS.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis LP_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis LP_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
   
  Hypothesis W_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
   
  Hypothesis T8 : TMALLOC_DEPTH_A mod 8 = 0.
  Hypothesis E8 : GZERROR_DEPTH_A mod 8 = 0.
  Hypothesis EPOS : 0 < GZERROR_DEPTH_A.
   
  Hypothesis K_SOR : GzErrLitPfAU.GZ_STR_OUT_RO_A str_out.
  Hypothesis K_LITSH : forall (m : mem) (a : Z) (s : list Z),
      glob_shzS m -> In (a, s) RoLitSAU.gz_ro_lits -> shz psegsAUS m a (Z.of_nat (length s) + 1).
   
  Hypothesis K_LITWIN : forall (m : mem) (a : Z) (s : list Z),
      glob_shzS m -> In (a, s) RoLitSAU.gz_ro_lits ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (Z.of_nat (length s) + 1).
   
  Hypothesis HGZE : @GzErrorCaseStmtSAU.gzerr_case_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                      sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV str_out
                      gz_defrep gz_infrep GZERROR_DEPTH_A LOCPS (fun _ err _ _ => err = ZIface.Z_MEM_ERROR).
  

  Hypothesis H_ROW332 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; GzInitPfAU.GZI_296] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  Hypothesis HFREE : @GzCloseCalleeSAU.free_spec_zSAU_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                       errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV
                       FREE_DEPTH_A.
  Hypothesis H_ROW520 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; GzInitPfAU.GZI_692] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  Hypothesis F8 : FREE_DEPTH_A mod 8 = 0.
  Hypothesis FPOS : 0 < FREE_DEPTH_A.
  Hypothesis H_ROW476 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; GzInitPfAU.GZI_496] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  Hypothesis H_ROW492 : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; GzInitPfAU.GZI_512] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  

  Hypothesis A_NONCL : forall (LBs : list ablock) (sp : Z) (X X' : Z -> Prop) (m m' : mem),
    apresS LBs sp X m m' -> (forall a, X a -> X' a \/ ~ aclientS LBs sp a) -> apresS LBs sp X' m m'.
  Hypothesis A_FRESH : forall (L0 L : alayout) (RNG0 RNG : footprint) (s0 s : astateA) (LBs LBs' : list ablock)
      (m0 m : mem) (k : ablk3) (sp a : Z),
    AHEAPS L0 RNG0 s0 LBs m0 -> AHEAPS L RNG s LBs' m -> In (GzCallAU.to_ablockS k) LBs' ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LBs a -> a < sp -> ~ aclientS LBs sp a.
  

  Hypothesis HRTMS : GzMemsetLawAU.GZA_RT_MEMSET rt_cellsS.
  Hypothesis M2224 : 2224 <= MEMSET_DEPTH_A.
  Hypothesis HDINITc : @GzDeflInitCallSAU.gz_deflateInit2_stmtSAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                         errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV
                         gz_defrep DEFL_DEPTH_A.
  Hypothesis D8 : DEFL_DEPTH_A mod 8 = 0.
  Hypothesis DPOS : 0 < DEFL_DEPTH_A.
  Hypothesis GZA_DCFG : forall L RNG s LBs m,
    AHEAPS L RNG s LBs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.dcfg_okA m.
  Hypothesis K_VERSH : forall (m : mem), glob_shzS m -> shz psegsAUS m AddrAUS.d_gzwrite____str__5 1.

  #[local] Abbreviation whA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Abbreviation wpostA :=
    (@GzWriteSAU.gz_w_postAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS DEPTH whA).
  #[local] Abbreviation lpinA := (GzCallAU.gz_locale_pinA psegsAUS LOCPS).

  Lemma gziA_route_null : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state),
    whA m d LBL p g -> gz_size g = 0 -> lpinA m tp ->
    call_preA DEPTH GzWriteSAU.GZINIT_TICKS_AU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    gziA_Q1 L RNG m d LB LBL FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B p (gz_want g)
      (None, d1) st1 RNG1 ms1 ->
    ImplA.implMDA RNG1
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                      (fun g1 => ZIface.sret (-1, g1))) d1)
      st1 (wpostA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d) ms1.
  Proof.
    intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL FK p g lo B d1 st1 RNG1 ms1
      HWH HSZ HLP Hpre HQ1.
    pose proof HWH as (HMD & Hrep & HHV & (WW & HNX) & HHEAP).
    pose proof WW as (WK & WX). pose proof WX as (XA & XB & XC).
    pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0).
    assert (HB0 : GzStateP.gz_bufs g = false) by (unfold GzStateP.gz_bufs; rewrite HSZ; reflexivity).
    destruct HQ1 as (m1 & MU1 & WM1 & MI1 & ST1 & FR1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                     & t3' & t4' & t5' & t6' & m2 & LBL1 & aa & EMS & CP & BK & LK & MR).
    cbn [fst snd] in CP, BK, LK, MR.
    destruct MR as (EA & ELB & ED1). subst aa LBL1.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    unfold GzWriteSAU.GZINIT_TICKS_AU in X9. unfold GzCallAU.GZA_PAGE in P9.
    pose proof (Gz_initKitSAU.gziA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A)
      as (DT & DF & DE & DD & DM).
    destruct (Gz_initKitSAU.gziA_entry AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                GZERROR_DEPTH_A MEMSET_DEPTH_A L1 L3 L4 L6 TPOS GzWriteSAU.GZINIT_TICKS_AU L RNG m st d LB LBL FK ra sp
                tp fc lo B p g Hpre Hrep HHEAP)
      as (MI & ST & LO112 & LOA & LD & SP16 & S47 & HML & FIMG & FSTK & SB & FPA & BLK & SEP & PB & HB).
    pose proof (@GzDpostSeqAU.atop_hmA rc) as HM.
    pose proof gziA_ra108 as (RA0 & RA2 & RA3).
     
    assert (EB1 : DState.d_blocks d1 = DState.d_blocks d) by (rewrite ED1; reflexivity).
    assert (ES32 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite ED1; reflexivity).
    assert (ECF : DState.d_cfg d1 = DState.d_cfg d) by (rewrite ED1; reflexivity).
    assert (ESY : DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d)) by (rewrite ED1; reflexivity).
    assert (EA1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1).
    { rewrite ED1. cbn [DState.d_alloc_n DState.sd_alloc_n]. rewrite DslBytes.m32_mod.
      apply Z.mod_small. unfold DslBytes.two32. lia. }
    assert (SWd1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))).
    { rewrite ESY. destruct (L1 _ _ _ _ _ _ P6) as (SC & _). exact (W_SYSWF m _ SC). }
    assert (ETK : GzOpenS.GZERROR_TICKS <= 7) by (unfold GzOpenS.GZERROR_TICKS; lia).
     
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK0).
    pose proof Hs as (ks & Hks & Aks & Sks).
    pose proof HHEAP as (HND & HIN & HID).
    assert (INs : In ks LBL).
    { assert (Hself : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
      destruct (HIN _ Hself) as (ks' & Hks' & INs). rewrite Hks in Hks'. injection Hks' as <-. exact INs. }
    destruct (Gz_initKitSAU.gziA_lblk AI L RNG (ModelA.psa_m st) LB LBL FK m ks P1 INs) as (INBs & KS1 & KS2 & KS3).
    rewrite Aks in KS1, KS2, KS3.
    assert (Hp0 : 0 < p) by lia.
     
    assert (CHG1 : chg (bv_unsigned sp - 96) (bv_unsigned sp) m m1)
      by exact (Gz_initKitSAU.gziA_chg_frame m m1 (bv_unsigned sp - 96) (bv_unsigned sp) ltac:(lia) MU1 WM1).
    assert (CHGL : chg lo (bv_unsigned sp) m m1)
      by exact (Gz_initKitSAU.gziA_chg_frame m m1 lo (bv_unsigned sp) ltac:(lia) MU1 WM1).
    assert (FR2 : rw_cells psegsAUS m2 (bv_unsigned sp - 96)
                    (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10)).
    { exact (Gz_initKitSAU.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
               RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW TMALLOC_DEPTH_A sp tp L RNG RNG1 LB LBL LBL FK
               (fun _ => False) lo B m1 m2 st1 d1 fc (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) CP X1
               ltac:(lia) ltac:(lia) ltac:(unfold GzInitPfAU.gzi_frame; cbn; lia) (fun a _ HF => HF) FR1). }
    pose proof (stk_of_rw_cells psegsAUS m2 (bv_unsigned sp - 96) _ FR2) as S2.
    replace (bv_unsigned sp - 96 + Z.of_nat (cells_size (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10))) with (bv_unsigned sp) in S2 by (unfold GzInitPfAU.gzi_frame; cbn; lia).
    assert (CP1 : call_postA DEPTH sp tp L RNG LB LBL FK (fun _ => False) lo m st1 d1 m2 LBL fc B RNG1).
    { exact (Gz_initKitSAU.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
               X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
               DEPTH GzWriteSAU.GZINIT_TICKS_AU TMALLOC_DEPTH_A L RNG m m1 m2 st d LB LBL FK ra sp tp fc fc lo B
               (fun _ => False) (fun _ => False) st1 d1 LBL RNG1 Hpre TPOS ltac:(lia) T8 LO112 CHG1 CP S2
               (fun a H => H) (fun a _ H => H)). }
    pose proof CP1 as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & _).
     
    destruct (Gz_initKitSAU.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                LP_XSYS E_ZAPART DEPTH GzWriteSAU.GZINIT_TICKS_AU DEPTH GzOpenS.GZERROR_TICKS L RNG RNG1 m st d LB LBL FK
                ra ra sp tp fc lo B (fun _ => False) st1 d1 m2 LBL fc Hpre HLP CP1 (fun a _ H => H)
                ltac:(lia) X3 ES32 ECF ltac:(lia) ltac:(lia))
      as (PRE2 & PIN2).
     
    pose proof (Gz_initKitSAU.gziA_blks_pos gz_defrep gz_infrep m _ p g Hrep IN0 OUT0 STR0) as POS.
    pose proof (F_AHEAP L RNG (ModelA.psa_m st) _ m m1 lo (bv_unsigned sp) P1 P9 S47 CHGL) as PA1.
    assert (Hrep1 : repA m1 (bmapA (DState.d_blocks d) LBL) p g)
      by exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m1 _ p g LBL lo (bv_unsigned sp)
                  (GzLeafKeepAU.gz_defrep_frame_of_keepA gz_defrep FDK)
                  (GzLeafKeepAU.gz_infrep_frame_of_keepA gz_infrep FIK)
                  Hrep HHEAP (fun k Hk => HB k (in_or_app _ _ _ (or_intror Hk))) ltac:(lia) (proj1 CHGL) (proj2 CHGL)).
    destruct (Gz_initKitSAU.gziA_rep_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA RATPA
                rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSAU.gziA_blksh AI) C_HEAP X_OFFH ID_EQ FDK FIK
                TMALLOC_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 96)) tp L RNG RNG1 (ModelA.psa_m st) LB LBL LBL FK
                (fun _ => False) lo m1 m2 st1 d d1 fc B p g PA1 CP X1 BK LK P2 Hrep1 HHEAP POS
                (fun _ _ _ _ _ _ H => H))
      as (Hrep2 & HHEAP2).
    rewrite EB1 in Hrep2, HHEAP2.
    pose proof Hrep2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q1 & q2 & q3
                         & q4 & Hs2 & Hc2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK2).
    destruct (Gz_initKitSAU.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG RNG1 LB LBL LBL FK (fun _ => False) lo m m2 st1 d1 fc B p
                (gz_self g) CP1 P15 ltac:(lia) ltac:(rewrite EB1; exact Hs2))
      as (FPA2 & FP02).
    pose proof FP02 as (FS1 & FSS1 & RIMG1 & RSH1).
    assert (CIN2 : rw_cells psegsAUS m2 (p + 48) [C8 (Z_to_bv 64 ia2)])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m2 p _ 9 1 Hc2).
     
    assert (HAM : forall b k, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k ->
                    amem_rng (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k)).
    { intros b k Hb Hk. destruct (HIN b Hb) as (k' & Hk' & INk). rewrite Hk in Hk'. injection Hk' as <-.
      exact (proj2 (proj2 (proj2 (Gz_initKitSAU.gziA_lblk AI L RNG (ModelA.psa_m st) LB LBL FK m k P1 INk)))). }
     
    assert (RP108 : ret_pc (Z_to_bv 64 GzInitPfAU.GZI_112) = Z_to_bv 64 GzInitPfAU.GZI_112)
      by (apply ret_pc_even; [lia | exact RA2]).
    rewrite RP108 in EMS. subst ms1.
    apply gziA_implMDA_prefix.
    apply (GzipInitFieldsAU.field_112AU RNG1 _ p 0 (bv_unsigned sp) m2 F fc (Z_to_bv 64 ia2) (Z_to_bv 64 GzInitPfAU.GZI_112)
             gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s8 s9 s10 s11 t3' t4' t5' t6' RIMG1 Q2 Hp0 BLK2
             FPA2 CIN2 ltac:(lia)).
    intros m3 MU3 WM3 MI3 BLK3 C3. split; [intros _ | intros NE; exfalso; lia].
    apply (GzInitPfAU.gzi_p252AU RNG1 _ p (bv_unsigned sp) m3); [exact RIMG1|].
    apply ExecF.evtF_done. cbv beta. unfold GzInitPfAU.gzi_ms.
     
    assert (Hrep3 : repA m3 (bmapA (DState.d_blocks d) LBL) p g)
      by exact (Gz_initKitSAU.gziA_rep_in0 gz_defrep gz_infrep FDK FIK m2 m3 _ p g Hrep2 IN0 OUT0 STR0 HB0 AV0 HAM MU3 WM3
                  C3).
    pose proof CP as ((_ & _ & ST2c & _) & _). rewrite unsigned_lit in ST2c by lia.
    assert (DJ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from [(p + 48, p + 56)] lo (bv_unsigned sp - lo)).
    { cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (ST3s : stk psegsAUS m3 lo (bv_unsigned sp)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAUS [(p + 48, p + 56)] m2 m3 lo (bv_unsigned sp) Q3 MU3 WM3).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (ST3c : stk psegsAUS m3 lo (bv_unsigned sp - 96)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAUS [(p + 48, p + 56)] m2 m3 lo (bv_unsigned sp - 96) ST2c MU3 WM3).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (CP2 : call_postA DEPTH sp tp L RNG1 LB LBL FK (fun a => p + 48 <= a < p + 56) lo m2 st1 d1 m3 LBL fc B RNG1).
    { apply (GzDpostSeqAU.gz_call_post_wrA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
               sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
               W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 L2 W_SYS W_ERRNO
               DEPTH GzOpenS.GZERROR_TICKS L RNG1 m2 m3 st1 d1 LB LBL FK ra sp tp fc lo B (bv_unsigned sp)
               (fun a => p + 48 <= a < p + 56) [(p + 48, p + 56)] PRE2 ltac:(lia) MU3 WM3); [| exact MI3 | exact ST3s].
      constructor; [| constructor]. cbn [fst snd]. right. split; [| intros a Ha; exact Ha].
      exists ks. split; [exact INBs|]. lia. }
     
    assert (HXL : forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ (p + 48 <= a < p + 56)).
    { intros a Hl Ha. apply (X_OFFL L RNG1 _ _ m2 (GzCallAU.to_ablockS ks) a Q5 INBs); [| rewrite <- X1; exact Hl].
      destruct ks as [[pk Ak] nk].
      cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in *. lia. }
    destruct (Gz_initKitSAU.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                LP_XSYS E_ZAPART DEPTH GzOpenS.GZERROR_TICKS DEPTH GzOpenS.GZERROR_TICKS L RNG1 RNG1 m2 st1 d1 LB LBL FK
                ra ra sp tp fc lo B (fun a => p + 48 <= a < p + 56) st1 d1 m3 LBL fc PRE2 PIN2 CP2 HXL
                ltac:(lia) X3 eq_refl eq_refl ltac:(lia) ltac:(lia))
      as (PRE3 & PIN3).
    pose proof PRE3 as [(R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & GL3 & R13 & R14 & R15 & R16) _].
    assert (RA252 : Z.of_nat 0 <= 0 /\ bv_unsigned (Z_to_bv 64 GzInitPfAU.GZI_272) mod 2 = 0).
    { split; [lia|]. rewrite unsigned_lit by (unfold GzInitPfAU.GZI_272; lia). unfold GzInitPfAU.GZI_272.
      vm_compute. reflexivity. }
    assert (PREe : call_preA GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG1 m3 st1 d1 LB LBL FK
                     (Z_to_bv 64 GzInitPfAU.GZI_272) (Z_to_bv 64 (bv_unsigned sp - 96)) tp fc lo B)
      by exact (Gz_initKitSAU.gziA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                  rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO DEPTH GzOpenS.GZERROR_TICKS
                  GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG1 m3 m3 st1 d1 LB LBL FK ra (Z_to_bv 64 GzInitPfAU.GZI_272)
                  sp tp fc lo B PRE3 EPOS ltac:(lia) LO112 ltac:(lia) (proj2 RA252)
                  (Gz_initKitSAU.gziA_chg_refl m3 _ _) MI3 ST3c).
     
    assert (HLIT : In (AddrAUS.d_gzwrite____str__4, GzWrite_m.MSG_OOM) RoLitSAU.gz_ro_lits)
      by (unfold RoLitSAU.gz_ro_lits; repeat (first [left; reflexivity | right])).
    assert (HXE : forall x, GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g x -> AddrAUS.img_hi <= x).
    { intros x Hx. destruct (Gz_initKitSAU.gziA_errx_blk _ LBL p g x HHEAP2 Hs2 Hx) as (k & INk & Hr & _).
      destruct (Gz_initKitSAU.gziA_lblk AI L RNG1 _ LB LBL FK m2 k Q5 INk) as (_ & K1 & _). lia. }
    destruct (GzErrLitPfAU.gz_err_lit_branchA sched_fp errno_addrA sys_fpA glob_shzS str_out K_SOR K_LITSH RNG1 m3 aclientS
                (GzCallAU.gz_blocksA LB LBL FK) (Z_to_bv 64 (bv_unsigned sp - 96)) tp AddrAUS.d_gzwrite____str__4
                GzWrite_m.MSG_OOM (bmapA (DState.d_blocks d) LBL) p g HLIT MI3 GL3 RIMG1 RSH1 HXE)
      as (MC1 & MC2 & MC3 & (slack & MS1 & MS2 & MS3 & MS4 & MS5)).
    assert (UM : bv_unsigned (Z_to_bv 64 AddrAUS.d_gzwrite____str__4) = AddrAUS.d_gzwrite____str__4)
      by (apply unsigned_lit; lia).
    assert (MATOP : AddrAUS.d_gzwrite____str__4 <= ATOP)
      by (unfold HIGHMEM_LO in *; lia).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
     
    pose proof (HGZE (Z_to_bv 64 GzInitPfAU.GZI_272) (Z_to_bv 64 (bv_unsigned sp - 96)) gp tp t0' t1' t2'
                  (Z_to_bv 64 p) (Z_to_bv 64 (p + 44)) (Z_to_bv 64 p) (Z_to_bv 64 (-4))
                  (Z_to_bv 64 AddrAUS.d_gzwrite____str__4) a3' a4' a5' a6' a7' s2 (Z_to_bv 64 (p + 48)) s4 s5
                  (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of p + 5)) s8 (Z_to_bv 64 (shadow_of p + 6)) s10 s11 t3' t4' t5' t6'
                  F fc L RNG1 m3 st1 d1 LB LBL FK p g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) lo B eq_refl UP Hp0
                  ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_MEM_ERROR; lia)) as KE.
    rewrite EB1 in KE.
    specialize (KE ltac:(cbn [GzErrorCaseStmtSAU.gzerr_msg_okA]; rewrite EB1, UM; split; [exact MC1|]; split; [exact MC2|]; split; [exact MATOP|];
                         split; [exact MC3|]; exists slack; split; [exact MS1|]; split; [exact MS2|];
                         split; [exact MS3|];
                         split; [unfold GzOpenSAU.gz_msg_roA; split; apply Z.leb_le; vm_compute; reflexivity|];
                         split; [exact (K_LITWIN m3 _ _ GL3 HLIT)|]; split; [exact MS4 | exact MS5])
                   XC Hrep3 HHEAP2 PIN3 PREe).
     
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) (gz_blks g) XA
                  (Permutation_refl _)) as RL3.
    specialize (RL3 ltac:(intros s Es b; injection Es as <-; apply GzWriteRunPf.req_okT_of_bool;
                          unfold gz_msg_size; unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in XC;
                          assert (MLEN : Z.of_nat (length GzWrite_m.MSG_OOM) <= 40)
                            by (vm_compute; intros HC; discriminate HC);
                          apply andb_true_intro; split; apply Z.leb_le; lia)).
    destruct (RL3 (ZHooksS.gs0 d1) SWd1) as (a3g & gh3 & es3 & E3 & LG3 & SC3x & CF3x & EV3 & TK3 & NT3 & _ & _ & SW3
                                             & HR3).
    destruct gh3 as [t3g sc3 cf3 sy3 er3 lg3]. cbn in SC3x, CF3x. subst sc3 cf3.
    refine (ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG1 gzst (Z * gzst) ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
              (fun a _ => ZIface.sret (-1, a)) d1 a3g t3g sy3 er3 lg3 (-1, a3g) t3g sy3 er3 [] st1 _ _ _ E3
              (fun l => eq_refl) KE _).
     
    intros d3 st3 RNG3 ms3 (F' & fc' & FREG & (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e
                                                & t3e & t4e & t5e & t6e & m4 & LBL3 & EMS4 & CPe & BKe & LKe & REP4
                                                & HEAP4 & LKP4)).
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG3 _ ZHooksD.G0 _ (-1, a3g) d3 st3);
      [reflexivity|].
    assert (RP252 : ret_pc (Z_to_bv 64 GzInitPfAU.GZI_272) = Z_to_bv 64 GzInitPfAU.GZI_272)
      by (apply ret_pc_even; unfold GzInitPfAU.GZI_272; [split|]; vm_compute; first [discriminate | reflexivity]).
    rewrite RP252 in EMS4. subst ms3.
     
    pose proof CPe as ((_ & MI4 & ST4c & _) & _). rewrite unsigned_lit in ST4c by lia.
    assert (FR3 : rw_cells psegsAUS m3 (bv_unsigned sp - 96)
                    (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 48, p + 56)] m2 m3 _ _ FR2 MU3 WM3).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. split; [right; lia | exact I]. }
    assert (XFR : forall a, bv_unsigned sp - 96 <= a < bv_unsigned sp ->
                    ~ GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g a).
    { intros a Ha Hx. destruct (Gz_initKitSAU.gziA_errx_blk _ LBL p g a HHEAP2 Hs2 Hx) as (k & INk & Hr & _).
      destruct (Gz_initKitSAU.gziA_lblk AI L RNG1 _ LB LBL FK m2 k Q5 INk) as (_ & _ & K2 & _). lia. }
    assert (FR4 : rw_cells psegsAUS m4 (bv_unsigned sp - 96)
                    (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10)).
    { exact (Gz_initKitSAU.gziA_frame_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
               RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW GZERROR_DEPTH_A sp tp L RNG1 RNG3 LB LBL LBL3
               FK (GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g) lo B m3 m4 st3 d3 fc'
               (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) CPe X1 ltac:(lia) ltac:(lia)
               ltac:(unfold GzInitPfAU.gzi_frame; cbn; lia) XFR FR3). }
    pose proof (stk_of_rw_cells psegsAUS m4 (bv_unsigned sp - 96) _ FR4) as S4.
    replace (bv_unsigned sp - 96 + Z.of_nat (cells_size (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10))) with (bv_unsigned sp) in S4 by (unfold GzInitPfAU.gzi_frame; cbn; lia).
    assert (STKA : amem_rng (bv_unsigned sp - DEPTH) DEPTH) by (unfold amem_rng; right; lia).
    assert (XSH : forall a, bv_unsigned sp - DEPTH <= a < bv_unsigned sp ->
                    ~ GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g (shadow_of a)).
    { intros a Ha Hx. destruct (Gz_initKitSAU.gziA_errx_blk _ LBL p g _ HHEAP2 Hs2 Hx) as (k & INk & Hr & _).
      destruct (Gz_initKitSAU.gziA_lblk AI L RNG1 _ LB LBL FK m2 k Q5 INk) as (_ & _ & _ & K3).
      exact (shadow_apart _ _ _ _ a STKA K3 ltac:(lia) Hr). }
    assert (CP4 : call_postA DEPTH sp tp L RNG1 LB LBL FK (GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g)
                    lo m3 st3 d3 m4 LBL3 fc' B RNG3).
    { exact (Gz_initKitSAU.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
               X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
               DEPTH GzOpenS.GZERROR_TICKS GZERROR_DEPTH_A L RNG1 m3 m3 m4 st1 d1 LB LBL FK ra sp tp fc fc' lo B
               _ _ st3 d3 LBL3 RNG3 PRE3 EPOS ltac:(lia) E8 LO112 (Gz_initKitSAU.gziA_chg_refl m3 _ _) CPe S4
               (fun a H => H) XSH). }
    destruct (Gz_initKitSAU.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG1 RNG3 LB LBL LBL3 FK _ lo m3 m4 st3 d3 fc' B p (gz_self a3g)
                CP4 FP02 ltac:(lia) ltac:(destruct REP4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                            & _ & _ & HsE & _); exact HsE))
      as (FPA4 & FP04).
    pose proof FP04 as (FS4 & _ & RIMG4 & _).
    apply (GzInitPfAU.gzi_p272AU RNG3 _ p (bv_unsigned sp) m4 F' fc'); [exact RIMG4|].
    apply (GzInitPfAU.gzi_epiAU RNG3 _ p (bv_unsigned sp) lo m4 F' fc' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10);
      [exact RIMG4 | exact (ExecF.rng_sub RNG3 lo _ (bv_unsigned sp - 96) 96 FS4 ltac:(lia) ltac:(lia))
      | exact MI4 | exact ST4c | lia | lia | exact FR4 |].
    intros ST4. apply ExecF.evtF_done. cbv beta.
     
    unfold GzWriteSAU.gz_w_postAU.
    exists t0e, t1e, t2e, a1e, a2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e, F', fc', m4, LBL3.
    split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
    split.
    { pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG1 LB LBL LBL
                    LBL FK _ _ lo B m m2 m3 st1 st1 d1 d1 fc fc CP1 CP2) as CP12.
      pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG3 LB LBL LBL
                    LBL3 FK _ _ lo B m m3 m4 st1 st3 d1 d3 fc fc' CP12 CP4) as CP124.
      eapply (Gz_initKitSAU.gziA_post_weaken AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS A_MONO); [exact CP124 |].
      intros a [[[] | Ha] | Hx]; [left; lia|].
      destruct (Gz_initKitSAU.gziA_errx_blk _ LBL p g a HHEAP2 Hs2 Hx) as (k & INk & Hr & [HcE | (b & Ho & Hb)]); [left; lia|].
      right. exists b, k. split; [change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Ho|].
      split; [| split; [exact Hb | exact Hr]].
      intros E. subst b. rewrite Hks in Hb. injection Hb as <-.
      pose proof (Hap (gz_self g) ks Ho Hks) as AP. clear - AP Aks Sks; lia. }
    split.
    { intros x e Hx. rewrite <- EB1 in Hx. destruct (BKe x e Hx) as [H | H]; [left; exact H | right].
      intros k Hk Hid a Ha. specialize (H k Hk Hid a Ha). try rewrite EB1 in H.
      destruct (Gz_initKitSAU.gziA_errx_blk _ LBL p g a HHEAP2 Hs2 H) as (k' & INk & Hr & [HcE | (b & Ho & Hb)]); [left; lia|].
      right. exists b, k'. split; [change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Ho|].
      split; [| split; [exact Hb | exact Hr]].
      intros E. subst b. rewrite Hks in Hb. injection Hb as <-.
      pose proof (Hap (gz_self g) ks Ho Hks) as AP. clear - AP Aks Sks; lia. }
    split.
    { intros x e k H1 H2 H3. rewrite <- EB1 in H1, H3. exact (LKe x e k H1 H2 H3). }
    destruct HR3 as (_ & alloc & EA3).
    pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) alloc WW) as W3.
    rewrite <- EA3 in W3. pose proof W3 as ((MD3 & _) & _).
    split; [exact MD3|]. split; [exact REP4|]. split; [rewrite EA3; exact HHV|].
    split; [| exact HEAP4]. split; [exact W3|].
    intros HS3. exfalso. apply HS3. rewrite EA3. exact HSZ.
  Qed.
End GzipInitNullAU.
