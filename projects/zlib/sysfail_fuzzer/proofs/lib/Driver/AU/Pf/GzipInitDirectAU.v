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

Section GzipInitDirectAU.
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

  Lemma gziA_route_dir : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state) (bi : N) (fi : Z -> Z),
    whA m d LBL p g -> gz_size g = 0 -> gz_direct g <> 0 -> lpinA m tp ->
    call_preA DEPTH GzWriteSAU.GZINIT_TICKS_AU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    gziA_Q1 L RNG m d LB LBL FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B p (gz_want g)
      (Some (bi, fi), d1) st1 RNG1 ms1 ->
    ImplA.implMDA RNG1
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun _ => ZIface.sret (0, gz_set_size (gz_want g)
                                     (gz_set_next_in (GpAt 0)
                                        (gz_set_in (Some (bi, GzWrite_m.fresh_bytes fi (2 * gz_want g))) g)))) d1)
      st1 (wpostA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d) ms1.
  Proof.
    intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL FK p g lo B d1 st1 RNG1 ms1 bi fi
      HWH HSZ HD0 HLP Hpre HQ1.
    pose proof HWH as (HMD & Hrep & HHV & (WW & HNX) & HHEAP).
    pose proof WW as (WK & WX).
    pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0).
    assert (DIR1 : gz_direct g = 1) by (destruct WDR as [E | E]; [contradiction | exact E]).
    destruct HQ1 as (m1 & MU1 & WM1 & MI1 & ST1 & FR1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                     & t3' & t4' & t5' & t6' & m2 & LBL1 & aa & EMS & CP & BK & LK & MR).
    cbn [fst snd] in CP, BK, LK, MR.
    destruct MR as (Ebi & Efi & AA0 & AA8 & k & junk & ELB & EKA & EKS & ED1 & CBK2 & SHK2). subst LBL1.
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
    pose proof (@ATOP_hi rc) as AHI.
    assert (E47 : 2 ^ 47 = 140737488355328) by reflexivity.
    assert (E64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
    pose proof gziA_ra108 as (RA0 & RA2 & RA3).
     
    assert (EB1 : DState.d_blocks d1 = (bi, (fst (fst k), 2 * gz_want g)) :: DState.d_blocks d)
      by (rewrite ED1; reflexivity).
    assert (ES32 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite ED1; reflexivity).
    assert (ECF : DState.d_cfg d1 = DState.d_cfg d) by (rewrite ED1; reflexivity).
    assert (EA1 : DState.d_alloc_n d1 = DState.d_alloc_n d + 1).
    { rewrite ED1. cbn [DState.d_alloc_n DState.sd_alloc_n]. rewrite DslBytes.m32_mod.
      apply Z.mod_small. unfold DslBytes.two32. lia. }
    assert (FRB : ~ In bi (map fst (DState.d_blocks d))).
    { intros Hin. apply in_map_iff in Hin as (x & Ex & Hx). pose proof X11 as (FA & _).
      rewrite Forall_forall in FA. specialize (FA x Hx). rewrite Ex, Ebi in FA. rewrite Z2N.id in FA by lia. lia. }
     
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
               RATPA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW TMALLOC_DEPTH_A sp tp L RNG RNG1 LB LBL
               (k :: LBL) FK (fun _ => False) lo B m1 m2 st1 d1 fc
               (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) CP X1
               ltac:(lia) ltac:(lia) ltac:(unfold GzInitPfAU.gzi_frame; cbn; lia) (fun a _ HF => HF) FR1). }
    pose proof (stk_of_rw_cells psegsAUS m2 (bv_unsigned sp - 96) _ FR2) as S2.
    replace (bv_unsigned sp - 96 + Z.of_nat (cells_size (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10))) with (bv_unsigned sp) in S2 by (unfold GzInitPfAU.gzi_frame; cbn; lia).
    assert (CP1 : call_postA DEPTH sp tp L RNG LB LBL FK (fun _ => False) lo m st1 d1 m2 (k :: LBL) fc B RNG1).
    { exact (Gz_initKitSAU.gziA_post_back AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L3 L5 C_APRES C_STKSH
               X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO
               DEPTH GzWriteSAU.GZINIT_TICKS_AU TMALLOC_DEPTH_A L RNG m m1 m2 st d LB LBL FK ra sp tp fc fc lo B
               (fun _ => False) (fun _ => False) st1 d1 (k :: LBL) RNG1 Hpre TPOS ltac:(lia) T8 LO112 CHG1 CP S2
               (fun a H => H) (fun a _ H => H)). }
    pose proof CP1 as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & _).
     
    destruct (Gz_initKitSAU.gziA_pre_next AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES
                LP_XSYS E_ZAPART DEPTH GzWriteSAU.GZINIT_TICKS_AU DEPTH 0 L RNG RNG1 m st d LB LBL FK
                ra ra sp tp fc lo B (fun _ => False) st1 d1 m2 (k :: LBL) fc Hpre HLP CP1 (fun a _ H => H)
                ltac:(lia) X3 ES32 ECF ltac:(lia) ltac:(lia))
      as (PRE2 & PIN2).
     
    destruct (Gz_initKitSAU.gziA_new_apart AI L3 L RNG1 (ModelA.psa_m st1) LB LBL FK m2 k ks Q5 INs) as (IDK & KAP0 & KB0 & KB1).
    rewrite EKA, EKS, Aks in KAP0. rewrite EKA in KB0. rewrite EKA, EKS in KB1.
    assert (KAP : aa + 2 * gz_want g <= p \/ p + 248 <= aa) by (clear - KAP0 Sks; lia).
     
    pose proof (Gz_initKitSAU.gziA_blks_pos gz_defrep gz_infrep m _ p g Hrep IN0 OUT0 STR0) as POS.
    pose proof (F_AHEAP L RNG (ModelA.psa_m st) _ m m1 lo (bv_unsigned sp) P1 P9 S47 CHGL) as PA1.
    assert (Hrep1 : repA m1 (bmapA (DState.d_blocks d) LBL) p g)
      by exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m1 _ p g LBL lo (bv_unsigned sp)
                  (GzLeafKeepAU.gz_defrep_frame_of_keepA gz_defrep FDK)
                  (GzLeafKeepAU.gz_infrep_frame_of_keepA gz_infrep FIK)
                  Hrep HHEAP (fun k0 Hk => HB k0 (in_or_app _ _ _ (or_intror Hk))) ltac:(lia) (proj1 CHGL) (proj2 CHGL)).
    destruct (Gz_initKitSAU.gziA_rep_keep AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA RATPA
                rt_cellsS glob_shzS aclientS gz_defrep gz_infrep L3 C_APRES (Gz_initKitSAU.gziA_blksh AI) C_HEAP X_OFFH ID_EQ FDK FIK
                TMALLOC_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 96)) tp L RNG RNG1 (ModelA.psa_m st) LB LBL (k :: LBL) FK
                (fun _ => False) lo m1 m2 st1 d d1 fc B p g PA1 CP X1 BK LK P2 Hrep1 HHEAP POS
                (fun _ _ _ _ _ _ H => H))
      as (Hrep2 & HHEAP2).
    rewrite EB1 in Hrep2, HHEAP2.
    pose proof Hrep2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q1 & q2 & q3
                         & q4 & Hs2 & Hc2 & HQ1 & HQ2 & HQ3 & HQ4 & Hrg2 & Hrest2 & Hbf2 & Hmd2 & Hap2 & BLK2).
    destruct (Gz_initKitSAU.gziA_fp_after AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS L3 L4 DEPTH sp tp L RNG RNG1 LB LBL (k :: LBL) FK (fun _ => False) lo m m2 st1 d1 fc B
                p (gz_self g) CP1 P15 ltac:(lia) ltac:(rewrite EB1; exact Hs2))
      as (FPA2 & FP02).
    pose proof FP02 as (FS1 & FSS1 & RIMG1 & RSH1).
     
    assert (HAM : forall b k0, In b (gz_blks g) -> bmapA (DState.d_blocks d) LBL b = Some k0 ->
                    amem_rng (LibBlkMapA.ab3_addr k0) (LibBlkMapA.ab3_size k0)).
    { intros b k0 Hb Hk. destruct (HIN b Hb) as (k' & Hk' & INk). rewrite Hk in Hk'. injection Hk' as <-.
      exact (proj2 (proj2 (proj2 (Gz_initKitSAU.gziA_lblk AI L RNG (ModelA.psa_m st) LB LBL FK m k0 P1 INk)))). }
    assert (NBI : forall b, In b (gz_blks g) -> b <> bi).
    { intros b Hb ->. destruct (HIN bi Hb) as (k0 & Hk0 & _). exact (FRB (Gz_initKitSAU.gziA_bmap_in _ _ _ _ Hk0)). }
    assert (AMB2 : forall b k0, In b (gz_blks g) ->
                     bmapA ((bi, (fst (fst k), 2 * gz_want g)) :: DState.d_blocks d) (k :: LBL) b = Some k0 ->
                     amem_rng (LibBlkMapA.ab3_addr k0) (LibBlkMapA.ab3_size k0)).
    { intros b k0 Hb Hk0. rewrite Gz_initKitSAU.gziA_bmap_old in Hk0 by exact (NBI b Hb). exact (HAM b k0 Hb Hk0). }
    pose proof (Gz_initKitSAU.gziA_blks_pos gz_defrep gz_infrep m2 _ p g Hrep2 IN0 OUT0 STR0) as POS2.
     
    assert (CIN2 : rw_cells psegsAUS m2 (p + 48) [C8 (Z_to_bv 64 ia2)])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m2 p _ 9 1 Hc2).
    assert (CDI2 : rw_cells psegsAUS m2 (p + 64) [C4 (Z_to_bv 64 (gz_direct g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m2 p _ 11 1 Hc2).
    assert (CWT2 : rw_cells psegsAUS m2 (p + 44) [C4 (Z_to_bv 64 (gz_want g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m2 p _ 8 1 Hc2).
    assert (CSZ2 : exists sz0, rw_cells psegsAUS m2 (p + 40) [C4 sz0])
      by (eexists; exact (GzqRepCellsP.rw_cells_slice psegsAUS m2 p _ 7 1 Hc2)).
    destruct CSZ2 as (sz0 & CSZ2).
    assert (CNI2 : exists ni0, rw_cells psegsAUS m2 (p + 136) [C8 ni0])
      by (eexists; exact (GzqRepCellsP.rw_cells_slice psegsAUS m2 p _ 26 1 Hc2)).
    destruct CNI2 as (ni0 & CNI2).
     
    assert (RP108 : ret_pc (Z_to_bv 64 GzInitPfAU.GZI_112) = Z_to_bv 64 GzInitPfAU.GZI_112)
      by (apply ret_pc_even; [lia | exact RA2]).
    rewrite RP108 in EMS. subst ms1.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _
             (0, gz_set_size (gz_want g) (gz_set_next_in (GpAt 0)
                   (gz_set_in (Some (bi, GzWrite_m.fresh_bytes fi (2 * gz_want g))) g))) d1 st1);
      [reflexivity|].
     
    apply (GzipInitFieldsAU.field_112AU RNG1 _ p aa (bv_unsigned sp) m2 F fc (Z_to_bv 64 ia2) (Z_to_bv 64 GzInitPfAU.GZI_112)
             gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s8 s9 s10 s11 t3' t4' t5' t6' RIMG1 Q2 Hp0 BLK2
             FPA2 CIN2 ltac:(lia)).
    intros m3 MU3 WM3 MI3 BLK3 C3. split; [intros E; exfalso; lia | intros _].
    assert (CDI3 : rw_cells psegsAUS m3 (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 48, p + 56)] m2 m3 _ _ CDI2 MU3 WM3). cbn. repeat split; lia. }
    assert (CWT3 : rw_cells psegsAUS m3 (p + 44) [C4 (Z_to_bv 64 (gz_want g))]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 48, p + 56)] m2 m3 _ _ CWT2 MU3 WM3). cbn. repeat split; lia. }
    assert (CSZ3 : rw_cells psegsAUS m3 (p + 40) [C4 sz0]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 48, p + 56)] m2 m3 _ _ CSZ2 MU3 WM3). cbn. repeat split; lia. }
    assert (CNI3 : rw_cells psegsAUS m3 (p + 136) [C8 ni0]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 48, p + 56)] m2 m3 _ _ CNI2 MU3 WM3). cbn. repeat split; lia. }
    apply (GzInitPfAU.gzi_p140AU RNG1 _ p (gz_direct g) (bv_unsigned sp) m3);
      [exact RIMG1 | exact Hp0 | exact BLK3 | exact FPA2 | exact CDI3 | lia | intros E; exfalso; lia |].
    intros _ y10.
    apply (GzipInitFieldsAU.field_172AU RNG1 _ p (gz_want g) (gz_direct g) (bv_unsigned sp) m3 F fc ni0 sz0);
      [exact RIMG1 | exact MI3 | exact Hp0 | exact BLK3 | exact FPA2 | exact CNI3 | exact CWT3 | lia | exact CSZ3 | exact CDI3 | lia |].
    intros m4 MU4 WM4 MI4 BLK4 C136 CWT4 C40 CDI4. split; [intro E; exfalso; lia|]. intros _ v12.
     
    assert (MU24 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p + 48, p + 56); (p + 136, p + 144); (p + 40, p + 44)] m2 m4).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_trans [(p + 48, p + 56); (p + 136, p + 144); (p + 40, p + 44)] m2 m3 m4).
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_weaken [(p + 48, p + 56)] _ m2 m3); [| exact MU3].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.sub_fp. intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hx |- *. clear - Hx. tauto.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_weaken [(p + 136, p + 144); (p + 40, p + 44)] _ m3 m4); [| exact MU4].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.sub_fp. intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hx |- *. clear - Hx. tauto. }
    assert (WM24 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m2 m4) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_trans psegsAUS m2 m3 m4 WM3 WM4).
    assert (C48 : rw_cells psegsAUS m4 (p + 48) [C8 (Z_to_bv 64 aa)]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS [(p + 136, p + 144); (p + 40, p + 44)] m3 m4 _ _ C3 MU4 WM4).
      cbn. repeat split; lia. }
    assert (CS : Z.of_nat (cells_size [CB (Z.to_nat (2 * gz_want g)) junk]) = 2 * gz_want g)
      by (first [cbn [cells_size csize]; lia | cbn; lia | simpl; lia]).
    assert (CBK4 : rw_cells psegsAUS m4 aa [CB (Z.to_nat (2 * gz_want g)) junk]).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS _ m2 m4 _ _ CBK2 MU24 WM24). rewrite CS.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; lia. }
    assert (SHE : forall x, aa <= x < aa + 2 * gz_want g -> m4 (wa (shadow_of x)) = m2 (wa (shadow_of x))).
    { intros x Hx. pose proof SHK2 as (_ & AMN). pose proof BLK2 as (_ & _ & RVp). apply MU24.
      assert (BX : 0 <= shadow_of x < 2 ^ 64).
      { clear - AMN Hx. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. assert (E47' : 2 ^ 47 = 140737488355328) by reflexivity.
        assert (E64' : 2 ^ 64 = 18446744073709551616) by reflexivity. Z.div_mod_to_equations. lia. }
      rewrite wa_unsigned by lia.
      apply (Gz_initKitSAU.gziA_outside_of (fun y => p <= y < p + 248) _ _).
      - repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros y Hy; lia.
      - intros HH. apply (shadow_apart aa (2 * gz_want g) p 248 x AMN RVp Hx). lia. }
    assert (SHK4 : GzLeafStateAU.blk_shA m4 aa (2 * gz_want g))
      by exact (GzLeafStateAU.blk_shA_agree m2 m4 aa (2 * gz_want g) ltac:(lia) SHK2 (SHE aa ltac:(lia)) SHE).
    assert (AG : forall a, p <= a < p + 248 -> ~ (p + 40 <= a < p + 44) -> ~ (p + 48 <= a < p + 56) ->
                   ~ (p + 136 <= a < p + 144) -> m4 (wa a) = m2 (wa a)).
    { intros a Ha N1 N2 N3. apply MU24. rewrite wa_unsigned by lia. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside].
      clear - N1 N2 N3. tauto. }
    assert (WIN : Forall (fun iv => forall x, fst iv <= x < snd iv -> GzStateP.gz_state_w p x)
                    [(p + 48, p + 56); (p + 136, p + 144); (p + 40, p + 44)]).
    { repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros x Hx; unfold GzStateP.gz_state_w; lia. }
    assert (STW : GzLeafRebuildAU.gz_stw_keepA (bmapA ((bi, (fst (fst k), 2 * gz_want g)) :: DState.d_blocks d) (k :: LBL))
                    p g m2 m4)
      by exact (Gz_initKitSAU.gziA_stw_keep_store gz_defrep gz_infrep m2 m4 _ p g _ Hrep2 AMB2 POS2 MU24 WIN).
    assert (REST4 : GzLeafStateAU.gzrestA gz_defrep gz_infrep m4
                      (bmapA ((bi, (fst (fst k), 2 * gz_want g)) :: DState.d_blocks d) (k :: LBL)) p g pa2 ma2 ia2 oa2)
      by exact (GzLeafRebuildAU.gzrestA_munch_fp_L gz_defrep gz_infrep m2 m4 _ _ p g pa2 ma2 ia2 oa2
                  (GzLeafKeepAU.gz_defrep_frame_of_keepA gz_defrep FDK)
                  (GzLeafKeepAU.gz_infrep_frame_of_keepA gz_infrep FIK)
                  Hrest2 Hap2 WM24 (fun _ _ => eq_refl) STW).
     
    pose proof CP as ((_ & _ & ST2c & _) & _). rewrite unsigned_lit in ST2c by lia.
    assert (ST4c : stk psegsAUS m4 lo (bv_unsigned sp - 96)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAUS _ m2 m4 lo (bv_unsigned sp - 96) ST2c MU24 WM24).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat (split; [right; lia |]). exact I. }
    assert (ST4s : stk psegsAUS m4 lo (bv_unsigned sp)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAUS _ m2 m4 lo (bv_unsigned sp) Q3 MU24 WM24).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat (split; [right; lia |]). exact I. }
    assert (FR4 : rw_cells psegsAUS m4 (bv_unsigned sp - 96)
                    (GzInitPfAU.gzi_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS _ m2 m4 _ _ FR2 MU24 WM24).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat (split; [right; lia |]). exact I. }
     
    assert (INB2 : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB (k :: LBL) FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. right. exact INs. }
    assert (CP2 : call_postA DEPTH sp tp L RNG1 LB (k :: LBL) FK
                    (fun a => (p + 48 <= a < p + 56) \/ (p + 136 <= a < p + 144) \/ (p + 40 <= a < p + 44))
                    lo m2 st1 d1 m4 (k :: LBL) fc B RNG1).
    { apply (GzDpostSeqAU.gz_call_post_wrA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
               sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
               W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 L2 W_SYS W_ERRNO
               DEPTH 0 L RNG1 m2 m4 st1 d1 LB (k :: LBL) FK ra sp tp fc lo B (bv_unsigned sp)
               _ [(p + 48, p + 56); (p + 136, p + 144); (p + 40, p + 44)] PRE2 ltac:(lia) MU24 WM24);
        [| exact MI4 | exact ST4s].
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; right;
        (split; [exists ks; split; [exact INB2 | lia] | intros a Ha; lia]). }
     
    apply (GzInitPfAU.gzi_epiAU RNG1 _ p (bv_unsigned sp) lo m4 F fc ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10);
      [exact RIMG1 | exact (ExecF.rng_sub RNG1 lo _ (bv_unsigned sp - 96) 96 FS1 ltac:(lia) ltac:(lia))
      | exact MI4 | exact ST4c | lia | lia | exact FR4 |].
    intros ST4. apply ExecF.evtF_done. cbv beta.
     
    unfold GzWriteSAU.gz_w_postAU.
    do 18 eexists.
    split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
    split.
    { pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST DEPTH sp tp L RNG RNG1 RNG1 LB LBL
                    (k :: LBL) (k :: LBL) FK _ _ lo B m m2 m4 st1 st1 d1 d1 fc fc CP1 CP2) as CP12.
      eapply (Gz_initKitSAU.gziA_post_weaken AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS A_MONO); [exact CP12 |].
      intros a [[] | Ha]. left. lia. }
    split.
    { intros x e Hx. destruct (BK x e Hx) as [H | H]; [left; exact H | right].
      intros k0 Hk0 Hid a Ha. exfalso. exact (H k0 Hk0 Hid a Ha). }
    split; [exact LK|].
    exact (Gz_initKitSAU.gziA_whandle_dir gz_defrep gz_infrep m2 m4 d d1 LBL k p aa (gz_want g) g bi fi junk
             pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4
             eq_refl HMD HHV WW HSZ HD0 HHEAP Hs HQ1 HQ2 HQ3 HQ4 Hrg REST4 Hap Hc2 WM24 AG C40 C48 C136 CBK4 SHK4 BLK4
             EB1 FRB IDK EKA EKS KAP).
  Qed.
End GzipInitDirectAU.
