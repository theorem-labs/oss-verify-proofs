(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PublicWriteFrameA GzErrWhinvPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA LocPin0InstSA PinnedSequenceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseStmtSA.

From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzReadSA ZliftSKitA GzWriteDSA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzRdOpsNrPfA GzAvailIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteLeafPfA GzWriteFPfA GzWriteIdleWalk2A GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzDpostSeqA ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteIdlePf2A GzWriteIdleWalkA GzWriteWPreWalkA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallA.gz_stk_chgA psegsAS).

#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section GzWriteW0A.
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
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation repA := (GzStateA.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation ahandleA := (GzWriteSA.gz_ahandleA gz_defrep gz_infrep gz_rhinv).
  #[local] Abbreviation w_postA :=
    (@GzWriteSA.gz_w_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS).
  #[local] Abbreviation GZFD :=
    (GzWriteSA.GZWRITEF_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).

  Hypothesis HDF : GzWriteDSA.GZWRITEF_FRAME_A <= GZFD.
  
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallA.GZA_APRES_STK rc psegsAS apresS.
  Hypothesis L6 : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.
  Hypothesis FDH : GzStateA.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzStateA.GZA_INFREP_HEAP_FRAME gz_infrep.
  Variable LOCPS : Z.
  Variable str_out : Z -> Z -> Prop.
  #[local] Abbreviation lpinA := (GzipRuntimePinA.pin psegsAS LOCPS).
  #[local] Abbreviation lfpA := (GzipRuntimePinA.region LOCPS).
  #[local] Abbreviation xsysA := (GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation blocksA := GzCallA.gz_blocksA.
  #[local] Abbreviation cpostA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation errxA := GzOpenSA.gz_error_xA.
  #[local] Notation gzwi_err_cellsA := (GzWriteIdlePf2A.gzwi_err_cellsA gz_defrep gz_infrep).

  Hypothesis HGEP : 0 < GZERROR_DEPTH_A.
  Hypothesis HGE8 : GZERROR_DEPTH_A mod 8 = 0.
  
  Hypothesis HDW : GzWriteDSA.GZWRITE_FRAME_A
                   <= GzWriteSA.GZWRITE_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                        GZERROR_DEPTH_A MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A.
  
  Hypothesis K_SPUSH : GzCallA.GZA_SYS_PUSH psegsAS sys_preA.
  Hypothesis K_EPUSH : GzCallA.GZA_ERRNO_PUSH errno_preA.
  Hypothesis K_LPF : @GzipRuntimePinA.stack_law rc psegsAS RATPA LOCPS.
  Hypothesis K_AHF : @GzCallA.GZA_AHEAP_FRAME rc psegsAS AHEAPS.
  Hypothesis K_RXF : @GzCallA.GZA_RAUXV_FRAME rc psegsAS rauxv_okA.
  Hypothesis K_SCF : @GzCallA.GZA_SCHED_FRAME rc psegsAS sched_rep.
  Hypothesis K_RTF : @GzCallA.GZA_RT_FRAME rc psegsAS rt_cellsS.
  Hypothesis K_GLF : @GzCallA.GZA_GLOB_FRAME rc psegsAS glob_shzS.
  Hypothesis K_SWR : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis K_EWR : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis K_TR : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis K_MO : GzCallA.GZA_APRES_MONO apresS.
  Hypothesis K_AL : GzCallA.GZA_APRES_LIST apresS.
  Hypothesis K_CL : GzCallA.GZA_APRES_CLIENT psegsAS apresS aclientS.
  Hypothesis K_CSH : GzCallA.GZA_ACLIENT_STKSH aclientS.
  Hypothesis K_CA : GzCallA.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis K_XOS : @GzCallA.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis K_SN : GzCallA.GZA_SYS_NEXT psegsAS sys_preA sys_cellsA.
  Hypothesis K_EN : GzCallA.GZA_ERRNO_NEXT psegsAS errno_preA errno_addrA.
  Hypothesis K_LPA : GzipRuntimePinA.call_law psegsAS apresS RATPA LOCPS.
  Hypothesis K_LPX : GzipRuntimePinA.controls_law sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis K_EZ : @GzCallA.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  
  Hypothesis K_XB : @GzCallA.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  
  Hypothesis K_OSH : GzCallA.GZA_AHEAP_OFF_SHADOW AHEAPS.
  
  Hypothesis K_OLOC : GzipRuntimePinA.heap_law AHEAPS RATPA LOCPS.
  
  Hypothesis K_CH : GzCallA.GZA_ACLIENT_HEAP aclientS.
  
  Hypothesis K_BEQ : GzCallA.GZA_AHEAP_BLK_EQ AHEAPS.
  
  Hypothesis K_OXS : GzCallA.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  
  Hypothesis K_IDEQ : GzCallA.GZA_AHEAP_ID_EQ AHEAPS.
  
  Hypothesis HGE : @GzErrorCaseStmtSA.gzerr_case_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                     sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV
                     str_out gz_defrep gz_infrep GZERROR_DEPTH_A LOCPS (fun g _ msg _=>msg=None).

  #[local] Notation w0_impl_evtA := (PublicWriteFrameA.w0_impl_evtA).
  #[local] Notation w0_freed_inA := (PublicWriteFrameA.w0_freed_inA).
  #[local] Notation w0_freed_not_inA := (PublicWriteFrameA.w0_freed_not_inA).
  #[local] Notation w0_bmap_lookupA := (PublicWriteFrameA.w0_bmap_lookupA).
  #[local] Notation w0_self_blkA := (PublicWriteFrameA.w0_self_blkA gz_defrep gz_infrep).
  #[local] Notation w0_errx_blkA := (PublicWriteFrameA.w0_errx_blkA gz_defrep gz_infrep).
  #[local] Notation w0_errx_fpA := (PublicWriteFrameA.w0_errx_fpA).

  Theorem gzwrite_w0_specA :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> bv_unsigned a1 = buf -> bv_unsigned a2 = 0 ->
      ahandleA m d LBL p g -> gz_mode g = GZ_WRITE -> (gz_err g = ZIface.Z_OK \/ gz_again g <> 0) ->
      lpinA m tp ->
      call_preA GZFD GzWriteSA.GZWRITEF_TICKS_A AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzWriteSA.gzwrite_zA RESV g buf src 0 d) st
        (w_postA GZFD ahandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzwrite) fc None m (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf src lo B Ha0 P0 Ha1 Ha2 HAH HM HEA PIN Hpre.
    destruct HAH as ((Hrep & HRD & HWR) & HIH).
    destruct (HWR HM) as (HH & HWI).
    destruct HWI as (HWK & HWC).
    pose proof HWK as (HWOK & (HMEM & _ & HPATH)).
    pose proof (GzWriteIdlePfA.gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    destruct (GzWriteIdlePfA.gzwi_cellsA gz_defrep gz_infrep m _ p g Hrep) as (CMD & _ & BK & RG & _).
    rewrite HM in CMD.
    assert (ERR : - 2 ^ 31 <= gz_err g < 2 ^ 31).
    { unfold gz_ranges in RG.
      destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RE & _).
      unfold gz_s32 in RE. exact RE. }
    pose proof (USpTac.sx32_small (gz_err g) ERR) as HE.
    pose proof HDF as HK. unfold GzWriteDSA.GZWRITEF_FRAME_A in HK.
    destruct (GzAvailIdlePfA.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZFD GzWriteSA.GZWRITEF_TICKS_A 32 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:(lia) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfA.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    unfold GzRdOpsNrLeafPfA.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
    assert (AGR : 0 <= gz_again g < 2 ^ 31).
    { destruct HWOK as (_ & _ & _ & _ & _ & HA01 & _). destruct HA01 as [E | E]; rewrite E; lia. }
    assert (SZR0 : 0 <= gz_size g < 2 ^ 31).
    { pose proof RG as RG4. unfold gz_ranges in RG4. destruct RG4 as (_ & _ & _ & _ & RS4 & _). unfold gz_u32 in RS4.
      pose proof HWOK as WOK. unfold GzWrite_m.gz_wok in WOK.
      destruct WOK as (_ & W2 & W3 & _ & _ & _ & _ & _ & _ & WS).
      destruct (Z.eq_dec (gz_size g) 0) as [E | E]; [clear - E; lia |].
      assert (EW : gz_size g = gz_want g) by exact (proj1 (WS E)).
      clear - EW W2 W3 RS4. lia. }
    pose proof Hpre as [(AH0 & _ & _ & _ & _ & _ & _ & _ & PG0 & _) (XTP & _ & _ & _ & _ & _ & _ & _ & XTK & _)].
    subst tp.
    unfold GzWriteSA.gzwrite_zA.
    pose proof Ha0 as Ha0'. pose proof Ha2 as Ha2'.
    pose proof (GzWriteLeafPfA.gzw_word_of_unsigned a0 p Ha0) as E0. subst a0.
    pose proof (GzWriteLeafPfA.gzw_word_of_unsigned a2 0 Ha2) as E2. subst a2.
    pose proof (GzWriteLeafPfA.gzw_word_of_unsigned a1 buf Ha1) as E1. subst a1.
    pose proof (GzWriteLeafPfA.gzw_word_of_unsigned sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz in *.
    subst sp.
    assert (CELLS : forall m' : mem, Frame.munch [(spz - 32, spz)] m m' -> Frame.wmono psegsAS m m' ->
              gz_blkA m' p /\ rw_cells psegsAS m' (p + 120) [C4 (Z_to_bv 64 (gz_err g))]
              /\ rw_cells psegsAS m' (p + 76) [C4 (Z_to_bv 64 (gz_again g))]).
    { intros m' MU WM.
      assert (CHG : chg lo spz m m').
      { split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. }
      destruct (GzRdOpsNrPfA.nr_reppostA gz_defrep gz_infrep FDH FIH m m' _ p g (LB ++ LBL) lo spz
                  Hrep HIH2 HB HP0 HPB HA CHG) as (Hrep' & _).
      destruct (gzwi_err_cellsA m' _ p g Hrep') as (CE & CA & BK').
      exact (conj BK' (conj CE CA)). }
    eapply w0_impl_evtA.
    { exact (GzWriteWPreWalkA.gzwrite_w_pre_walkA RNG p (gz_err g) (gz_again g) spz lo m F fc
               (Z_to_bv 64 (gz_err g))
               ra gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 s1 (wz buf) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6
               MI ST G1 G2 G3 G4 RIMG RSTK P0 CMD SB BK FB APART CELLS HE ERR AGR HEA). }
    intros ms' (y13 & y14 & y15 & m1 & -> & MU & WM & MI1 & ST1 & FR1).
    unfold GzWriteFPfA.gzf_any.
    
    assert (CHG1 : chg (spz - 32) spz m m1).
    { split; [exact WM |]. intros x Hx. apply MU. split; [exact Hx | exact I]. }
    assert (CHGL : chg lo spz m m1).
    { split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. }
    destruct (GzRdOpsNrPfA.nr_reppostA gz_defrep gz_infrep FDH FIH m m1 _ p g (LB ++ LBL) lo spz
                Hrep HIH2 HB HP0 HPB HA CHGL) as (Hrep1 & HWI1').
    pose proof (HWI1' (conj HWK HWC)) as (_ & HWC1).
    assert (SPV : bv_unsigned (Z_to_bv 64 spz) = spz) by (symmetry; exact Espz).
    assert (SPKV : bv_unsigned (wz (spz - 32)) = spz - 32) by (apply unsigned_lit; lia).
    assert (SP8 : (spz - 32) mod 8 = 0) by (clear - G2; Z.div_mod_to_equations; lia).
    assert (SPG8 : (spz - 32 - GZERROR_DEPTH_A) mod 8 = 0) by (clear - G2 HGE8; Z.div_mod_to_equations; lia).
    assert (RAEV : bv_unsigned (wz GzWriteFPfA.GZF_152) mod 2 = 0) by (vm_compute; reflexivity).
    assert (RAEV2 : bv_unsigned (wz GzWriteFPfA.GZF_172) mod 2 = 0) by (vm_compute; reflexivity).
    assert (DKP : GZERROR_DEPTH_A <= GZFD - 32 /\ GzWriteDSA.GZWRITE_FRAME_A <= GZFD - 32).
    { unfold GzWriteSA.GZWRITEF_DEPTH_A, GzWriteDSA.GZWRITEF_FRAME_A. clear - HDW. lia. }
    destruct DKP as (DK1 & DK2).
    assert (PUSH := GzDpostSeqA.gz_call_pre_pushA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                      sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                      HPF L1 K_SPUSH K_EPUSH).
    
    assert (Hpre1 : call_preA GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS AL RNG m1 st d LB LBL FK
                      (wz GzWriteFPfA.GZF_152) (wz (spz - 32)) (Z_to_bv 64 RATPA) fc lo B).
    { apply (PUSH GZFD GzWriteSA.GZWRITEF_TICKS_A GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS AL RNG m m1 st d LB LBL FK
               ra (wz GzWriteFPfA.GZF_152) (Z_to_bv 64 spz) (Z_to_bv 64 RATPA) fc (spz - 32) lo B Hpre).
      - exact HGEP.
      - rewrite SPV. lia.
      - rewrite SPV. lia.
      - lia.
      - rewrite SPV. replace (spz - (spz - 32)) with 32 by lia. reflexivity.
      - destruct GzWriteSA.ticks_values_A as (_ & _ & ET). rewrite ET. unfold GzOpenS.GZERROR_TICKS. lia.
      - exact RAEV.
      - rewrite SPV. exact CHG1.
      - exact MI1.
      - exact ST1. }
    assert (Hpre1k : call_preA (GZFD - 32) GzWriteSA.GZWRITEF_TICKS_A AL RNG m1 st d LB LBL FK
                       (wz GzWriteFPfA.GZF_152) (wz (spz - 32)) (Z_to_bv 64 RATPA) fc lo B).
    { apply (PUSH GZFD GzWriteSA.GZWRITEF_TICKS_A (GZFD - 32) GzWriteSA.GZWRITEF_TICKS_A AL RNG m m1 st d LB LBL
               FK ra (wz GzWriteFPfA.GZF_152) (Z_to_bv 64 spz) (Z_to_bv 64 RATPA) fc (spz - 32) lo B Hpre).
      - clear - DK1 HGEP. lia.
      - rewrite SPV. lia.
      - rewrite SPV. lia.
      - lia.
      - rewrite SPV. replace (spz - (spz - 32)) with 32 by lia. reflexivity.
      - lia.
      - exact RAEV.
      - rewrite SPV. exact CHG1.
      - exact MI1.
      - exact ST1. }
    assert (PIN1 : lpinA m1 (Z_to_bv 64 RATPA)) by exact (K_LPF m m1 lo spz PIN HA CHGL).
    assert (SG0 : bv_signed (wz 0) = ZIface.Z_OK) by (vm_compute; reflexivity).
    assert (S32 : gz_s32 ZIface.Z_OK) by (unfold gz_s32, ZIface.Z_OK; lia).
    pose proof (HGE (wz GzWriteFPfA.GZF_152) (wz (spz - 32)) gp (Z_to_bv 64 RATPA) t0 t1 t2 (wz p) (wz buf) (wz p)
                  (wz 0) (wz 0) y13 y14 y15 a6 a7 (wz 0) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc AL RNG m1 st d
                  LB LBL FK p g ZIface.Z_OK None lo B eq_refl Ha0' P0 SG0 S32 eq_refl HPATH Hrep1 HIH (proj1 PIN1) Hpre1) as HG.
    unfold GzOpenSA.gz_error_zA in HG.
    
    assert (XBLK : forall a, errxA (bmapA (DState.d_blocks d) LBL) p g a ->
              exists k : ablk3, In (GzCallA.to_ablockS k) (blocksA LB LBL FK)
                /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros a HX. destruct (w0_errx_blkA _ p g (LB ++ LBL) m a Hrep HIH2 HX) as (k & Hin & HR).
      exists k. split; [| exact HR]. unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin. }
    assert (XSTK : forall a, lo <= a -> ~ errxA (bmapA (DState.d_blocks d) LBL) p g a).
    { intros a Ha HX. destruct (XBLK a HX) as (k & Hin & HR).
      destruct (L3 _ _ _ _ _ _ AH0 Hin) as (_ & _ & HT).
      change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in HT. lia. }
    assert (XSHD : forall a, 0 <= a < 2 ^ 47 -> ~ errxA (bmapA (DState.d_blocks d) LBL) p g (shadow_of a)).
    { intros a Ha HX. destruct (XBLK _ HX) as (k & Hin & HR). exact (K_OSH _ _ _ _ _ k a AH0 Hin Ha HR). }
    assert (XLOC : forall a, lfpA (Z_to_bv 64 RATPA) a -> ~ errxA (bmapA (DState.d_blocks d) LBL) p g a).
    { intros a Ha HX. destruct (XBLK a HX) as (k & Hin & HR).
      exact (K_OLOC _ _ _ _ _ (GzCallA.to_ablockS k) a AH0 Hin HR Ha). }
    
    eapply (ZliftDexitA.zliftS_then_dA (ModelA.amallocD RESV) ModelA.afreeD RNG gzst (Z * gzst)%type ZHooksD.G0 _
              (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None)
              (fun p0 => ZIface.sret (0, fst p0) (snd p0)) (fun g0 => (0, g0)) d st _ _ _);
      [ | | exact HG | ].
    { cbv beta. unfold GzWrite_m.gzwrite_m.
      match goal with |- (if ?c then _ else _) _ = _ => replace c with false end.
      2:{ symmetry. rewrite HM, Z.eqb_refl. cbn [negb orb].
          destruct HEA as [E | E]; [rewrite E; reflexivity |].
          apply (proj2 (Z.eqb_neq _ _)) in E. rewrite E. apply Bool.andb_false_r. }
      match goal with |- context [Z.leb ?n 0] => change (Z.leb n 0) with false end.
      unfold GzWrite_m.gz_write_m. change (0 =? 0) with true. cbv beta iota.
      reflexivity. }
    { intros a g0. reflexivity. }
    intros ga gh1 ERUN d1 st1 RNG1 ms1 HQ1 DS1 DC1 DA1.
    assert (EA : ga = gz_error_m g ZIface.Z_OK None None /\ ZHooksS.gs_tick gh1 = DState.d_alloc_n d).
    { unfold GzErrorS.gz_error_h, ZIface.sbind, GzErrorS.gz_msg_free_h in ERUN.
      destruct (gz_msg_freed g); cbn in ERUN; injection ERUN as <- <-; split; reflexivity. }
    destruct EA as (-> & TK1). rewrite TK1 in DA1.
    set (g1 := gz_error_m g ZIface.Z_OK None None) in *.
    unfold GzOpenSA.gz_error_postDA in HQ1. destruct HQ1 as (F1 & fc1 & HF1 & HQ1).
    unfold GzOpenSA.gz_error_postCA in HQ1. cbv beta iota in HQ1.
    destruct HQ1 as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & LBL1
                     & -> & CP1 & BK1 & LK1 & Hrep2 & HIH1 & LKP).
    
    assert (CP1k : cpostA (GZFD - 32) (wz (spz - 32)) (Z_to_bv 64 RATPA) AL RNG LB LBL FK
                     (errxA (bmapA (DState.d_blocks d) LBL) p g) lo m1 st1 d1 m2 LBL1 fc1 B RNG1).
    { apply (GzDpostSeqA.gz_call_post_depthA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS K_CL K_CSH K_XOS
               (GZFD - 32) GZERROR_DEPTH_A (wz (spz - 32)) (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK
               (errxA (bmapA (DState.d_blocks d) LBL) p g) lo B m1 m2 st1 d1 fc1).
      - exact HGEP.
      - exact DK1.
      - rewrite SPKV. exact SPG8.
      - rewrite SPKV. unfold GzCallA.GZA_PAGE in PG0. lia.
      - rewrite SPKV. lia.
      - reflexivity.
      - intros HLT. destruct Hpre1k as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ1 & SW1 & _) _].
        rewrite SPKV in SZ1, SW1 |- *.
        apply (GzDpostSeqA.shok_sub psegsAS m1 (spz - 32 - (GZFD - 32)) (GZFD - 32) (spz - 32 - (GZFD - 32))
                 (GZFD - 32 - GZERROR_DEPTH_A) (conj SZ1 SW1)); clear - HLT LD G1 G5 DK1 HGEP; lia.
      - exact CP1.
      - intros a Ha. rewrite SPKV in Ha. apply XSHD. clear - Ha LD G3 G5 HGEP. lia. }
    pose proof CP1k as ((FPK1 & MI2 & _ & _ & AH2 & LR1 & AP1 & _) & _).
    
    assert (WHI2 : GzCallA.gz_whinvA psegsAS m2 (bmapA (DState.d_blocks d1) LBL1) p g1).
    { pose proof Hpre as [(_ & LR0 & _) _].
      exact (GzErrWhinvPfA.gz_error_whinv_keptA AHEAPS apresS sched_fp errno_addrA sys_fpA RATPA gz_defrep gz_infrep
               aclientS K_CL K_CH K_BEQ K_OXS K_IDEQ AL RNG RNG1 _ _ LB LBL LBL1 FK m m1 m2 d d1 p _ g g1
               AH0 LR0 Hrep HIH2 (HWI1' (conj HWK HWC)) AH2 LR1 AP1 LK1 LKP HIH1
               (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None HWK) eq_refl eq_refl eq_refl). }
    
    assert (FR2 : rw_cells psegsAS m2 (spz - 32) (GzWriteFPfA.gzf_frame ra s0 s1 s2)).
    { apply (DrvAgree.rw_cells_magree psegsAS (fun a => spz - 32 <= a < spz) m1 m2 _ _); [| exact FR1 |].
      - intros a RA Ha.
        apply (GzDpostSeqA.gz_call_post_stk_sameA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                 errno_addrA sys_fpA rt_cellsS glob_shzS aclientS K_CL K_CA
                 (GZFD - 32) (wz (spz - 32)) (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK
                 (errxA (bmapA (DState.d_blocks d) LBL) p g) lo B m1 m2 st1 d1 fc1 a CP1k).
        + rewrite SPKV. clear - Ha. lia.
        + clear - Ha G3. lia.
        + apply XSTK. clear - Ha G1. lia.
        + intros HXS. pose proof (K_XB a HXS) as HXB. clear - Ha G1 HA HXB. lia.
      - intros a Ha.
        change (Z.of_nat (cells_size (GzWriteFPfA.gzf_frame ra s0 s1 s2))) with 32 in Ha. lia. }
    
    assert (IMG0 : AddrAS.img_lo <= AddrAS.img_hi) by (vm_compute; intros HC; discriminate HC).
    assert (IMG1 : AddrAS.img_hi <= ABase.AIMG_HI) by (vm_compute; intros HC; discriminate HC).
    destruct GzWriteSA.ticks_values_A as (_ & ETW & ETF).
    assert (DKR : 0 < GZFD - 32 <= GZFD - 32) by (clear - DK1 HGEP; lia).
    assert (AN1 : DState.d_alloc_n d <= DState.d_alloc_n d1) by (clear - DA1; lia).
    assert (AN2 : DState.d_alloc_n d1 + GzWriteSA.GZWRITE_TICKS_A < 2 ^ 31)
      by (rewrite DA1, ETW; rewrite ETF in XTK; clear - XTK; lia).
    destruct (PinnedSequenceA.gz_call_pre_nextA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 K_SN K_EN K_LPA K_LPX K_EZ IMG0 IMG1
                (GZFD - 32) GzWriteSA.GZWRITEF_TICKS_A (GZFD - 32) GzWriteSA.GZWRITE_TICKS_A AL RNG RNG1 m1 st d
                LB LBL FK (wz GzWriteFPfA.GZF_152) (wz GzWriteFPfA.GZF_172) (wz (spz - 32)) (Z_to_bv 64 RATPA)
                fc lo B (errxA (bmapA (DState.d_blocks d) LBL) p g) st1 d1 m2 LBL1 fc1
                Hpre1k PIN1 CP1k XLOC DKR RAEV2 DS1 DC1 AN1 AN2)
      as (Hpre2 & _).
    pose proof (GzWriteIdlePfA.gzwi_in_heap_app _ g1 LB LBL1 HIH1) as HIH12.
    assert (KW : 0 <= GzWriteDSA.GZWRITE_FRAME_A <= GZFD - 32).
    { split; [unfold GzWriteDSA.GZWRITE_FRAME_A; lia | exact DK2]. }
    destruct (GzAvailIdlePfA.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                (GZFD - 32) GzWriteSA.GZWRITE_TICKS_A GzWriteDSA.GZWRITE_FRAME_A AL RNG1 m2 st1 d1 LB LBL1 FK
                (wz GzWriteFPfA.GZF_172) (wz (spz - 32)) (Z_to_bv 64 RATPA) fc1 lo B p g1 KW Hpre2 Hrep2 HIH12)
      as (_ & ST2 & GEO2 & FP2 & APART2 & SB2 & FB2 & _ & _ & _ & HB2).
    rewrite SPKV in ST2, GEO2, FP2, APART2.
    unfold GzRdOpsNrLeafPfA.nrl_geoA in GEO2. destruct GEO2 as (W1 & W2 & W3 & W4 & _).
    unfold GzRdOpsNrLeafPfA.nrl_fpA in FP2. destruct FP2 as (RIMG1 & RSTKW).
    unfold GzWriteDSA.GZWRITE_FRAME_A in W1, W4, RSTKW, APART2.
    destruct (GzWriteIdlePfA.gzwi_cellsA gz_defrep gz_infrep m2 _ p g1 Hrep2) as (_ & CSZ2 & BK2 & _).
    assert (RSTK1 : rng RNG1 (spz - 32) 32).
    { pose proof Hpre2 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (RST & _) & _) _].
      pose proof Hpre as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TOP & _)].
      rewrite SPV in TOP. apply (ExecF.rng_sub RNG1 _ _ (spz - 32) 32 RST); lia. }
    
    assert (R160 : 0 <= GzWriteFPfA.GZF_152 < 2 ^ 64 /\ GzWriteFPfA.GZF_152 mod 2 = 0)
      by (vm_compute; split; [split; [intros HC; discriminate HC | reflexivity] | reflexivity]).
    assert (R180 : 0 <= GzWriteFPfA.GZF_172 < 2 ^ 64 /\ GzWriteFPfA.GZF_172 mod 2 = 0)
      by (vm_compute; split; [split; [intros HC; discriminate HC | reflexivity] | reflexivity]).
    rewrite (ret_pc_even _ (proj1 R160) (proj2 R160)).
    eapply (GzWriteFPfA.gzf_p152A RNG1 _ 0 spz m2 F1 fc1); [exact RIMG1 | lia | intros HNEG; lia | intros _].
    unfold GzWriteFPfA.gzf_any.
    assert (SZR : 0 <= gz_size g1 < 2 ^ 31) by exact SZR0.
    eapply ExecF.evtF_cut.
    { exact (GzWriteIdleWalkA.gz_write_len0_walkA RNG1 p buf (gz_size g1) (spz - 32) lo m2 F1 fc1
               (wz GzWriteFPfA.GZF_172) gp (Z_to_bv 64 RATPA) t0' t1' t2' (wz p) (wz buf) a3' a4' a5' a6' a7' (wz 0)
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
               MI2 ST2 W1 W2 W3 W4 RIMG1 RSTKW P0 CSZ2 SZR SB2 BK2 FB2
               APART2). }
    intros ms3 (m3 & -> & MU3 & WM3 & MI3 & ST3).
    assert (CHG3 : chg lo (spz - 32) m2 m3).
    { split; [exact WM3 |]. intros x Hx. apply MU3. split; [clear - Hx W1; lia | exact I]. }
    assert (FR3 : rw_cells psegsAS m3 (spz - 32) (GzWriteFPfA.gzf_frame ra s0 s1 s2)).
    { apply (DrvAgree.rw_cells_magree psegsAS (fun a => spz - 32 <= a < spz) m2 m3 _ _); [| exact FR2 |].
      - intros a RA Ha.
        assert (EW : bv_unsigned (wa a) = a) by (apply unsigned_lit; exact RA).
        split.
        + apply MU3. split; [| exact I]. rewrite EW. lia.
        + exact (WM3 (wa a)).
      - intros a Ha.
        change (Z.of_nat (cells_size (GzWriteFPfA.gzf_frame ra s0 s1 s2))) with 32 in Ha. lia. }
    rewrite (ret_pc_even _ (proj1 R180) (proj2 R180)).
    apply (GzWriteFPfA.gzf_p172A RNG1 _ spz m3 F1 fc1); [exact RIMG1 |].
    eapply (GzWriteFPfA.gzf_epiA RNG1 _ 0 spz lo m3 F1 fc1 ra s0 s1 s2);
      [exact RIMG1 | exact RSTK1 | exact MI3 | exact ST3 | exact G1 | exact G3 | exact FR3 | lia |].
    intros ST4. apply ExecF.evtF_done.
    
    assert (CP2k : cpostA (GZFD - 32) (wz (spz - 32)) (Z_to_bv 64 RATPA) AL RNG1 LB LBL1 FK (fun _ => False) lo m2
                     st1 d1 m3 LBL1 fc1 B RNG1).
    { apply (GzDpostSeqA.gz_call_post_frameA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp
               rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
               aresv_okS HPF L1 L2 L3 L5
               (GZFD - 32) GzWriteSA.GZWRITE_TICKS_A AL RNG1 m2 m3 st1 d1 LB LBL1 FK (wz GzWriteFPfA.GZF_172)
               (wz (spz - 32)) (Z_to_bv 64 RATPA) fc1 lo B (fun _ => False) Hpre2).
      - rewrite SPKV. exact CHG3.
      - exact MI3.
      - rewrite SPKV. exact ST3. }
    pose proof (GzDpostSeqA.gz_call_post_transA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS K_TR K_MO K_AL
                  (GZFD - 32) (wz (spz - 32)) (Z_to_bv 64 RATPA) AL RNG RNG1 RNG1 LB LBL LBL1 LBL1 FK
                  (errxA (bmapA (DState.d_blocks d) LBL) p g) (fun _ => False) lo B m1 m2 m3 st1 st1 d1 d1 fc1 fc1
                  CP1k CP2k) as CPT.
    destruct HIH as (ND0 & HIHr).
    assert (XINC : forall a, errxA (bmapA (DState.d_blocks d) LBL) p g a
                             -> GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a).
    { intros a HX. exact (w0_errx_fpA _ p g a ND0 HX). }
    assert (CPF : cpostA GZFD (Z_to_bv 64 spz) (Z_to_bv 64 RATPA) AL RNG LB LBL FK
                    (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m st1 d1 m3 LBL1 fc1 B RNG1).
    { apply (GzDpostSeqA.gz_call_post_seqA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp
               rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
               aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
               GZFD (GZFD - 32) GzWriteSA.GZWRITEF_TICKS_A AL RNG m st d LB LBL FK ra (Z_to_bv 64 spz)
               (wz (spz - 32)) (Z_to_bv 64 RATPA) fc fc1 lo B m1 m3 m3
               (fun a => errxA (bmapA (DState.d_blocks d) LBL) p g a \/ False)
               (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) st1 d1 LBL1 RNG1 Hpre).
      - rewrite SPV, SPKV. clear. lia.
      - rewrite SPV, SPKV. clear. lia.
      - clear - DK1 HGEP. lia.
      - rewrite SPKV. exact SP8.
      - rewrite SPV, SPKV. exact CHG1.
      - exact CPT.
      - rewrite SPV, SPKV. split; [intros x Hx; exact Hx | intros x _; reflexivity].
      - exact MI3.
      - rewrite SPV, SPKV. exact (proj2 (stk_split psegsAS m3 lo (spz - 32) spz ST4 ltac:(lia))).
      - intros a [HX | []]. exact (XINC a HX).
      - intros a Ha [HX | []]. rewrite SPV, SPKV in Ha.
        assert (RA : 0 <= a < 2 ^ 47) by (clear - Ha G1 G3 G5; lia). exact (XSHD a RA HX). }
    destruct (GzRdOpsNrPfA.nr_reppostA gz_defrep gz_infrep FDH FIH m2 m3 _ p g1 (LB ++ LBL1) lo (spz - 32)
                Hrep2 HIH12 HB2 HP0 HPB HA CHG3) as (Hrep3 & HWI3').
    unfold GzWriteSA.gz_w_postA. cbv beta iota.
    exists t0', t1', t2', (wz buf), (wz 0), a3', a4', a5', a6', a7', t3', t4', t5', t6', F1, fc1, m3, LBL1.
    split; [reflexivity |].
    split; [exact CPF |].
    split.
    { unfold GzCallA.gz_bkeepA. intros x e Hx. unfold GzCallA.gz_bkeepA in BK1.
      destruct (BK1 x e Hx) as [HKB | HKB]; [left; exact HKB |].
      right. intros k Hk He a Ha. exact (XINC a (HKB k Hk He a Ha)). }
    split; [exact LK1 |].
    unfold GzWriteSA.gz_ahandleA, GzStateA.gz_handle_invA.
    split; [| exact HIH1].
    split; [exact Hrep3 |]. split.
    - intros E. exfalso. change (gz_mode g = GZ_READ) in E. rewrite HM in E. unfold GZ_WRITE, GZ_READ in E. lia.
    - intros _. split; [exact HH | exact (HWI3' WHI2)].
  Qed.
End GzWriteW0A.
