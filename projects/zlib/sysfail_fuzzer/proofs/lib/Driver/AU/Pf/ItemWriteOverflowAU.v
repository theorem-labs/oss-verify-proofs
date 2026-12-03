(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ItemOverflowModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzPutSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ItemWriteHeadAU GzFwritePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteFrameAU GzErrWhinvPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU LocPin0InstSAU PinnedSequenceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCaseStmtSAU.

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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzReadSAU ZliftSKitA GzWriteDSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU WriterRepFrameAU GzAvailIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteLeafPfAU GzWriteFPfAU GzWriteIdleWalk2AU GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzDpostSeqAU ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePf2AU GzWriteIdleWalkAU GzWriteWPreWalkAU.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RoLitSAU GzLiftSeqA ZliftTblA GzKeepTransAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrWhinvPfAU GzErrLitPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteLenRunF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunNoWf GzPutRunPf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).

#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section GzWriteWLenA.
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
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation ahandleA := (GzWriteSAU.gz_ahandleAU gz_defrep gz_infrep gz_rhinv).
  #[local] Abbreviation w_postA :=
    (@GzWriteSAU.gz_w_postAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS).
  #[local] Abbreviation GZFD :=
    (GzPutSAU.GZFWRITE_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).

  Hypothesis HDF : GzWriteDSAU.GZFWRITE_FRAME_AU <= GZFD.
  
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  Variable LOCPS : Z.
  Variable str_out : Z -> Z -> Prop.
  #[local] Abbreviation lpinA := (GzipRuntimePinAU.pin psegsAUS LOCPS).
  #[local] Abbreviation lfpA := (GzipRuntimePinAU.region LOCPS).
  #[local] Abbreviation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation blocksA := GzCallAU.gz_blocksA.
  #[local] Abbreviation cpostA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation errxA := GzOpenSAU.gz_error_xA.
  #[local] Notation gzwi_err_cellsA := (GzWriteIdlePf2AU.gzwi_err_cellsA gz_defrep gz_infrep).

  Hypothesis HGEP : 0 < GZERROR_DEPTH_A.
  Hypothesis HGE8 : GZERROR_DEPTH_A mod 8 = 0.
  
  Hypothesis HDW : GzWriteDSAU.GZWRITE_FRAME_AU
                   <= GzWriteSAU.GZWRITE_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                        GZERROR_DEPTH_A MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A.
  
  Hypothesis K_SPUSH : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis K_EPUSH : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis K_LPF : @GzipRuntimePinAU.stack_law rc psegsAUS RATPA LOCPS.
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
  Hypothesis K_CL : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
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
  
  Hypothesis K_CH : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  
  Hypothesis K_BEQ : GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS.
  
  Hypothesis K_OXS : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  
  Hypothesis K_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  
  Hypothesis HGE : @GzErrorCaseStmtSAU.gzerr_case_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                     sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV
                     str_out gz_defrep gz_infrep GZERROR_DEPTH_A LOCPS (fun g _ msg _=>msg=None).

  Variable prefix : mem -> Prop.
  Hypothesis stack_prefix : forall m m' lo top, prefix m -> ATOP <= lo -> chg lo top m m' -> prefix m'.
  Hypothesis cleared_prefix : forall L R st LB LBL FK m m' q tp bl p g,
    tp=wz RATPA -> amem_rng p 248 -> AHEAPS L R st (blocksA LB LBL FK) m ->
    apresS (blocksA LB LBL FK) q (fun a => errxA (bmapA bl LBL) p g a \/ xsysA tp a) m m' ->
    prefix m -> prefix m'.
  Definition report_error : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (message : list Z) (lo B : Z),
      prefix m -> gz_msg g = GzNoMsg -> err <> ZIface.Z_MEM_ERROR ->
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
      GzErrorCaseStmtSAU.gzerr_msg_okA sched_fp errno_addrA sys_fpA aclientS str_out RNG m LB LBL FK sp tp d p g a2 (Some message) ->
      GzPathS.gz_path_ok g ->
      GzOpenSAU.repA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      @GzOpenSAU.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
        atraces_okS aresv_okS GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (@GzOpenSAU.gz_error_zA rc RESV g err (Some message) d) st
        (@GzOpenSAU.gz_error_postDA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
           rt_cellsS glob_shzS gz_defrep gz_infrep GZERROR_DEPTH_A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
           L RNG LB LBL FK lo B p g (LibBlkMapA.bmapA (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Hypothesis REPORT : report_error.
  Hypothesis K_DIAG : forall m, glob_shzS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m AddrAUS.d_gzwrite____str__1
      (Z.of_nat (length GzPut_m.MSG_SIZET)+1).
  Hypothesis K_ABI : GzCallAU.GZA_AHEAP_ABOVE_IMG AddrAUS.img_hi AHEAPS.
  
  Hypothesis K_SOR : GzErrLitPfAU.GZ_STR_OUT_RO_A str_out.
  
  Hypothesis K_LITSH : forall (m : mem) (a : Z) (s : list Z),
      glob_shzS m -> In (a, s) RoLitSAU.gz_ro_lits -> shz psegsAUS m a (Z.of_nat (length s) + 1).
  
  #[local] Notation w0_impl_evtA := (PublicWriteFrameAU.w0_impl_evtA).
  #[local] Notation w0_freed_inA := (PublicWriteFrameAU.w0_freed_inA).
  #[local] Notation w0_freed_not_inA := (PublicWriteFrameAU.w0_freed_not_inA).
  #[local] Notation w0_bmap_lookupA := (PublicWriteFrameAU.w0_bmap_lookupA).
  #[local] Notation w0_self_blkA := (PublicWriteFrameAU.w0_self_blkA gz_defrep gz_infrep).
  #[local] Notation w0_errx_blkA := (PublicWriteFrameAU.w0_errx_blkA gz_defrep gz_infrep).
  #[local] Notation w0_errx_fpA := (PublicWriteFrameAU.w0_errx_fpA).

  Lemma wlen_msg_lit : In (AddrAUS.d_gzwrite____str__1, GzPut_m.MSG_SIZET) RoLitSAU.gz_ro_lits.
  Proof. vm_compute. repeat (first [left; reflexivity | right]). Qed.
  Theorem overflow :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf sz ni : Z) (src : list Z) (lo B : Z),
      bv_unsigned a3=p -> 0<p -> bv_unsigned a0=buf -> bv_unsigned a1=sz -> bv_unsigned a2=ni -> 2^64<=sz*ni ->
      ahandleA m d LBL p g -> gz_mode g = GZ_WRITE -> (gz_err g = ZIface.Z_OK \/ gz_again g <> 0) ->
      prefix m -> lpinA m tp ->
      call_preA GZFD GzPutSAU.GZFWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzPutSAU.gzfwrite_zAU RESV g buf src sz ni d) st
        (w_postA GZFD ahandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzfwrite) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf sz ni src lo B Ha0 P0 Ha1 SZ NI OVER HAH HM HEA CLEAN PIN Hpre.
    destruct HAH as ((Hrep & HRD & HWR) & HIH).
    destruct (HWR HM) as (HH & HWI).
    destruct HWI as (HWK & HWC).
    pose proof HWK as (HWOK & (HMEM & _ & HPATH)).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m _ p g Hrep) as (CMD & _ & BK & RG & _).
    rewrite HM in CMD.
    assert (ERR : - 2 ^ 31 <= gz_err g < 2 ^ 31).
    { unfold gz_ranges in RG.
      destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RE & _).
      unfold gz_s32 in RE. exact RE. }
    pose proof (USpTac.sx32_small (gz_err g) ERR) as HE.
    pose proof HDF as HK. unfold GzWriteDSAU.GZFWRITE_FRAME_AU in HK.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZFD GzPutSAU.GZFWRITE_TICKS_AU 48 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:(lia) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfAU.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    unfold GzRdOpsNrLeafPfAU.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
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
    unfold GzPutSAU.gzfwrite_zAU.
    pose proof Ha0 as Ha0'. pose proof Ha1 as Hbuf.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a3 p Ha0) as E0. subst a3.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a0 buf Ha1) as E1. subst a0.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a1 sz SZ) as E2. subst a1.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a2 ni NI) as E3. subst a2.
    assert (SR:0<=sz<2^64) by (rewrite <-SZ,Z_to_bv_unsigned;apply Z.mod_pos_bound;vm_compute;reflexivity).
    assert (NR:0<=ni<2^64) by (rewrite <-NI,Z_to_bv_unsigned;apply Z.mod_pos_bound;vm_compute;reflexivity).
    assert (Z0:bv_unsigned (wz 0)=0) by (apply unsigned_lit;lia).
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz in *.
    subst sp.
    assert (CELLS : forall m' : mem, Frame.munch [(spz - 48, spz)] m m' -> Frame.wmono psegsAUS m m' ->
              gz_blkA m' p /\ rw_cells psegsAUS m' (p + 120) [C4 (Z_to_bv 64 (gz_err g))]
              /\ rw_cells psegsAUS m' (p + 76) [C4 (Z_to_bv 64 (gz_again g))]).
    { intros m' MU WM.
      assert (CHG : chg lo spz m m').
      { split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. }
      destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m m' _ p g (LB ++ LBL) lo spz
                  Hrep HIH2 HB HP0 HPB HA CHG) as (Hrep' & _).
      destruct (gzwi_err_cellsA m' _ p g Hrep') as (CE & CA & BK').
      exact (conj BK' (conj CE CA)). }
    eapply w0_impl_evtA.
    { exact (ItemWriteHeadAU.enter RNG p (gz_err g) (gz_again g) spz lo m F fc
               (Z_to_bv 64 (gz_err g))
               ra gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 s1 (wz buf) (wz sz) (wz ni) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6
               MI ST G1 G2 G3 G4 RIMG RSTK P0 CMD SB BK FB APART CELLS HE ERR AGR HEA). }
    intros ms' (y14 & y15 & y16 & j & m1 & -> & MU & WM & MI1 & ST1 & FR1).
    unfold GzFwritePfAU.gzgu_any.
    
    assert (CHG1 : chg (spz - 48) spz m m1).
    { split; [exact WM |]. intros x Hx. apply MU. split; [exact Hx | exact I]. }
    assert (CHGL : chg lo spz m m1).
    { split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. }
    destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m m1 _ p g (LB ++ LBL) lo spz
                Hrep HIH2 HB HP0 HPB HA CHGL) as (Hrep1 & HWI1').
    pose proof (HWI1' (conj HWK HWC)) as (_ & HWC1).
    assert (SPV : bv_unsigned (Z_to_bv 64 spz) = spz) by (symmetry; exact Espz).
    assert (SPKV : bv_unsigned (wz (spz - 48)) = spz - 48) by (apply unsigned_lit; lia).
    assert (SP8 : (spz - 48) mod 8 = 0) by (clear - G2; Z.div_mod_to_equations; lia).
    assert (SPG8 : (spz - 48 - GZERROR_DEPTH_A) mod 8 = 0) by (clear - G2 HGE8; Z.div_mod_to_equations; lia).
    assert (RAEV : bv_unsigned (wz GzFwritePfAU.GZGU_172) mod 2 = 0) by (vm_compute; reflexivity).
    assert (RAEV2 : bv_unsigned (wz GzFwritePfAU.GZGU_224) mod 2 = 0) by (vm_compute; reflexivity).
    assert (DKP : GZERROR_DEPTH_A <= GZFD - 48 /\ GzWriteDSAU.GZWRITE_FRAME_AU <= GZFD - 48).
    { unfold GzPutSAU.GZFWRITE_DEPTH_AU, GzWriteDSAU.GZFWRITE_FRAME_AU. clear - HDW. lia. }
    destruct DKP as (DK1 & DK2).
    assert (PUSH := GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                      sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                      HPF L1 K_SPUSH K_EPUSH).
    
    assert (Hpre1 : call_preA GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS AL RNG m1 st d LB LBL FK
                      (wz GzFwritePfAU.GZGU_172) (wz (spz - 48)) (Z_to_bv 64 RATPA) fc lo B).
    { apply (PUSH GZFD GzPutSAU.GZFWRITE_TICKS_AU GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS AL RNG m m1 st d LB LBL FK
               ra (wz GzFwritePfAU.GZGU_172) (Z_to_bv 64 spz) (Z_to_bv 64 RATPA) fc (spz - 48) lo B Hpre).
      - exact HGEP.
      - rewrite SPV. lia.
      - rewrite SPV. lia.
      - lia.
      - rewrite SPV. replace (spz - (spz - 48)) with 48 by lia. reflexivity.
      - unfold GzPutSAU.GZFWRITE_TICKS_AU. destruct GzWriteSAU.ticks_values_AU as (_ & ET & _). rewrite ET. unfold GzOpenS.GZERROR_TICKS. lia.
      - exact RAEV.
      - rewrite SPV. exact CHG1.
      - exact MI1.
      - exact ST1. }
    assert (Hpre1k : call_preA (GZFD - 48) GzPutSAU.GZFWRITE_TICKS_AU AL RNG m1 st d LB LBL FK
                       (wz GzFwritePfAU.GZGU_172) (wz (spz - 48)) (Z_to_bv 64 RATPA) fc lo B).
    { apply (PUSH GZFD GzPutSAU.GZFWRITE_TICKS_AU (GZFD - 48) GzPutSAU.GZFWRITE_TICKS_AU AL RNG m m1 st d LB LBL
               FK ra (wz GzFwritePfAU.GZGU_172) (Z_to_bv 64 spz) (Z_to_bv 64 RATPA) fc (spz - 48) lo B Hpre).
      - clear - DK1 HGEP. lia.
      - rewrite SPV. lia.
      - rewrite SPV. lia.
      - lia.
      - rewrite SPV. replace (spz - (spz - 48)) with 48 by lia. reflexivity.
      - lia.
      - exact RAEV.
      - rewrite SPV. exact CHG1.
      - exact MI1.
      - exact ST1. }
    assert (PIN1 : lpinA m1 (Z_to_bv 64 RATPA)) by exact (K_LPF m m1 lo spz PIN HA CHGL).
    assert (SG0 : bv_signed (wz 0) = ZIface.Z_OK) by (vm_compute; reflexivity).
    assert (S32 : gz_s32 ZIface.Z_OK) by (unfold gz_s32, ZIface.Z_OK; lia).
    pose proof (HGE (wz GzFwritePfAU.GZGU_172) (wz (spz - 48)) gp (Z_to_bv 64 RATPA) t0 t1 t2 (wz p) (wz buf) (wz p)
                  (wz 0) (wz 0) (wz p) y14 y15 y16 a7 (wz sz) (wz ni) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc AL RNG m1 st d
                  LB LBL FK p g ZIface.Z_OK None lo B eq_refl Ha0' P0 SG0 S32 eq_refl HPATH Hrep1 HIH (proj1 PIN1) Hpre1) as HG.
    unfold GzOpenSAU.gz_error_zA in HG.
    
    assert (XBLK : forall a, errxA (bmapA (DState.d_blocks d) LBL) p g a ->
              exists k : ablk3, In (GzCallAU.to_ablockS k) (blocksA LB LBL FK)
                /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros a HX. destruct (w0_errx_blkA _ p g (LB ++ LBL) m a Hrep HIH2 HX) as (k & Hin & HR).
      exists k. split; [| exact HR]. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin. }
    assert (XSTK : forall a, lo <= a -> ~ errxA (bmapA (DState.d_blocks d) LBL) p g a).
    { intros a Ha HX. destruct (XBLK a HX) as (k & Hin & HR).
      destruct (L3 _ _ _ _ _ _ AH0 Hin) as (_ & _ & HT).
      change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in HT. lia. }
    assert (XSHD : forall a, 0 <= a < 2 ^ 47 -> ~ errxA (bmapA (DState.d_blocks d) LBL) p g (shadow_of a)).
    { intros a Ha HX. destruct (XBLK _ HX) as (k & Hin & HR). exact (K_OSH _ _ _ _ _ k a AH0 Hin Ha HR). }
    assert (XLOC : forall a, lfpA (Z_to_bv 64 RATPA) a -> ~ errxA (bmapA (DState.d_blocks d) LBL) p g a).
    { intros a Ha HX. destruct (XBLK a HX) as (k & Hin & HR).
      exact (K_OLOC _ _ _ _ _ (GzCallAU.to_ablockS k) a AH0 Hin HR Ha). }
    
    assert (RUN1 : exists gh1 : ZHooksS.zgS,
              GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g ZIface.Z_OK None (ZHooksS.gs0 d)
              = Prog.MRet (gz_error_m g ZIface.Z_OK None None, gh1)
              /\ ZHooksS.gs_tick gh1 = DState.d_alloc_n d).
    { unfold GzErrorS.gz_error_h, ZIface.sbind, GzErrorS.gz_msg_free_h.
      destruct (gz_msg_freed g); cbn; eexists; split; reflexivity. }
    destruct RUN1 as (gh1 & RUN1 & TK1).
    set (g1 := gz_error_m g ZIface.Z_OK None None) in *.
    
    eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD RESV) ModelA.afreeD RNG (Z * gzst)%type ZHooksD.G0
              (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_OK None)
                           (fun a => (fun (a1 : gzst) hk0 =>
                                        ZIface.sbind (GzErrorS.gz_error_h hk0 a1 GzWrite_m.ZW_STREAM_ERROR
                                                        (Some GzPut_m.MSG_SIZET))
                                          (fun g2 => ZIface.sret (0, g2))) a hk))
              (fun hk=>GzPut_m.gzfwrite_m hk g buf src sz ni) d st).
    { cbv beta. unfold GzPut_m.gzfwrite_m,GzPut_m.gz_guard_w. rewrite HM,Z.eqb_refl.
      assert (NN:sz<>0) by (intros ->;cbn in OVER;lia).
      assert (OF:GzPut_m.SIZE_T_MOD<=sz*ni) by exact OVER.
      rewrite (proj2(Z.eqb_neq _ _) NN),(proj2(Z.leb_le _ _) OF).
      destruct HEA as [E|E];[rewrite E,Z.eqb_refl|rewrite (proj2(Z.eqb_neq _ _) E),Bool.orb_true_r];reflexivity. }
    eapply (GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD RESV) ModelA.afreeD RNG gzst (Z * gzst)%type ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None)
              (fun (a1 : gzst) hk0 =>
                 ZIface.sbind (GzErrorS.gz_error_h hk0 a1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET))
                   (fun g2 => ZIface.sret (0, g2)))
              d 0 0 (1 + 0) (1 + 0) (gz_blks g)
              (fun a1 kept => Permutation (gz_blks a1) kept /\ a1 = g1)
              gz_blks
              (fun a1 (r : Z * gzst) kept =>
                 Permutation (gz_blks (snd r)) kept /\ fst r = 0
                 /\ exists alloc, snd r = gz_error_m a1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET) alloc)
              st).
    { exact (GzWriteLenRunF.gzwrite_len_run1 ZHooksD.G0 g HMEM). }
    { intros a1 kept (PM & ->). apply ItemOverflowModelA.gzwrite_len_run2; [| exact HPATH].
      intros E. unfold g1, gz_error_m in E. cbn in E. discriminate E. }
    { intros a1. exact (ItemOverflowModelA.gzwrite_len_lfr2 ZHooksD.G0 a1). }
    { exact (ZliftDexitA.zliftS_dexitA (ModelA.amallocD RESV) ModelA.afreeD RNG gzst ZHooksD.G0
               (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) d g1 gh1 st _ _ RUN1 HG). }
    intros a1 d1 st1 RNG1 ms1 (HQ1 & EA1 & DS1 & DC1 & DA1).
    cbn [fst snd] in EA1, DS1, DC1, DA1. subst a1. rewrite TK1 in DA1.
    unfold GzOpenSAU.gz_error_postDA in HQ1. destruct HQ1 as (F1 & fc1 & HF1 & HQ1).
    unfold GzOpenSAU.gz_error_postCA in HQ1. cbv beta iota in HQ1.
    destruct HQ1 as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & LBL1
                     & -> & CP1 & BK1 & LK1 & Hrep2 & HIH1 & LKP).
    
    assert (CP1k : cpostA (GZFD - 48) (wz (spz - 48)) (Z_to_bv 64 RATPA) AL RNG LB LBL FK
                     (errxA (bmapA (DState.d_blocks d) LBL) p g) lo m1 st1 d1 m2 LBL1 fc1 B RNG1).
    { apply (GzDpostSeqAU.gz_call_post_depthA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS K_CL K_CSH K_XOS
               (GZFD - 48) GZERROR_DEPTH_A (wz (spz - 48)) (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK
               (errxA (bmapA (DState.d_blocks d) LBL) p g) lo B m1 m2 st1 d1 fc1).
      - exact HGEP.
      - exact DK1.
      - rewrite SPKV. exact SPG8.
      - rewrite SPKV. unfold GzCallAU.GZA_PAGE in PG0. lia.
      - rewrite SPKV. lia.
      - reflexivity.
      - intros HLT. destruct Hpre1k as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ1 & SW1 & _) _].
        rewrite SPKV in SZ1, SW1 |- *.
        apply (GzDpostSeqAU.shok_sub psegsAUS m1 (spz - 48 - (GZFD - 48)) (GZFD - 48) (spz - 48 - (GZFD - 48))
                 (GZFD - 48 - GZERROR_DEPTH_A) (conj SZ1 SW1)); clear - HLT LD G1 G5 DK1 HGEP; lia.
      - exact CP1.
      - intros a Ha. rewrite SPKV in Ha. apply XSHD. clear - Ha LD G3 G5 HGEP. lia. }
    pose proof CP1k as ((FPK1 & MI2 & _ & _ & AH2 & LR1 & AP1 & _) & _).
    
    pose proof Hpre1 as [(HEAP1 & _) _].
    assert (CLEAN2:prefix m2).
    { eapply cleared_prefix;[reflexivity|exact (proj2 (proj2 BK))|exact HEAP1|exact AP1|exact (stack_prefix m m1 lo spz CLEAN HA CHGL)]. }
    assert (WHI2 : GzCallAU.gz_whinvA psegsAUS m2 (bmapA (DState.d_blocks d1) LBL1) p g1).
    { pose proof Hpre as [(_ & LR0 & _) _].
      exact (GzErrWhinvPfAU.gz_error_whinv_keptA AHEAPS apresS sched_fp errno_addrA sys_fpA RATPA gz_defrep gz_infrep
               aclientS K_CL K_CH K_BEQ K_OXS K_IDEQ AL RNG RNG1 _ _ LB LBL LBL1 FK m m1 m2 d d1 p _ g g1
               AH0 LR0 Hrep HIH2 (HWI1' (conj HWK HWC)) AH2 LR1 AP1 LK1 LKP HIH1
               (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None HWK) eq_refl eq_refl eq_refl). }
    
    assert (FR2 : rw_cells psegsAUS m2 (spz - 48) (GzFwritePfAU.gzgu_frame j ra s0 s1 s2 s3)).
    { apply (DrvAgree.rw_cells_magree psegsAUS (fun a => spz - 48 <= a < spz) m1 m2 _ _); [| exact FR1 |].
      - intros a RA Ha.
        apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                 errno_addrA sys_fpA rt_cellsS glob_shzS aclientS K_CL K_CA
                 (GZFD - 48) (wz (spz - 48)) (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK
                 (errxA (bmapA (DState.d_blocks d) LBL) p g) lo B m1 m2 st1 d1 fc1 a CP1k).
        + rewrite SPKV. clear - Ha. lia.
        + clear - Ha G3. lia.
        + apply XSTK. clear - Ha G1. lia.
        + intros HXS. pose proof (K_XB a HXS) as HXB. clear - Ha G1 HA HXB. lia.
      - intros a Ha.
        change (Z.of_nat (cells_size (GzFwritePfAU.gzgu_frame j ra s0 s1 s2 s3))) with 48 in Ha. lia. }
    
    assert (IMG0 : AddrAUS.img_lo <= AddrAUS.img_hi) by (vm_compute; intros HC; discriminate HC).
    assert (IMG1 : AddrAUS.img_hi <= ABase.AIMG_HI) by (vm_compute; intros HC; discriminate HC).
    destruct GzWriteSAU.ticks_values_AU as (_ & ETW & ETF).
    assert (DKR : 0 < GZERROR_DEPTH_A <= GZFD - 48) by (clear - DK1 HGEP; lia).
    assert (DKR0 : 0 < GZFD - 48 <= GZFD - 48) by (clear - DK1 HGEP; lia).
    assert (AN1 : DState.d_alloc_n d <= DState.d_alloc_n d1) by (clear - DA1; lia).
    assert (AN2 : DState.d_alloc_n d1 + GzOpenS.GZERROR_TICKS < 2 ^ 31)
      by (rewrite DA1; unfold GzPutSAU.GZFWRITE_TICKS_AU,GzOpenS.GZERROR_TICKS in XTK;rewrite ETW in XTK; unfold GzOpenS.GZERROR_TICKS; clear - XTK; lia).
    assert (AN2k : DState.d_alloc_n d1 + GzPutSAU.GZFWRITE_TICKS_AU < 2 ^ 31) by (rewrite DA1; exact XTK).
    assert (RAEV4 : bv_unsigned (wz GzFwritePfAU.GZGU_200) mod 2 = 0) by (vm_compute; reflexivity).
    destruct (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 K_SN K_EN K_LPA K_LPX K_EZ IMG0 IMG1
                (GZFD - 48) GzPutSAU.GZFWRITE_TICKS_AU GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS AL RNG RNG1 m1 st d
                LB LBL FK (wz GzFwritePfAU.GZGU_172) (wz GzFwritePfAU.GZGU_200) (wz (spz - 48)) (Z_to_bv 64 RATPA)
                fc lo B (errxA (bmapA (DState.d_blocks d) LBL) p g) st1 d1 m2 LBL1 fc1
                Hpre1k PIN1 CP1k XLOC DKR RAEV4 DS1 DC1 AN1 AN2)
      as (Hpre2 & PIN2).
    destruct (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 K_SN K_EN K_LPA K_LPX K_EZ IMG0 IMG1
                (GZFD - 48) GzPutSAU.GZFWRITE_TICKS_AU (GZFD - 48) GzPutSAU.GZFWRITE_TICKS_AU AL RNG RNG1 m1 st d
                LB LBL FK (wz GzFwritePfAU.GZGU_172) (wz GzFwritePfAU.GZGU_200) (wz (spz - 48)) (Z_to_bv 64 RATPA)
                fc lo B (errxA (bmapA (DState.d_blocks d) LBL) p g) st1 d1 m2 LBL1 fc1
                Hpre1k PIN1 CP1k XLOC DKR0 RAEV4 DS1 DC1 AN1 AN2k)
      as (Hpre2k & _).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g1 LB LBL1 HIH1) as HIH12.
    pose proof Hpre2 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GS2 & _ & _ & (_ & _ & RIMG1 & RSHD1) & _) _].
    assert (RSTK1 : rng RNG1 (spz - 48) 48).
    { pose proof Hpre2 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (RST & _) & _) _].
      pose proof Hpre as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TOP & _)].
      rewrite SPV in TOP. apply (ExecF.rng_sub RNG1 _ _ (spz - 48) 48 RST); lia. }
    assert (R160 : 0 <= GzFwritePfAU.GZGU_172 < 2 ^ 64 /\ GzFwritePfAU.GZGU_172 mod 2 = 0)
      by (vm_compute; split; [split; [intros HC; discriminate HC | reflexivity] | reflexivity]).
    assert (R204 : 0 <= GzFwritePfAU.GZGU_200 < 2 ^ 64 /\ GzFwritePfAU.GZGU_200 mod 2 = 0)
      by (vm_compute; split; [split; [intros HC; discriminate HC | reflexivity] | reflexivity]).
    pose proof wlen_msg_lit as LITIN.
    
    assert (XBLK2 : forall a, errxA (bmapA (DState.d_blocks d1) LBL1) p g1 a ->
              exists k : ablk3, In (GzCallAU.to_ablockS k) (blocksA LB LBL1 FK)
                /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros a HX. destruct (w0_errx_blkA _ p g1 (LB ++ LBL1) m2 a Hrep2 HIH12 HX) as (k & Hin & HR).
      exists k. split; [| exact HR]. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin. }
    assert (XSTK2 : forall a, lo <= a -> ~ errxA (bmapA (DState.d_blocks d1) LBL1) p g1 a).
    { intros a Ha HX. destruct (XBLK2 a HX) as (k & Hin & HR).
      destruct (L3 _ _ _ _ _ _ AH2 Hin) as (_ & _ & HT).
      change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in HT. clear - HT HR Ha HA. lia. }
    assert (XSHD2 : forall a, 0 <= a < 2 ^ 47 -> ~ errxA (bmapA (DState.d_blocks d1) LBL1) p g1 (shadow_of a)).
    { intros a Ha HX. destruct (XBLK2 _ HX) as (k & Hin & HR). exact (K_OSH _ _ _ _ _ k a AH2 Hin Ha HR). }
    assert (XLOC2 : forall a, lfpA (Z_to_bv 64 RATPA) a -> ~ errxA (bmapA (DState.d_blocks d1) LBL1) p g1 a).
    { intros a Ha HX. destruct (XBLK2 a HX) as (k & Hin & HR).
      exact (K_OLOC _ _ _ _ _ (GzCallAU.to_ablockS k) a AH2 Hin HR Ha). }
    assert (XIMG1 : forall x, errxA (bmapA (DState.d_blocks d1) LBL1) p g1 x -> AddrAUS.img_hi <= x).
    { intros x HX. destruct (XBLK2 x HX) as (k & Hin & HR).
      pose proof (K_ABI _ _ _ _ _ _ AH2 Hin) as HT.
      change (AddrAUS.img_hi <= LibBlkMapA.ab3_addr k) in HT. clear - HT HR. lia. }
    
    eapply w0_impl_evtA.
    { rewrite (ret_pc_even _ (proj1 R160) (proj2 R160)).
      eapply (GzFwritePfAU.gzgu_p172AU RNG1 _ ni sz spz m2 F1 fc1);[exact RIMG1|exact NR|exact SR| |intros H;lia].
      intros _ y12. apply GzFwritePfAU.gzgu_p180AU;[exact RIMG1|].
      apply ExecF.evtF_done.
      match goal with |- ?P ?s => unify P (fun ms' : machine_state => ms' = s) end. reflexivity. }
    intros ms' ->. unfold GzFwritePfAU.gzgu_any.
    assert (SGM : bv_signed (wz (-2)) = GzWrite_m.ZW_STREAM_ERROR) by (vm_compute; reflexivity).
    
    assert (HA1 : gz_err g1 = ZIface.Z_MEM_ERROR -> gz_msg g1 = GzNoMsg).
    { intros E. unfold g1, gz_error_m in E. cbn in E. discriminate E. }
    assert (RQ1 : forall s, Some GzPut_m.MSG_SIZET = Some s ->
              forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g1 s))).
    { intros s E b. injection E as <-. apply (GzPutRunPf.msg_req_ok g1 GzPut_m.MSG_SIZET b HPATH).
      vm_compute. intros HC. discriminate HC. }
    assert (TKG : ZHooksS.gs_tick (ZHooksS.gs0 d1) = DState.d_alloc_n d1) by reflexivity.
    pose proof Hpre2 as [_ (_ & _ & _ & _ & _ & _ & _ & AN0 & _)].
    destruct (GzWriteLenRunF.gz_runL_nowf_grants gzst 1 1 ZHooksD.G0
                (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET))
                (gz_blks g1) _ (ZHooksS.gs0 d1)
                (GzCompRunNoWf.gz_error_runL_nowf ZHooksD.G0 g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET)
                   (gz_blks g1) HA1 (Permutation_refl _) RQ1)
                eq_refl ltac:(rewrite TKG; exact AN0)
                ltac:(rewrite TKG; unfold GzOpenS.GZERROR_TICKS in AN2; clear - AN2; lia))
      as (ga2 & gh2 & RUN2 & GR2 & (kept2 & PM2 & (alloc2 & EA2))).
    eapply (ZliftDexitA.zliftS_then_dA (ModelA.amallocD RESV) ModelA.afreeD RNG1 gzst (Z * gzst)%type ZHooksD.G0 _
              (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET))
              (fun p0 => ZIface.sret (0, fst p0) (snd p0)) (fun g0 => (0, g0)) d1 st1 _ _ _).
    { reflexivity. }
    { intros a g0. reflexivity. }
    { eapply (ZliftTblA.zliftS_tblA (ModelA.amallocD RESV) ModelA.afreeD RNG1 gzst ZHooksD.G0 _ d1 ga2 gh2 st1 _ _
                RUN2).
      eapply REPORT;
        [ exact CLEAN2 | reflexivity | discriminate | exact Ha0' | exact P0 | exact SGM | unfold gz_s32, GzWrite_m.ZW_STREAM_ERROR; lia | | exact HPATH | exact Hrep2
        | exact HIH1 | exact (proj1 PIN2) | exact Hpre2 ].
      unfold GzErrorCaseStmtSAU.gzerr_msg_okA. cbv iota beta.
      assert (UA : bv_unsigned (wz AddrAUS.d_gzwrite____str__1) = AddrAUS.d_gzwrite____str__1)
        by (vm_compute; reflexivity).
      rewrite UA.
      destruct (GzErrLitPfAU.gz_err_lit_branchA sched_fp errno_addrA sys_fpA glob_shzS str_out K_SOR K_LITSH
               RNG1 m2 aclientS (blocksA LB LBL1 FK) (wz (spz - 48)) (Z_to_bv 64 RATPA)
               AddrAUS.d_gzwrite____str__1 GzPut_m.MSG_SIZET (bmapA (DState.d_blocks d1) LBL1) p g1
               LITIN MI2 GS2 RIMG1 RSHD1 XIMG1)
           as (CSTR & PPOS & SHORT & slack & SL & KEEP & SH & SEP & BOUND).
      split;[exact CSTR|]. split;[exact PPOS|]. split.
      { assert (I:AddrAUS.img_hi <=p+120).
        { apply XIMG1. unfold GzOpenSAU.gz_error_xA. left;lia. }
        assert (J:AddrAUS.d_gzwrite____str__1 <=AddrAUS.img_hi) by (apply Z.leb_le;vm_compute;reflexivity).
        clear -I J HPB;lia. }
      split;[exact SHORT|]. exists slack. split;[exact SL|]. split;[exact KEEP|]. split;[exact SH|].
      split;[unfold GzOpenSAU.gz_msg_roA;split;apply Z.leb_le;vm_compute;reflexivity|].
      split;[exact (K_DIAG _ GS2)|exact (conj SEP BOUND)]. }
    
    intros a2 gh2' ERUN2 d2 st2 RNG2 ms2 (HQ2 & TBL2) DS2 DC2 DA2.
    unfold GzOpenSAU.gz_error_postDA in HQ2. destruct HQ2 as (F2 & fc2 & HF2 & HQ2).
    unfold GzOpenSAU.gz_error_postCA in HQ2. cbv beta iota in HQ2.
    destruct HQ2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5''
                     & t6'' & m3 & LBL2 & -> & CP2 & BK2 & LK2 & Hrep3 & HIH3 & LKP2).
    
    assert (CP2k : cpostA (GZFD - 48) (wz (spz - 48)) (Z_to_bv 64 RATPA) AL RNG1 LB LBL1 FK
                     (errxA (bmapA (DState.d_blocks d1) LBL1) p g1) lo m2 st2 d2 m3 LBL2 fc2 B RNG2).
    { apply (GzDpostSeqAU.gz_call_post_depthA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS K_CL K_CSH K_XOS
               (GZFD - 48) GZERROR_DEPTH_A (wz (spz - 48)) (Z_to_bv 64 RATPA) AL RNG1 RNG2 LB LBL1 LBL2 FK
               (errxA (bmapA (DState.d_blocks d1) LBL1) p g1) lo B m2 m3 st2 d2 fc2).
      - exact HGEP.
      - exact DK1.
      - rewrite SPKV. exact SPG8.
      - rewrite SPKV. unfold GzCallAU.GZA_PAGE in PG0. clear - PG0 SPV HA LD G1 G2 G3 G4 G5 DK1 HGEP. lia.
      - rewrite SPKV. lia.
      - reflexivity.
      - intros HLT. destruct Hpre2k as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ1 & SW1 & _) _].
        rewrite SPKV in SZ1, SW1 |- *.
        apply (GzDpostSeqAU.shok_sub psegsAUS m2 (spz - 48 - (GZFD - 48)) (GZFD - 48) (spz - 48 - (GZFD - 48))
                 (GZFD - 48 - GZERROR_DEPTH_A) (conj SZ1 SW1)); clear - HLT LD G1 G5 DK1 HGEP; lia.
      - exact CP2.
      - intros a Ha. rewrite SPKV in Ha. apply XSHD2. clear - Ha LD G3 G5 HGEP. lia. }
    pose proof CP2k as ((FPK2 & MI3 & ST3 & _ & AH3 & LR2 & AP2 & _) & _).
    rewrite SPKV in ST3.
    
    assert (FR3 : rw_cells psegsAUS m3 (spz - 48) (GzFwritePfAU.gzgu_frame j ra s0 s1 s2 s3)).
    { apply (DrvAgree.rw_cells_magree psegsAUS (fun a => spz - 48 <= a < spz) m2 m3 _ _); [| exact FR2 |].
      - intros a RA Ha.
        apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                 errno_addrA sys_fpA rt_cellsS glob_shzS aclientS K_CL K_CA
                 (GZFD - 48) (wz (spz - 48)) (Z_to_bv 64 RATPA) AL RNG1 RNG2 LB LBL1 LBL2 FK
                 (errxA (bmapA (DState.d_blocks d1) LBL1) p g1) lo B m2 m3 st2 d2 fc2 a CP2k).
        + rewrite SPKV. clear - Ha. lia.
        + clear - Ha G3. lia.
        + apply XSTK2. clear - Ha G1. lia.
        + intros HXS. pose proof (K_XB a HXS) as HXB. clear - Ha G1 HA HXB. lia.
      - intros a Ha.
        change (Z.of_nat (cells_size (GzFwritePfAU.gzgu_frame j ra s0 s1 s2 s3))) with 48 in Ha. lia. }
    
    assert (RIMG2 : rng RNG2 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
    { apply (AFpZone.rng_fpk AL RNG1 RNG2 _ _ FPK2 RIMG1). apply AFpZone.zapart_img. clear - IMG1. lia. }
    assert (RSTK2 : rng RNG2 (spz - 48) 48).
    { apply (AFpZone.rng_fpk AL RNG1 RNG2 _ _ FPK2 RSTK1). apply AFpZone.zapart_atop. clear - HA G1. lia. }
    
    rewrite (ret_pc_even _ (proj1 R204) (proj2 R204)).
    apply (GzFwritePfAU.gzgu_p200AU RNG2 _ spz m3 F2 fc2); [exact RIMG2 |].
    apply GzFwritePfAU.gzgu_p236AU;[exact RIMG2|].
    eapply (GzFwritePfAU.gzgu_epiAU RNG2 _ spz lo m3 F2 fc2 j ra s0 s1 s2 s3);
      [exact RIMG2 | exact RSTK2 | exact MI3 | exact ST3 | exact G1 | exact G3 | exact FR3 |].
    intros ST4. apply ExecF.evtF_done.
    
    pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS K_TR K_MO K_AL
                  (GZFD - 48) (wz (spz - 48)) (Z_to_bv 64 RATPA) AL RNG RNG1 RNG2 LB LBL LBL1 LBL2 FK
                  (errxA (bmapA (DState.d_blocks d) LBL) p g) (errxA (bmapA (DState.d_blocks d1) LBL1) p g1)
                  lo B m1 m2 m3 st1 st2 d1 d2 fc1 fc2 CP1k CP2k) as CPT.
    pose proof Hpre as [(_ & LR0 & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDS0 & _)].
    pose proof CP1 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LKL1 & _) & _ & ND1 & _).
    destruct HIH as (ND0 & HIHr).
    assert (XINC : forall a, errxA (bmapA (DState.d_blocks d) LBL) p g a
                             -> GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a).
    { intros a HX. exact (w0_errx_fpA _ p g a ND0 HX). }
    assert (XINC2 : forall a, errxA (bmapA (DState.d_blocks d1) LBL1) p g1 a
                              -> GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a).
    { intros a HX. unfold GzOpenSAU.gz_error_xA in HX. unfold GzStateBlkA.gzfpA.
      destruct HX as [HX | [HX | (b & HF & _)]].
      - left. clear - HX. lia.
      - left. clear - HX. lia.
      - exfalso. unfold gz_msg_freed, g1, gz_error_m in HF. cbn in HF. discriminate HF. }
    assert (CPF : cpostA GZFD (Z_to_bv 64 spz) (Z_to_bv 64 RATPA) AL RNG LB LBL FK
                    (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m st2 d2 m3 LBL2 fc2 B RNG2).
    { apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
               rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
               aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
               GZFD (GZFD - 48) GzPutSAU.GZFWRITE_TICKS_AU AL RNG m st d LB LBL FK ra (Z_to_bv 64 spz)
               (wz (spz - 48)) (Z_to_bv 64 RATPA) fc fc2 lo B m1 m3 m3
               (fun a => errxA (bmapA (DState.d_blocks d) LBL) p g a
                         \/ errxA (bmapA (DState.d_blocks d1) LBL1) p g1 a)
               (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) st2 d2 LBL2 RNG2 Hpre).
      - rewrite SPV, SPKV. clear. lia.
      - rewrite SPV, SPKV. clear. lia.
      - clear - DK1 HGEP. lia.
      - rewrite SPKV. exact SP8.
      - rewrite SPV, SPKV. exact CHG1.
      - exact CPT.
      - rewrite SPV, SPKV. split; [intros x Hx; exact Hx | intros x _; reflexivity].
      - exact MI3.
      - rewrite SPV, SPKV. exact (proj2 (stk_split psegsAUS m3 lo (spz - 48) spz ST4 ltac:(lia))).
      - intros a [HX | HX]; [exact (XINC a HX) | exact (XINC2 a HX)].
      - intros a Ha HX. rewrite SPV, SPKV in Ha.
        assert (RA : 0 <= a < 2 ^ 47) by (clear - Ha G1 G3 G5; lia).
        destruct HX as [HX | HX]; [exact (XSHD a RA HX) | exact (XSHD2 a RA HX)]. }
    
    assert (EQ2 : Prog.MRet (a2, gh2') = Prog.MRet (ga2, gh2)) by (rewrite <- ERUN2; exact RUN2).
    injection EQ2 as -> ->.
    cbn [snd] in TBL2.
    assert (EIN3 : gz_in ga2 = gz_in g1) by (rewrite EA2; destruct alloc2; reflexivity).
    assert (ESZ3 : gz_size ga2 = gz_size g1) by (rewrite EA2; destruct alloc2; reflexivity).
    assert (ENI3 : gz_next_in ga2 = gz_next_in g1) by (rewrite EA2; destruct alloc2; reflexivity).
    assert (EMD3 : gz_mode ga2 = gz_mode g) by (rewrite EA2; destruct alloc2; reflexivity).
    assert (EHV3 : gz_have ga2 = gz_have g) by (rewrite EA2; destruct alloc2; reflexivity).
    assert (WOK3 : GzWriteRun.gz_wokw ga2).
    { rewrite EA2. exact (GzErrorRun.gz_error_m_wokw g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET) alloc2
                            (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None HWK)). }
    assert (WHI3 : GzCallAU.gz_whinvA psegsAUS m3 (bmapA (DState.d_blocks d2) LBL2) p ga2).
    { exact (GzErrWhinvPfAU.gz_error_whinv_keptA AHEAPS apresS sched_fp errno_addrA sys_fpA RATPA gz_defrep gz_infrep
               aclientS K_CL K_CH K_BEQ K_OXS K_IDEQ AL RNG1 RNG2 _ _ LB LBL1 LBL2 FK m2 m2 m3 d1 d2 p _ g1 ga2
               AH2 LR1 Hrep2 HIH12 WHI2 AH3 LR2 AP2 LK2 LKP2 HIH3 WOK3 EIN3 ESZ3 ENI3). }
    unfold GzWriteSAU.gz_w_postAU. cbv beta iota.
    exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', F2, fc2, m3, LBL2.
    split; [reflexivity |].
    split; [exact CPF |].
    split.
    { exact (GzKeepTransAU.gz_bkeep_transA d d1 d2 LBL LBL1 _ _ _ BK1 BK2 LKL1 XINC XINC2). }
    split.
    { apply (GzKeepTransAU.gz_lkeep_transA AHEAPS K_IDEQ d d1 d2 LBL LBL1 LBL2 LB FK AL RNG1 _ m2 LK1 LK2 LR0 LR1 AH2).
      exact (GzKeepTransAU.gz_mid_lookupA d d1 d2 (ZHooksS.gs_log gh2) (DState.d_alloc_n d) (DState.d_alloc_n d1)
               (DState.d_alloc_n d1 + 1) IDS0 AN1 ND1 TBL2 GR2). }
    unfold GzWriteSAU.gz_ahandleAU, GzLeafStateAU.gz_handle_invA.
    split; [| exact HIH3].
    split; [exact Hrep3 |]. split.
    - intros E. exfalso. rewrite EMD3, HM in E. unfold GZ_WRITE, GZ_READ in E. clear - E. lia.
    - intros _. split; [rewrite EHV3; exact HH | exact WHI3].
  Qed.
End GzWriteWLenA.
