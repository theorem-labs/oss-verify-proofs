(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MessageStringAU GzPutsPfAU PutsScanAU PutsHeadAU PutsModelAU PutsReadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDriverInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzPutSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteFrameAU GzErrWhinvPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require NativeWriteSpecAU PinnedSequenceAU LocPin0SAU LocPin0InstSAU GzBufAsanKeepAU GzPostFoldAU GzFpKeepSAU GzRclientLawsAU GzAclientDownAU GzKeepTransAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WriterClientAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterDirectAU PublicWriteModelAU GzErrorCaseStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf GzWriteRunNoWf.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePf2AU GzWriteWPreWalkAU.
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

Section PublicWrite.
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
    (GzPutSAU.GZPUTS_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A 4096).

  Hypothesis HDF : GzWriteDSAU.GZPUTS_FRAME_AU <= GZFD.
  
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
                     str_out gz_defrep gz_infrep GZERROR_DEPTH_A LOCPS (fun _ _ msg _ => msg=None).

  #[local] Abbreviation GZWD := (GzWriteSAU.GZWRITE_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation HULL := (WriterDirectAU.gwdA_hull glob_shzS aclientS).
  #[local] Abbreviation KEEP := (GzCallAU.gz_str_keptA sched_fp errno_addrA sys_fpA aclientS).
  Hypothesis room : GZFD-48=GZWD.
  Hypothesis write : @NativeWriteSpecAU.gz_write_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV
      gz_defrep gz_infrep aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A.
  Hypothesis K_AWIN : GzCallAU.GZA_AHEAP_WIN AHEAPS.
  Hypothesis K_CDN : GzAclientDownAU.GZA_ACLIENT_DOWN aclientS.
  Hypothesis K_CRL : WriterClientAU.GZA_ACLIENT_RELIST aclientS.
  Hypothesis K_BAK : @GzBufAsanKeepAU.GZA_BUF_ASAN_KEEP rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS.

  #[local] Notation w0_impl_evtA := (PublicWriteFrameAU.w0_impl_evtA).
  #[local] Notation w0_freed_inA := (PublicWriteFrameAU.w0_freed_inA).
  #[local] Notation w0_freed_not_inA := (PublicWriteFrameAU.w0_freed_not_inA).
  #[local] Notation w0_bmap_lookupA := (PublicWriteFrameAU.w0_bmap_lookupA).
  #[local] Notation w0_self_blkA := (PublicWriteFrameAU.w0_self_blkA gz_defrep gz_infrep).
  #[local] Notation w0_errx_blkA := (PublicWriteFrameAU.w0_errx_blkA gz_defrep gz_infrep).
  #[local] Notation w0_errx_fpA := (PublicWriteFrameAU.w0_errx_fpA).

  Hypothesis concrete_heap : forall L R s blocks mem,
    AHEAPS L R s blocks mem -> AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R s blocks mem.
  Hypothesis concrete_runtime : forall mem, rt_cellsS mem -> RtCellsA.rt_cellsA mem.

  Theorem active :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf : Z) (src : list Z) (lo B : Z),
      let len:=GzWrite_m.zlen src in bv_unsigned a0=p -> 0<p -> bv_unsigned a1=buf -> len<2^31 ->
      ahandleA m d LBL p g -> gz_mode g = GZ_WRITE -> (gz_err g = ZIface.Z_OK \/ gz_again g <> 0) ->
      0<buf -> Mem.bytes_at psegsAUS m buf (GzStateP.zbytes (src++[0])) ->
      Forall (fun c=>0<c<256) src -> (exists k, In k LB /\ LibBlkMapA.ab3_addr k<=buf /\
        buf+len+1<=LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k) ->
      KEEP (blocksA LB LBL FK) sp tp buf (len+1) -> HULL buf len -> TrampSysStmt2SAU.buf_asanA m RNG buf len ->
      (forall x,buf<=x<buf+len+1 -> ~GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g x) ->
      gz_pos g+gz_skip g+gz_have g+len<=GZ_OFF_MAX ->
      (gz_size g=0 -> 2*gz_want g<=ABase.AREQMAX) ->
      lpinA m tp ->
      call_preA GZFD GzPutSAU.GZPUTS_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzPutSAU.gzputs_zAU RESV g buf src d) st
        (w_postA GZFD ahandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzputs) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf src lo B len Ha0 P0 Ha1 LEN HAH HM HEA BUF CSTR CHARS (key & INKEY & LOW & HIGH) KEEPFULL HULL0 BA SEPFULL POS REQ PIN Hpre.
    assert (LS:len=Z.of_nat (length src)) by reflexivity.
    assert (BS:GzWrite_m.byte_list src) by (clear -CHARS; induction CHARS;constructor;auto;lia).
    assert (LRNG:0<=len<2^31) by lia.
    assert (KEPT:KEEP (blocksA LB LBL FK) sp tp buf len) by (intros x HX;apply KEEPFULL;lia).
    assert (SEP:forall x,buf<=x<buf+len -> ~GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g x) by (intros x HX;apply SEPFULL;lia).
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
    pose proof HDF as HK. unfold GzWriteDSAU.GZPUTS_FRAME_AU in HK.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZFD GzPutSAU.GZPUTS_TICKS_AU 48 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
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
    unfold GzPutSAU.gzputs_zAU.
    pose proof Ha0 as Ha0'. pose proof Ha1 as Hbuf.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a0 p Ha0) as E0. subst a0.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a1 buf Ha1) as E1. subst a1.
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
    { exact (PutsHeadAU.enter RNG p (gz_err g) (gz_again g) spz lo m F fc
               (Z_to_bv 64 (gz_err g))
               ra gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 s1 (wz buf) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6
               MI ST G1 G2 G3 G4 RIMG RSTK P0 CMD SB BK FB APART CELLS HE ERR AGR HEA). }
    intros ms' (y12 & y13 & y14 & j & m1 & -> & MU & WM & MI1 & ST1 & FR1).
    unfold GzPutsPfAU.gzsu_any.
    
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
    assert (RAEV : bv_unsigned (wz GzPutsPfAU.GZSU_164) mod 2 = 0) by (vm_compute; reflexivity).
    assert (RAEV2 : bv_unsigned (wz GzPutsPfAU.GZSU_204) mod 2 = 0) by (vm_compute; reflexivity).
    assert (DKP : GZERROR_DEPTH_A <= GZFD - 48 /\ GzWriteDSAU.GZWRITE_FRAME_AU <= GZFD - 48).
    { unfold GzPutSAU.GZPUTS_DEPTH_AU, GzWriteDSAU.GZPUTS_FRAME_AU. clear - HDW. lia. }
    destruct DKP as (DK1 & DK2).
    assert (PUSH := GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                      sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                      HPF L1 K_SPUSH K_EPUSH).
    
    assert (Hpre1 : call_preA GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS AL RNG m1 st d LB LBL FK
                      (wz GzPutsPfAU.GZSU_164) (wz (spz - 48)) (Z_to_bv 64 RATPA) fc lo B).
    { apply (PUSH GZFD GzPutSAU.GZPUTS_TICKS_AU GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS AL RNG m m1 st d LB LBL FK
               ra (wz GzPutsPfAU.GZSU_164) (Z_to_bv 64 spz) (Z_to_bv 64 RATPA) fc (spz - 48) lo B Hpre).
      - exact HGEP.
      - rewrite SPV. lia.
      - rewrite SPV. lia.
      - lia.
      - rewrite SPV. replace (spz - (spz - 48)) with 48 by lia. reflexivity.
      - unfold GzPutSAU.GZPUTS_TICKS_AU. destruct GzWriteSAU.ticks_values_AU as (_ & ET & _). rewrite ET. unfold GzOpenS.GZERROR_TICKS. lia.
      - exact RAEV.
      - rewrite SPV. exact CHG1.
      - exact MI1.
      - exact ST1. }
    assert (Hpre1k : call_preA (GZFD - 48) GzPutSAU.GZPUTS_TICKS_AU AL RNG m1 st d LB LBL FK
                       (wz GzPutsPfAU.GZSU_164) (wz (spz - 48)) (Z_to_bv 64 RATPA) fc lo B).
    { apply (PUSH GZFD GzPutSAU.GZPUTS_TICKS_AU (GZFD - 48) GzPutSAU.GZPUTS_TICKS_AU AL RNG m m1 st d LB LBL
               FK ra (wz GzPutsPfAU.GZSU_164) (Z_to_bv 64 spz) (Z_to_bv 64 RATPA) fc (spz - 48) lo B Hpre).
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
    pose proof (HGE (wz GzPutsPfAU.GZSU_164) (wz (spz - 48)) gp (Z_to_bv 64 RATPA) t0 t1 t2 (wz p) (wz buf) (wz p)
                  (wz 0) (wz 0) y13 y14 a5 a6 a7 s2 (wz (-1)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc AL RNG m1 st d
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
    
    eapply (PutsModelAU.after_clear RESV _ _ _ _ g buf src); [exact HM|exact HEA|exact HWK|exact LEN|exact BS|exact HG|].
    intros d1 st1 RNG1 ms1 HQ1 DS1 DC1 DA1.
    set (g1 := gz_error_m g ZIface.Z_OK None None) in *.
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
    
    assert (WHI2 : GzCallAU.gz_whinvA psegsAUS m2 (bmapA (DState.d_blocks d1) LBL1) p g1).
    { pose proof Hpre as [(_ & LR0 & _) _].
      exact (GzErrWhinvPfAU.gz_error_whinv_keptA AHEAPS apresS sched_fp errno_addrA sys_fpA RATPA gz_defrep gz_infrep
               aclientS K_CL K_CH K_BEQ K_OXS K_IDEQ AL RNG RNG1 _ _ LB LBL LBL1 FK m m1 m2 d d1 p _ g g1
               AH0 LR0 Hrep HIH2 (HWI1' (conj HWK HWC)) AH2 LR1 AP1 LK1 LKP HIH1
               (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None HWK) eq_refl eq_refl eq_refl). }
    
    assert (FR2 : rw_cells psegsAUS m2 (spz - 48) (GzPutsPfAU.gzsu_frame j ra s0 s1 s2 s3)).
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
        change (Z.of_nat (cells_size (GzPutsPfAU.gzsu_frame j ra s0 s1 s2 s3))) with 48 in Ha. lia. }
    
    assert (IMG0 : AddrAUS.img_lo <= AddrAUS.img_hi) by (vm_compute; intros HC; discriminate HC).
    assert (IMG1 : AddrAUS.img_hi <= ABase.AIMG_HI) by (vm_compute; intros HC; discriminate HC).
    destruct GzWriteSAU.ticks_values_AU as (_ & ETW & ETF).
    assert (DKR : 0 < GZFD - 48 <= GZFD - 48) by (clear - DK1 HGEP; lia).
    assert (AN1 : DState.d_alloc_n d <= DState.d_alloc_n d1) by (clear - DA1; lia).
    assert (AN2 : DState.d_alloc_n d1 + GzWriteSAU.GZWRITE_TICKS_AU < 2 ^ 31)
      by (rewrite DA1, ETW; unfold GzPutSAU.GZPUTS_TICKS_AU,GzOpenS.GZERROR_TICKS in XTK;rewrite ETW in XTK; clear - XTK; lia).
    destruct (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 K_SN K_EN K_LPA K_LPX K_EZ IMG0 IMG1
                (GZFD - 48) GzPutSAU.GZPUTS_TICKS_AU (GZFD - 48) GzWriteSAU.GZWRITE_TICKS_AU AL RNG RNG1 m1 st d
                LB LBL FK (wz GzPutsPfAU.GZSU_164) (wz GzPutsPfAU.GZSU_204) (wz (spz - 48)) (Z_to_bv 64 RATPA)
                fc lo B (errxA (bmapA (DState.d_blocks d) LBL) p g) st1 d1 m2 LBL1 fc1
                Hpre1k PIN1 CP1k XLOC DKR RAEV2 DS1 DC1 AN1 AN2)
      as (Hpre2 & PIN2).

    pose proof Hpre as [(_ & LR0 & _)
      (_ & _ & _ & _ & _ & _ & _ & AN0 & _ & _ & IDS & TOP & _)].
    pose proof Hpre2 as [(_ & _ & ND1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FP1 & _) _].
    pose proof HIH as (ND0 & HIN0 & _).
    pose proof CP1k as ((_ & _ & ST2 & _ & _ & _ & _ & _ & _ & _ & KP1 & _) & _).
    rewrite SPKV in ST2. rewrite SPV in TOP.
    set (X := errxA (bmapA (DState.d_blocks d) LBL) p g) in *.
    set (Y := GzStateBlkA.gzfpA (bmapA (DState.d_blocks d1) LBL1) p g1).
    set (Z0 := GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) in *.
    assert (XINC: forall a, X a -> Z0 a) by (intros a H;exact (w0_errx_fpA _ p g a ND0 H)).
    assert (YINC: forall a, Y a -> Z0 a).
    { intros a [S|(b & k & IN & NS & BM & HR)];[left;exact S|].
      destruct (PublicWriteModelAU.cleared_blocks g b (proj1 (NoDup_ListNoDup _) ND0) IN) as (IO & NF).
      destruct (HIN0 b IO) as (ko & BM0 & IO0).
      destruct (w0_bmap_lookupA _ _ b ko LR0 BM0) as (e & HE0 & ID0).
      pose proof (LKP b e HE0 NF) as HE1.
      pose proof (LK1 b e ko HE0 HE1 BM0) as IO1.
      destruct (w0_bmap_lookupA _ _ b k LR1 BM) as (e' & HE' & ID').
      rewrite HE1 in HE'. injection HE' as <-.
      assert (E:k=ko).
      { apply (K_IDEQ AL RNG1 _ _ m2 k ko AH2).
        - unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
          exact (LibBlkMapA.bmapA_In _ _ _ _ BM).
        - unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact IO1.
        - congruence. }
      subst k. right. exists b,ko. exact (conj IO (conj NS (conj BM0 HR))). }
    assert (F2: stk psegsAUS m2 (spz-48) spz).
    { pose proof (Frame.stk_release psegsAUS m2 lo (spz-48) _ ST2 FR2 ltac:(lia)) as S.
      change (stk psegsAUS m2 lo (spz-48+48)) in S. replace (spz-48+48) with spz in S by lia.
      exact (proj2 (stk_split psegsAUS m2 lo (spz-48) spz S ltac:(lia))). }
    assert (CPERR:cpostA GZFD (wz spz) (wz RATPA) AL RNG LB LBL FK X lo m st1 d1 m2 LBL1 fc1 B RNG1).
    { eapply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
               rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
               aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
               GZFD (GZFD-48) GzPutSAU.GZPUTS_TICKS_AU AL RNG m st d LB LBL FK ra (wz spz)
               (wz (spz-48)) (wz RATPA) fc fc1 lo B m1 m2 m2 X X st1 d1 LBL1 RNG1 Hpre).
      - rewrite SPV, SPKV;lia.
      - rewrite SPV, SPKV;lia.
      - lia.
      - rewrite SPKV; exact SP8.
      - rewrite SPV, SPKV;exact CHG1.
      - exact CP1k.
      - split;[intros x Hx;exact Hx|intros x _;reflexivity].
      - exact MI2.
      - rewrite SPV, SPKV;exact F2.
      - trivial.
      - intros a Ha. rewrite SPV,SPKV in Ha. apply XSHD;lia. }
    assert (SX:forall a,buf<=a<buf+len -> ~X a) by (intros a H A;exact (SEP a H (XINC a A))).
    assert (HCDP:0<GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
    { clear -HGEP. unfold GzWriteSAU.GZCOMP_DEPTH_AU, GzWriteSAU.GZCOMP_NOREC_DEPTH_AU, GzWriteSAU.GZCOMP_CALLEES_AU, GzWriteDSAU.GZCOMP_FRAME_AU;lia. }
    assert (CSTR2:Mem.bytes_at psegsAUS m2 buf (zbytes (src++[0]))).
    { eapply (WriterDirectAU.gwdA_post_bytes AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A K_CL HCDP);[exact CPERR|exact KEEPFULL|intros x H T;exact (SEPFULL x ltac:(lia) (XINC x T))| |exact CSTR].
      unfold zbytes. rewrite length_map,length_app. cbn. lia. }
    assert (KEPT2:KEEP (blocksA LB LBL1 FK) (wz (spz-48)) (wz RATPA) buf len).
    { intros a H. destruct (KEPT a H) as (C&N). split;[|exact N].
      rewrite SPKV. apply (K_CDN _ spz (spz-48) a ltac:(lia)).
      apply (K_CRL LB LBL LBL1 FK spz a);[rewrite <- SPV;exact C|].
      intros k KI HR. destruct (KP1 k KI) as [I|O];[exact I|exfalso;exact (SX a H (O a HR))]. }
    assert (BA2:TrampSysStmt2SAU.buf_asanA m2 RNG1 buf len).
    { eapply (K_BAK GZFD GzPutSAU.GZPUTS_TICKS_AU AL RNG RNG1 m m2 st st1 d d1 LB LBL LBL1 FK ra (wz spz)
         (wz RATPA) fc fc1 lo B X buf len Hpre);[lia|lia|exact CPERR|exact KEPT|exact HULL0|exact SX| |exact BA].
      intros a H. eapply (WriterDirectAU.gwdA_fp_amem AHEAPS gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A K_AWIN HCDP);[exact AH0|exact Hrep|exact HIH2|exact (XINC a H)]. }
    assert (SY:forall a,buf<=a<buf+len -> ~Y a) by (intros a H A;exact (SEP a H (YINC a A))).
    pose proof (proj1 (proj2 (proj2 FP1))) as RIMG1.
    assert (RP1 : 0 <= GzPutsPfAU.GZSU_164 < 2 ^ 64 /\ GzPutsPfAU.GZSU_164 mod 2 = 0)
      by (vm_compute; split; [split; [intros HC; discriminate HC | reflexivity] | reflexivity]).
    assert (RP2 : 0 <= GzPutsPfAU.GZSU_204 < 2 ^ 64 /\ GzPutsPfAU.GZSU_204 mod 2 = 0)
      by (vm_compute; split; [split; [intros HC; discriminate HC | reflexivity] | reflexivity]).
    rewrite (ret_pc_even _ (proj1 RP1) (proj2 RP1)).
    assert (LIVE:In (GzCallAU.to_ablockS key) (blocksA LB LBL1 FK)).
    { unfold GzCallAU.gz_blocksA; apply in_or_app; left;apply in_map;apply in_or_app;auto. }
    assert (origin:GzipDriverInputAU.permitted AL buf len).
    { eapply GzipDriverInputAU.allocated;[exact (concrete_heap _ _ _ _ _ AH2)|exact LIVE|exact LOW|lia]. }
    assert (DATA:MessageStringAU.string_data RNG1 m2 buf src).
    { destruct key as [[kid base] size]. cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in LOW,HIGH.
      eapply (PutsReadAU.arena_string AL RNG1 _ _ m2 kid base size buf);[exact (concrete_heap _ _ _ _ _ AH2)|exact LIVE|exact LOW|unfold Prelim.zlength;lia|unfold zbytes in CSTR2;rewrite map_app in CSTR2;exact CSTR2|exact CHARS]. }
    pose proof CP1k as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RTC2 & _ & SZ2 & _) & _).
    rewrite SPKV in SZ2.
    assert (DSCAN:4096<=GZFD-48) by (unfold GzPutSAU.GZPUTS_DEPTH_AU,GzWriteDSAU.GZPUTS_FRAME_AU;lia).
    assert (FLOOR:lo<=spz-48-(GZFD-48)) by lia.
    assert (AT:ATOP+4096<=lo) by (unfold GzCallAU.GZA_PAGE in PG0;lia).
    destruct (PutsScanAU.ready AL RNG1 _ _ m2 lo (spz-48) (GZFD-48) buf src (concrete_heap _ _ _ _ _ AH2)
      (concrete_runtime m2 RTC2) MI2 ST2 SZ2 AT FLOOR DSCAN ltac:(lia) RIMG1
      ltac:(eapply ExecF.rng_sub;[exact (proj1 FP1)|lia|clear -Hpre2 SPKV;destruct Hpre2 as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TOP & _)];rewrite SPKV in TOP;lia]) DATA) as [sl SC].
    eapply w0_impl_evtA with (P:=fun msx=>exists v0 v1 v2 b3 b4 b5 b6 b7 v3 v4 v5 v6 mx,
      msx=GzPutsPfAU.gzsu_any (wz GzPutsPfAU.GZSU_204) spz gp (wz RATPA) v0 v1 v2 (wz p) (wz len)
        (wz p) (wz buf) (wz len) b3 b4 b5 b6 b7 (wz buf) (wz (-1)) s4 s5 s6 s7 s8 s9 s10 s11
        v3 v4 v5 v6 F1 AddrAUS.f_gz_write fc1 mx /\ chg lo (spz-48) m2 mx /\ Mem.mem_inv psegsAUS mx /\ stk psegsAUS mx lo (spz-48)).
    { eapply (PutsScanAU.scan_to_write RNG1 _ spz lo (GZFD-48) m2 buf src sl);[exact LEN|exact DSCAN|pose proof (@GzDpostSeqAU.atop_hmA rc);lia|exact FLOOR|lia|exact ST2|exact SZ2|exact RIMG1|exact SC|].
      intros v0 v1 v2 b3 b4 b5 b6 b7 v3 v4 v5 v6 mx CH MX SX0. apply ExecF.evtF_done.
      exists v0,v1,v2,b3,b4,b5,b6,b7,v3,v4,v5,v6,mx. split;[reflexivity|exact (conj CH (conj MX SX0))]. }
    intros msx (v0 & v1 & v2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & mx & -> & CH & MX & SX0). unfold GzPutsPfAU.gzsu_any.
    assert (PREX:call_preA (GZFD-48) GzWriteSAU.GZWRITE_TICKS_AU AL RNG1 mx st1 d1 LB LBL1 FK (wz GzPutsPfAU.GZSU_204) (wz (spz-48)) (wz RATPA) fc1 lo B).
    { eapply HPF;[exact Hpre2|rewrite SPKV;exact FLOOR|exact MX|rewrite SPKV;exact CH]. }
    assert (PINX:lpinA mx (wz RATPA)) by (eapply K_LPF;[exact PIN2|exact HA|exact CH]).
    assert (BKX:forall k,In k (LB++LBL1) -> 0<=LibBlkMapA.ab3_addr k /\ 0<=LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP).
    { intros k I. assert (J : In (GzCallAU.to_ablockS k) (blocksA LB LBL1 FK)) by (unfold GzCallAU.gz_blocksA;apply in_or_app;left;apply in_map;exact I). exact (L3 _ _ _ _ _ _ AH2 J). }
    destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m2 mx _ p g1 (LB++LBL1) lo (spz-48)
      Hrep2 (GzWriteIdlePfAU.gzwi_in_heap_app _ g1 LB LBL1 HIH1) BKX HP0 HPB HA CH) as (REPX & WHX).
    assert (WH:GzWriteSAU.gz_whandleAU gz_defrep gz_infrep mx d1 LBL1 p g1) by exact (conj HM (conj REPX (conj HH (conj (WHX WHI2) HIH1)))).
    assert (CPS:cpostA (GZFD-48) (wz (spz-48)) (wz RATPA) AL RNG1 LB LBL1 FK (fun _=>False) lo m2 st1 d1 mx LBL1 fc1 B RNG1).
    { eapply (GzDpostSeqAU.gz_call_post_frameA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 L2 L3 L5);[exact Hpre2|rewrite SPKV;exact CH|exact MX|rewrite SPKV;exact SX0]. }
    assert (BYX:Mem.bytes_at psegsAUS mx buf (zbytes src)).
    { unfold zbytes in CSTR2. rewrite map_app in CSTR2. apply Mem.bytes_at_app in CSTR2 as (BY2 & _).
      eapply (WriterDirectAU.gwdA_post_bytes AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A K_CL HCDP);[exact CPS|exact KEPT2|intros x _ H;exact H|unfold zbytes;rewrite length_map;clear -LS;lia|exact BY2]. }
    assert (BAX:TrampSysStmt2SAU.buf_asanA mx RNG1 buf len).
    { eapply (K_BAK (GZFD-48) GzWriteSAU.GZWRITE_TICKS_AU AL RNG1 RNG1 m2 mx st1 st1 d1 d1 LB LBL1 LBL1 FK
          (wz GzPutsPfAU.GZSU_204) (wz (spz-48)) (wz RATPA) fc1 fc1 lo B (fun _=>False) buf len Hpre2);
        [lia|lia|exact CPS|exact KEPT2|exact HULL0|intros x _ H;exact H|intros x H;destruct H|exact BA2]. }
    assert (FRX:rw_cells psegsAUS mx (spz-48) (GzPutsPfAU.gzsu_frame j ra s0 s1 s2 s3)).
    { eapply Frame.rw_cells_transport with (W:=[(lo,spz-48)]);[exact FR2|intros x H;apply (proj2 CH);exact (proj1 H)|exact (proj1 CH)|].
      cbn [Frame.disjoint_from fst snd]; split;[right;lia|exact I]. }
    pose proof (write (wz GzPutsPfAU.GZSU_204) (wz (spz-48)) gp (wz RATPA) v0 v1 v2 (wz p) (wz len)
       (wz p) (wz buf) (wz len) b3 b4 b5 b6 b7 (wz buf) (wz (-1)) s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6 F1 fc1
       mx AL RNG1 st1 d1 LB LBL1 FK p g1 buf len src lo B origin Ha0' Hbuf ltac:(apply unsigned_lit;lia) ltac:(lia) (fun _=>BUF)
       WH POS BYX ltac:(lia) BS KEPT2 HULL0 BAX SY REQ PINX ltac:(rewrite room in PREX;exact PREX)) as WR.
    eapply (PutsModelAU.after_write RESV _ _ d d1);[exact (proj1 WHI2)|exact LRNG|unfold GzWrite_m.zlen;lia|exact BS|exact IDS|exact AN1|lia|rewrite ETW in AN2;lia|exact ND1|exact WR|].
    intros r gr d2 st2 RNG2 ms3 POST RB MID.
    unfold NativeWriteSpecAU.gz_w_postAU in POST. cbv beta iota in POST.
    destruct POST as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & FF & ffc &
       m3 & LBL2 & -> & CP2 & BK2 & LK2 & HW3).
    change (cpostA GZWD (wz (spz-48)) (wz RATPA) AL RNG1 LB LBL1 FK Y lo mx st2 d2 m3 LBL2 ffc B RNG2) in CP2. rewrite <- room in CP2.
    pose proof CP2 as ((FPK2 & MI3 & ST3 & _) & _). rewrite SPKV in ST3.
    assert (ATLE: ATOP<=lo) by (clear - PG0;unfold GzCallAU.GZA_PAGE in PG0;lia).
    destruct (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi AL RNG1 RNG2 lo IMG0 IMG1 ATLE FPK2 FP1)
      as (RST2 & _ & RIMG2 & _).
    assert (RSTK2:rng RNG2 (spz-48) 48) by (eapply ExecF.rng_sub;[exact RST2|lia|lia]).
    assert (YBLK:forall a,Y a -> exists k:ablk3,In (GzCallAU.to_ablockS k) (blocksA LB LBL FK) /\ LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k).
    { intros a H. destruct (WriterDirectAU.gwdA_fp_blk gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A HCDP _ p g (LB++LBL) m a Hrep HIH2 (YINC a H)) as (k & I & ZK).
      exists k. split;[|exact ZK]. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact I. }
    assert (YSTK:forall a,lo<=a -> ~Y a).
    { intros a I AY. destruct (YBLK a AY) as (k & KI & KR). destruct (L3 _ _ _ _ _ _ AH0 KI) as (_ & _ & H).
      change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in H. lia. }
    assert (FR3:rw_cells psegsAUS m3 (spz-48) (GzPutsPfAU.gzsu_frame j ra s0 s1 s2 s3)).
    { apply (DrvAgree.rw_cells_magree psegsAUS (fun a=>spz-48<=a<spz) mx m3 _ _);[|exact FRX|].
      - intros a RA Ha. eapply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                 errno_addrA sys_fpA rt_cellsS glob_shzS aclientS K_CL K_CA
                 (GZFD-48) (wz (spz-48)) (wz RATPA) AL RNG1 RNG2 LB LBL1 LBL2 FK Y lo B mx m3 st2 d2 ffc a CP2).
        + rewrite SPKV;lia.
        + lia.
        + apply YSTK;lia.
        + intros HX. pose proof (K_XB a HX);lia.
      - intros a H. change (Z.of_nat (cells_size (GzPutsPfAU.gzsu_frame j ra s0 s1 s2 s3))) with 48 in H. lia. }
    rewrite (ret_pc_even _ (proj1 RP2) (proj2 RP2)).
    eapply (GzPutsPfAU.gzsu_p204AU RNG2 _ len r spz m3 FF ffc);[exact RIMG2|lia|lia|].
    intros y11 y12'.
    set (answer:=if (0 <? len) && (r <? 1) then -1 else r).
    assert (AR : -2^31<=answer<2^31) by (unfold answer;destruct (_ && _);lia).
    assert (RET: answer = (if negb (len =? 0) && (r =? 0) then -1 else r)).
    { unfold answer. clear -LRNG RB.
      assert (L: (0 <? len)=negb (len =? 0)).
      { destruct (len =? 0) eqn:E;cbn.
        - apply Z.eqb_eq in E;rewrite E;reflexivity.
        - apply Z.eqb_neq in E;apply Z.ltb_lt;lia. }
      assert (R: (r <? 1)=(r =? 0)).
      { destruct (r =? 0) eqn:E.
        - apply Z.eqb_eq in E;rewrite E;reflexivity.
        - apply Z.eqb_neq in E;apply Z.ltb_ge;lia. }
      now rewrite L,R. }
    eapply (GzPutsPfAU.gzsu_epiAU RNG2 _ answer spz lo m3 FF ffc j ra s0 s1 s2 s3);
      [exact RIMG2|exact RSTK2|exact MI3|exact ST3|exact G1|exact G3|exact FR3|exact AR|].
    intros ST4. apply ExecF.evtF_done.
    pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
        errno_addrA sys_fpA rt_cellsS glob_shzS K_TR K_MO K_AL (GZFD-48) (wz (spz-48)) (wz RATPA) AL RNG1 RNG1 RNG2 LB LBL1 LBL1 LBL2 FK
        (fun _=>False) Y lo B m2 mx m3 st1 st2 d1 d2 fc1 ffc CPS CP2) as CPSW.
    pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
        errno_addrA sys_fpA rt_cellsS glob_shzS K_TR K_MO K_AL (GZFD-48) (wz (spz-48)) (wz RATPA) AL RNG RNG1 RNG2 LB LBL LBL1 LBL2 FK
        X (fun a=>False \/ Y a) lo B m1 m2 m3 st1 st2 d1 d2 fc1 ffc CP1k CPSW) as CPT.
    unfold GzWriteSAU.gz_w_postAU. cbv beta iota.
    exists u0,u1,u2,y11,y12',ua3,ua4,ua5,ua6,ua7,u3,u4,u5,u6,FF,ffc,m3,LBL2.
    split;[rewrite RET;reflexivity|]. split.
    { eapply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
               rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
               aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
               GZFD (GZFD-48) GzPutSAU.GZPUTS_TICKS_AU AL RNG m st d LB LBL FK ra (wz spz)
               (wz (spz-48)) (wz RATPA) fc ffc lo B m1 m3 m3 (fun a=>X a \/ False \/ Y a) Z0 st2 d2 LBL2 RNG2 Hpre).
      - rewrite SPV, SPKV;lia.
      - rewrite SPV, SPKV;lia.
      - lia.
      - rewrite SPKV; exact SP8.
      - rewrite SPV, SPKV;exact CHG1.
      - exact CPT.
      - split;[intros x Hx;exact Hx|intros x _;reflexivity].
      - exact MI3.
      - rewrite SPV, SPKV. exact (proj2 (stk_split psegsAUS m3 lo (spz-48) spz ST4 ltac:(lia))).
      - intros a [H|[H|H]];[exact (XINC a H)|contradiction|exact (YINC a H)].
      - intros a Ha [H|[H|H]];try contradiction;rewrite SPV, SPKV in Ha.
        + exact (XSHD a ltac:(lia) H).
        + destruct (YBLK _ H) as (k & I & J). exact (K_OSH _ _ _ _ _ k a AH0 I ltac:(lia) J). }
    split;[exact (GzKeepTransAU.gz_bkeep_transA d d1 d2 LBL LBL1 X Y Z0 BK1 BK2 KP1 XINC YINC)|].
    split;[exact (GzKeepTransAU.gz_lkeep_transA AHEAPS K_IDEQ d d1 d2 LBL LBL1 LBL2 LB FK AL RNG1 _ m2 LK1 LK2 LR0 LR1 AH2 MID)|].
    destruct HW3 as (MODE3 & REP3 & H3 & WI3 & IH3). split;[|exact IH3].
    split;[exact REP3|]. split.
    - intros R. rewrite MODE3 in R. discriminate R.
    - intros _. exact (conj H3 WI3).
  Qed.
End PublicWrite.
