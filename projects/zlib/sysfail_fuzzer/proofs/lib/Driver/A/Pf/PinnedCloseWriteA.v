(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCloseWWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedWriteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedWriteAtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedCloseSpecA.


From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzCloseM GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzStateKeepA GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCloseFullSA GzCloseCalleeSA ZliftSKitA ZliftSKitF GzFreeStepSA GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PinnedCloseKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA GzCloseWCalleeSA PinnedWriteAtA GzCloseCalleeAtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzWrite_m GzWriteRun GzRunFacts GzCompRunPf GzWriteRunPf GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroModelL GzZeroLiftF GzOwnKeepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRclientLawsA GzFpKeepSA GzPostFoldA.
From Stdlib Require Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Notation compxA g := (fun hk : GH => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] 4).
#[local] Notation zeromA g := (fun hk : GH => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
Local Lemma bmapA_lookup_eqA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (x : N) (k : ablk3),
  LibBlkMapA.lbl_relA bl LBL -> LibBlkMapA.bmapA bl LBL x = Some k ->
  exists e, ZHooksD.blk_lookup x bl = Some e /\ fst e = fst (fst k).
Proof.
  intros bl LBL x k R H. exists (fst (fst k), LibBlkMapA.ab3_size k).
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapKeepA.bmapA_lookup bl LBL x k R H) | reflexivity].
Qed.



Local Lemma lookup_bmapW : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (x : N) (e : aptrA * Z),
  LibBlkMapA.lbl_relA bl LBL -> ZHooksD.blk_lookup x bl = Some e ->
  exists k, LibBlkMapA.bmapA bl LBL x = Some k /\ fst (fst k) = fst e.
Proof.
  intros bl LBL x e R H.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapKeepA.lookup_bmapA bl LBL x e R H) as (k & B & P & _).
  exists k. exact (conj B P).
Qed.

Section PinnedCloseWriteA.
  Context {rc : runConstT}.
   
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_fpA : Z -> Prop.
   
  #[local] Abbreviation sys_preA := (TrampSysStmt.sys_pre psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation errno_preA := (TrampSysStmt.errno_pre psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation sys_cellsA := (TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation errno_addrA := (fun tp : word => errno_addr tp).
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable GZCLOSE_DEPTH_SA : Z.
  Variable LOCPS : Z.

   
  Variables (FREE_DEPTH_SA DEND_DEPTH_SA GZERRN_DEPTH_SA : Z).
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
  #[local] Notation GZZERO_DEPTH_A := (GzWriteSA.GZZERO_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
    GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Notation GZCOMP_DEPTH_A := (GzWriteSA.GZCOMP_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
    GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
   
  Variables (Tz Tc Tb Tg : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzStateA.gzrepA gz_defrep gz_infrep).
   
   
   
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Lemma gzr_sys_preA : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Proof. unfold GzCallA.GZA_SYS_PRE. intros D m s sp tp lo (H1 & H2 & H3 & _). exact (conj H1 (conj H2 H3)). Qed.
  Lemma gzr_errno_cellA : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Proof. unfold GzCallA.GZA_ERRNO_CELL. intros D m sp tp errv (H1 & _). exact H1. Qed.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallA.GZA_APRES_STK rc psegsAS apresS.
  Hypothesis L6 : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.
   
  Hypothesis FIK : GzStateKeepA.GZA_INFREP_HEAP_KEEP gz_infrep.
  Lemma gzr_infrep_frameA : GzStateA.GZA_INFREP_HEAP_FRAME gz_infrep.
  Proof. exact (GzStateKeepA.gz_infrep_frame_of_keepA gz_infrep FIK). Qed.
   
  Hypothesis FDK : GzStateKeepA.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Lemma gzw_defrep_frameA : GzStateA.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Proof. exact (GzStateKeepA.gz_defrep_frame_of_keepA gz_defrep FDK). Qed.
   
  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis W_LOCALE : @GzCallA.GZA_LOCALE_WR rc psegsAS AHEAPS RATPA.
  Hypothesis P_SYS : GzCallA.GZA_SYS_PUSH psegsAS sys_preA.
  Hypothesis P_ERRNO : GzCallA.GZA_ERRNO_PUSH errno_preA.
   
  Hypothesis N_SYS : GzCallA.GZA_SYS_NEXT psegsAS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallA.GZA_ERRNO_NEXT psegsAS errno_preA errno_addrA.
  Hypothesis P_APRES : GzipRuntimePinA.call_law psegsAS apresS RATPA LOCPS.
  Hypothesis P_XSYS : GzipRuntimePinA.controls_law sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis Z_ERRNO : @GzCallA.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallA.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallA.GZA_APRES_LIST apresS.
  Hypothesis A_SHIFT : @GzCallA.GZA_APRES_SHIFT rc apresS.
  Hypothesis S_BLOCKS : GzCallA.GZA_SCHED_BLOCKS sched_rep.
  

  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Hypothesis C_APRES : GzCallA.GZA_APRES_CLIENT psegsAS apresS aclientS.
  Hypothesis C_ABOVE : GzCallA.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallA.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallA.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : @GzCallA.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_OFFSH : GzCallA.GZA_AHEAP_OFF_SHADOW AHEAPS.
   
  Hypothesis C_HEAP : GzCallA.GZA_ACLIENT_HEAP aclientS.
  Hypothesis A_OFFX : GzCallA.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_OFFL : GzipRuntimePinA.heap_law AHEAPS RATPA LOCPS.
   
  Hypothesis A_BLKEQ : GzCallA.GZA_AHEAP_BLK_EQ AHEAPS.
  

  Hypothesis A_NONCL : GzRclientLawsA.GZA_APRES_NONCLIENT apresS aclientS.
   
  Hypothesis A_FRESH : GzRclientLawsA.GZA_ACLIENT_FRESH AHEAPS aclientS.
   
  Hypothesis A_FKAP : GzPostFoldA.GZA_AHEAP_FK_APART AHEAPS.
   
  Hypothesis A_PTRND : GzFpKeepSA.GZA_AHEAP_PTR_NODUP AHEAPS.

   
   
   
  Hypothesis H_SYS_POST : forall (D T : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d d' : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)) (s' : SysState.sysS) (e' : Z),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch W m m' -> wmono psegsAS m m' ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                      \/ ((exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                              /\ LibBlkMapA.ab3_addr k <= fst iv
                              /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                          /\ (forall a, fst iv <= a < snd iv -> X a))
                      \/ (fst iv < snd iv /\ forall a, fst iv <= a < snd iv -> sys_fpA a)
                      \/ (errno_addrA tp <= fst iv /\ snd iv <= errno_addrA tp + 4)) W ->
    mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
    sys_cellsA m' s' -> rw_cells psegsAS m' (errno_addrA tp) [C4 (Z_to_bv 64 e')] ->
    DslZlibS.zt_sys (DState.d_t d') = s' -> DslZlibS.zt_errno (DState.d_t d') = e' ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_blocks d' = DState.d_blocks d ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    call_postA D sp tp L RNG LB LBL FK X lo m st d' m' LBL fc B RNG.
  Hypothesis H_SYS_FP : forall a : Z,
    TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent -> sys_fpA a.
  Hypothesis H_XSYS : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock)
      (a : Z),
    AHEAPS L RNG s LBs m -> In b LBs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b ->
    ~ (sys_fpA a \/ errno_addr (Z_to_bv 64 RATPA) <= a < errno_addr (Z_to_bv 64 RATPA) + 4).
  Hypothesis H_ERRNO_AMEM : amem_rng (errno_addr (Z_to_bv 64 RATPA)) 4.
  

  Lemma gzw_syswfA : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
  Proof. intros m s H. exact (SysCellsP.sys_cells_wf psegsAS AddrAS.d_fabsent m s H). Qed.

   
   
   
  Hypothesis HFREE : @GzCloseCalleeSA.free_spec_zSA_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
    sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV FREE_DEPTH_SA.
  Hypothesis HDEND : @GzCloseWCalleeSA.dend_gz_spec_zSA_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
    errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep DEND_DEPTH_SA.
  Hypothesis HGERR : @GzCloseCalleeAtSA.gz_error_null_spec_zSA_stmt_at rc AHEAPS apresS sched_rep sched_fp rauxv_okA
    sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV GZERRN_DEPTH_SA
    Tg.
  Hypothesis HCLOSE : TrampSysStmtSA.tramp_sys_closeSA_stmt.
  Hypothesis HZERO : @PinnedWriteA.gz_zero_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
    errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep
    DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A
    Tz.
  Hypothesis HCOMP0 : @PinnedWriteA.gz_comp_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
    errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep aclientS
    DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A
    Tc.
  Hypothesis HCOMPB : @PinnedWriteAtA.gz_comp_bufs_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
    sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep aclientS
    DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A
    Tb.
  

  Hypothesis HB : 0 <= Tz /\ 0 <= Tc /\ 0 <= Tb /\ 0 <= Tg
    /\ Tz <= GzCloseM.GZCLOSE_TICKS_S /\ Tc <= GzCloseM.GZCLOSE_TICKS_S
    /\ 8 + Tb <= GzCloseM.GZCLOSE_TICKS_S /\ 7 + Tc <= GzCloseM.GZCLOSE_TICKS_S
    /\ 7 + 8 + Tg <= GzCloseM.GZCLOSE_TICKS_S.
   
  Hypothesis HD_FREE : 0 < FREE_DEPTH_SA /\ FREE_DEPTH_SA mod 8 = 0 /\ FREE_DEPTH_SA + 32 <= GZCLOSE_DEPTH_SA.
  Hypothesis HD_DEND : 0 < DEND_DEPTH_SA /\ DEND_DEPTH_SA mod 8 = 0 /\ DEND_DEPTH_SA + 32 <= GZCLOSE_DEPTH_SA.
  Hypothesis HD_GZERRN : 0 < GZERRN_DEPTH_SA /\ GZERRN_DEPTH_SA mod 8 = 0 /\ GZERRN_DEPTH_SA + 32 <= GZCLOSE_DEPTH_SA.
  Hypothesis HD_ZERO : 0 < GZZERO_DEPTH_A /\ GZZERO_DEPTH_A mod 8 = 0 /\ GZZERO_DEPTH_A + 32 <= GZCLOSE_DEPTH_SA.
  Hypothesis HD_COMP : 0 < GZCOMP_DEPTH_A /\ GZCOMP_DEPTH_A mod 8 = 0 /\ GZCOMP_DEPTH_A + 32 <= GZCLOSE_DEPTH_SA.
  Hypothesis HD_CLOSE : 16 + 32 <= GZCLOSE_DEPTH_SA.
  

  Hypothesis H_ROWS : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x14c] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x168] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x194] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x1c4] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).

   
   
   
  Definition gzclose_w_walk_goalA : Prop :=
    @PinnedCloseSpecA.gzclose_w_spec_sA_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep gz_rhinv
      GZCLOSE_DEPTH_SA LOCPS.
   
   
   
  #[local] Abbreviation K_frame_post := (@PinnedCloseKitA.gzk_frame_postA rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS atraces_okS aresv_okS L3 W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_APRES).
  #[local] Abbreviation K_first_pre := (@PinnedCloseKitA.gzk_first_preA rc AI sched_rep rauxv_okA rt_cellsS glob_shzS
    atraces_okS aresv_okS W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_LOCALE P_SYS P_ERRNO N_SYS N_ERRNO).
  #[local] Abbreviation K_next_pre := (@PinnedCloseKitA.gzk_next_preA rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS HPF P_SYS P_ERRNO N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO).
  #[local] Abbreviation K_resume := (@PinnedCloseKitA.gzk_resumeA rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO).
  #[local] Abbreviation K_callee_post := (@PinnedCloseKitA.gzk_callee_postA rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L3 W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH
    W_APRES A_TRANS A_SHIFT C_APRES C_ABOVE C_STKSH X_STKSH X_BELOW).
  #[local] Abbreviation K_trans := (@PinnedCloseKitA.gzk_transA rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA rt_cellsS
    glob_shzS A_TRANS A_MONO A_LIST).
  #[local] Abbreviation K_cells_back := (@PinnedCloseKitA.gzk_cells_backA rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS aclientS C_APRES).
  #[local] Abbreviation K_heap_client := (@PinnedCloseKitA.gzk_heap_clientA rc AI sched_fp sys_fpA aclientS C_HEAP A_OFFX).
  #[local] Abbreviation K_frame_back := (@PinnedCloseKitA.gzk_frame_backA rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS aclientS C_APRES C_ABOVE X_BELOW).
  #[local] Abbreviation K_weaken := (@PinnedCloseKitA.gzk_post_weakenA rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS A_MONO).
  #[local] Abbreviation K_close_pre := (@PinnedCloseKitA.gzk_close_preA rc AI sched_rep rauxv_okA rt_cellsS glob_shzS
    atraces_okS aresv_okS P_SYS P_ERRNO).
  #[local] Abbreviation K_close_post := (@PinnedCloseKitA.gzk_close_postA rc AI apresS sched_rep sched_fp rauxv_okA sys_fpA
    rt_cellsS glob_shzS atraces_okS aresv_okS H_SYS_POST H_SYS_FP).
  #[local] Abbreviation K_close_frame := (@PinnedCloseKitA.gzk_close_frameA rc AI sched_rep rauxv_okA rt_cellsS glob_shzS
    atraces_okS aresv_okS).
  #[local] Abbreviation K_seq := (@PinnedCloseKitA.gzk_seqA rc RESV).
  #[local] Abbreviation K_run_eq := (@PinnedCloseKitA.gzk_run_eqA rc RESV).
  #[local] Abbreviation K_lift_ghost := (@PinnedCloseKitA.gzk_lift_ghostA rc RESV).

   
  Lemma gzw_prefixA : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
    ExecF.evtF psegsAS RNG (fun ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c s Q ms') ms -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.implMDA_is_implMF.
    eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.implMDA_is_implMF. exact H'.
  Qed.

   
  Lemma gzw_inLBL : forall (LB LBL : list ablk3) (FK : list ablock) (k : ablk3),
    In k LBL -> In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK).
  Proof. intros LB LBL FK k H. unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact H. Qed.

   
  Lemma gzw_belowA : forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock)
      (m : mem) (k : ablk3),
    AHEAPS L RNG s (GzCallA.gz_blocksA LB LBL FK) m -> In k LBL ->
    0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP.
  Proof. intros L RNG s LB LBL FK m k HA Hk. exact (L3 _ _ _ _ _ _ HA (gzw_inLBL LB LBL FK k Hk)). Qed.

   
  Lemma gzw_fpA : forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
      (k : ablk3) (p : Z),
    AHEAPS L RNG s (GzCallA.gz_blocksA LB LBL FK) m -> In k LBL -> LibBlkMapA.ab3_addr k = p ->
    248 <= LibBlkMapA.ab3_size k -> 0 <= p -> gz_fpA RNG p.
  Proof using L4.
    intros L RNG s LB LBL FK m k p HA Hk Ha Hs H0. clear HD_FREE HD_DEND HD_GZERRN HD_ZERO HD_COMP HD_CLOSE HB.
    destruct (L4 _ _ _ _ _ k HA (gzw_inLBL LB LBL FK k Hk)) as (R1 & R2).
    rewrite Ha in R1, R2.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size k))).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    apply (fun H => ExecF.rng_sub RNG p (LibBlkMapA.ab3_size k) p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
    exact (conj R1 R2).
  Qed.

   
  Lemma gzw_blk_offA : forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock)
      (m : mem) (k : ablk3) (a : Z),
    AHEAPS L RNG s (GzCallA.gz_blocksA LB LBL FK) m -> In k LBL ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    ~ GzipRuntimePinA.region LOCPS (Z_to_bv 64 RATPA) a /\ (forall y, 0 <= y < 2 ^ 47 -> a <> shadow_of y).
  Proof using A_OFFL A_OFFSH.
    intros L RNG s LB LBL FK m k a HA Hk Ha. split.
    - apply (A_OFFL L RNG s _ m (GzCallA.to_ablockS k) a HA (gzw_inLBL LB LBL FK k Hk)).
      unfold GzCallA.to_ablockS. cbn. unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Ha. exact Ha.
    - intros y Hy E. subst a. exact (A_OFFSH L RNG s _ m k y HA (gzw_inLBL LB LBL FK k Hk) Hy Ha).
  Qed.

   
  Lemma gzw_blk_keepA : forall (L L' : alayout) (RNG RNG' : footprint) (s s' : astateA) (LBs LBs' : list ablock)
      (m m' : mem) (k : ablk3) (p : Z),
    AHEAPS L RNG s LBs m -> AHEAPS L' RNG' s' LBs' m' ->
    In (GzCallA.to_ablockS k) LBs -> In (GzCallA.to_ablockS k) LBs' ->
    LibBlkMapA.ab3_addr k = p -> 248 <= LibBlkMapA.ab3_size k -> gz_blkA m p -> gz_blkA m' p.
  Proof.
    intros L L' RNG RNG' s s' LBs LBs' m m' k p HA HA' IN IN' Ha Hs (AL & SZ & RV).
    split; [exact AL|]. split; [| exact RV].
    assert (P0 : 0 <= p) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
    apply (GzStateA.shz0_agreeA psegsAS m m' p 248 P0 ltac:(lia) SZ).
    intros x Hx.
    exact (GzFreeStepSA.gz_blk_shadow_sameA AI L RNG s LBs m L' RNG' s' LBs' m' (fst (fst k)) (LibBlkMapA.ab3_addr k)
             (LibBlkMapA.ab3_size k) x HA HA' IN IN' ltac:(lia)).
  Qed.

  

  Lemma gzw_stepA : forall (T : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z)
      (X : Z -> Prop) (st1 : PStateA) (d1 : DSA) (m1 : mem) (LBL1 : list ablk3) (fc1 : bv 32) (RNG1 : footprint)
      (Dk : Z) (Xk : Z -> Prop) (st2 : PStateA) (d2 : DSA) (m2 : mem) (LBL2 : list ablk3) (fc2 : bv 32)
      (RNG2 : footprint),
    call_preA GZCLOSE_DEPTH_SA T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS LOCPS m tp ->
    call_postA GZCLOSE_DEPTH_SA sp tp L RNG LB LBL FK X lo m st1 d1 m1 LBL1 fc1 B RNG1 ->
    (forall a, X a -> exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d ->
    0 < Dk -> Dk mod 8 = 0 -> Dk + 32 <= GZCLOSE_DEPTH_SA ->
    call_postA Dk (Z_to_bv 64 (bv_unsigned sp - 32)) tp L RNG1 LB LBL1 FK Xk lo m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
    (forall a, Xk a -> exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    call_postA GZCLOSE_DEPTH_SA sp tp L RNG LB LBL FK (fun a => X a \/ Xk a) lo m st2 d2 m2 LBL2 fc2 B RNG2
    /\ (forall (A : Z) (cs : list cell), bv_unsigned sp - 32 <= A -> A + Z.of_nat (cells_size cs) <= bv_unsigned sp ->
          rw_cells psegsAS m1 A cs -> rw_cells psegsAS m2 A cs).
  Proof.
    intros T L RNG m st d LB LBL FK ra sp tp fc lo B X st1 d1 m1 LBL1 fc1 RNG1 Dk Xk st2 d2 m2 LBL2 fc2 RNG2
      CP PIN INV XH DS DC DA HK0 HK8 HKD POSTk XkH.
    clear HD_FREE HD_DEND HD_GZERRN HD_ZERO HD_COMP HD_CLOSE HB.
    pose proof CP as CPx.
    destruct CPx as [(P1 & _ & _ & _ & P5 & P6 & _ & _ & P9 & _) (Y1 & _ & _ & _ & Y5 & _ & _ & Y8 & Y9 & _)].
    destruct (gzr_sys_preA _ _ _ _ _ _ P6) as (_ & ST0 & LD).
    unfold GzCallA.GZA_PAGE in P9.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as ALO.
    assert (BLW : forall k, In k LBL ->
              0 <= LibBlkMapA.ab3_addr k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hin.
      destruct (L3 _ _ _ _ _ _ P1 (gzw_inLBL LB LBL FK k Hin)) as (B0 & _ & B1). split; [exact B0 | exact B1]. }
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (apply PinnedCloseKitA.gzk_usk; lia).
    assert (XLOC : forall a, GzipRuntimePinA.region LOCPS tp a -> ~ X a).
    { intros a Ha HX. destruct (XH a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzw_blk_offA _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    assert (XkFR : forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ Xk a).
    { intros a Ha HX. destruct (XkH a HX) as (k & Hk & Hka). destruct (BLW k Hk). lia. }
    assert (XkSH : forall a, bv_unsigned sp - GZCLOSE_DEPTH_SA <= a < bv_unsigned sp -> ~ Xk (shadow_of a)).
    { intros a Ha HX. destruct (XkH _ HX) as (k & Hk & Hka).
      exact (proj2 (gzw_blk_offA _ _ _ _ _ _ _ k _ P1 Hk Hka) a ltac:(lia) eq_refl). }
    destruct (K_resume GZCLOSE_DEPTH_SA T T L RNG RNG1 m st d LB LBL FK
                ra sp tp fc lo B X st1 d1 m1 LBL1 fc1 CP PIN INV XLOC ltac:(lia) DS DC ltac:(lia) ltac:(lia))
      as [CP1 _].
    pose proof (K_callee_post GZCLOSE_DEPTH_SA T Dk L RNG1 m1 st1 d1 LB LBL1 FK ra sp tp fc1 lo B
                  Xk Xk st2 d2 m2 LBL2 fc2 RNG2 CP1 HK0 HK8 HKD POSTk (fun a H => H) XkFR XkSH) as STEP.
    split; [exact (K_trans GZCLOSE_DEPTH_SA sp tp L RNG RNG1 RNG2 LB LBL LBL1 LBL2 FK X Xk lo B m m1 m2 st1 st2 d1 d2
                     fc1 fc2 INV STEP)|].
    intros A cs HA1 HA2 RC.
    apply (K_frame_back Dk (Z_to_bv 64 (bv_unsigned sp - 32)) tp L RNG1 RNG2 LB LBL1 LBL2 FK Xk lo B m1 m2 st2 d2 fc2
             A cs POSTk Y1 ltac:(rewrite USK; lia) ltac:(rewrite USK; lia) ltac:(lia)); [| exact RC].
    intros a Ha. apply XkFR. lia.
  Qed.

   
  Lemma gzw_msgblkA : forall (Lm : N -> option ablk3) (g : gzst) (LBL : list ablk3) (bm : N) (sm : list Z),
    GzStateBlkA.gz_in_heapA Lm g LBL -> gz_msg g = GzMsg bm sm ->
    In bm (gz_blks g) /\ In bm (GzStateBlkA.gz_ownedA g) /\ exists km, Lm bm = Some km /\ In km LBL.
  Proof.
    intros Lm g LBL bm sm (_ & HIN & _) EM.
    assert (IB : In bm (gz_blks g)).
    { unfold gz_blks. rewrite EM. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
      apply in_or_app; left. left. reflexivity. }
    split; [exact IB|]. split.
    - unfold GzStateBlkA.gz_ownedA, gz_blks. rewrite EM. simpl. right.
      apply in_or_app; right. apply in_or_app; right. left. reflexivity.
    - exact (HIN bm IB).
  Qed.

  #[local] Abbreviation postA :=
    (@PinnedCloseSpecA.gzclose_post_sA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS GZCLOSE_DEPTH_SA).
  #[local] Abbreviation zlA := (@ZHooksS.zliftS PStateA aptrA (ModelA.amallocD RESV) ModelA.afreeD).
   
   
   
   
  Lemma gzw_shadow_lowA : forall x, 0 <= x < 2 ^ 47 -> 0 <= shadow_of x /\ shadow_of x < HIGHMEM_LO.
  Proof.
    intros x Hx. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma gzw_frame_keepA : forall (m m1 : mem) (sp A : Z) (cs : list cell),
    munch [(sp - 32, sp)] m m1 -> wmono psegsAS m m1 ->
    0 <= A -> A + Z.of_nat (cells_size cs) <= sp - 32 -> sp <= 2 ^ 64 ->
    rw_cells psegsAS m A cs -> rw_cells psegsAS m1 A cs.
  Proof.
    intros m m1 sp A cs MU WM HA0 HA1 HSP RC.
    apply (GzStateKeepA.rw_cells_agree_wkA m m1 A cs RC); [intros a _; exact (WM (Mem.wa a)) |].
    intros a Ha. apply MU. rewrite Mem.wa_unsigned by lia. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd]. split; [lia | exact I].
  Qed.

   
  Lemma gzw_frame_blkA : forall (m m1 : mem) (sp lo p : Z),
    munch [(sp - 32, sp)] m m1 -> ATOP <= lo -> lo + 32 <= sp ->
    gz_blkA m p -> gz_blkA m1 p.
  Proof.
    intros m m1 sp lo p MU LOA LO (AL & SZ & RV).
    pose proof (@ATOP_lo rc) as ALO.
    split; [exact AL|]. split; [| exact RV].
    assert (P0 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in RV; lia).
    apply (GzStateA.shz0_agreeA psegsAS m m1 p 248 ltac:(lia) ltac:(lia) SZ).
    intros x Hx. destruct (gzw_shadow_lowA x ltac:(lia)) as [S0 S1].
    apply MU. rewrite Mem.wa_unsigned by (unfold HIGHMEM_LO in S1; lia).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd]. split; [unfold HIGHMEM_LO in S1; lia | exact I].
  Qed.

   
  Lemma gzw_msg_moveA : forall (m m' : mem) (Lx Lx' : N -> option ablk3) (g : gzst) (ma : Z),
    GzStateA.msg_okA m Lx g ma ->
    (forall bm sm km, gz_msg g = GzMsg bm sm -> Lx bm = Some km ->
       Lx' bm = Some km
       /\ (forall x, LibBlkMapA.ab3_addr km <= x < LibBlkMapA.ab3_addr km + LibBlkMapA.ab3_size km ->
             m' (Mem.wa x) = m (Mem.wa x) /\ m' (Mem.wa (shadow_of x)) = m (Mem.wa (shadow_of x))
             /\ (wview psegsAS m (Mem.wa x) <> None -> wview psegsAS m' (Mem.wa x) <> None))) ->
    GzStateA.msg_okA m' Lx' g ma.
  Proof.
    intros m m' Lx Lx' g ma H K. unfold GzStateA.msg_okA in *.
    destruct (gz_msg g) as [| bm sm] eqn:EM; [exact H|].
    destruct H as (NE & (km & Lkm & Akm & Skm) & RC & SH).
    destruct (K bm sm km eq_refl Lkm) as (L'km & KX).
    pose proof (rw_cells_bound psegsAS _ _ _ RC) as [B0 B1].
    split; [exact NE|]. split; [exists km; exact (conj L'km (conj Akm Skm))|].
    split.
    - apply (GzStateKeepA.rw_cells_agree_wkA m m' ma _ RC).
      + intros x Hx. cbn [cells_size csize] in Hx. exact (proj2 (proj2 (KX x ltac:(lia)))).
      + intros x Hx. cbn [cells_size csize] in Hx. exact (proj1 (KX x ltac:(lia))).
    - apply (GzStateA.blk_shA_agree m m' ma _ B0 SH).
      + exact (proj1 (proj2 (KX ma ltac:(lia)))).
      + intros x Hx. exact (proj1 (proj2 (KX x ltac:(lia)))).
  Qed.

   
  Lemma gzw_cells_stepA : forall (Dk : Z) (spk tp : word) (L : alayout) (RNG RNG' : footprint)
      (LB LBL LBL' : list ablk3) (FK : list ablock) (Xk : Z -> Prop) (lo B : Z) (m m' : mem) (s : astateA)
      (st' : PStateA) (d' : DSA) (fc' : bv 32) (kS : ablk3) (p A : Z) (cs : list cell),
    call_postA Dk spk tp L RNG LB LBL FK Xk lo m st' d' m' LBL' fc' B RNG' -> tp = Z_to_bv 64 RATPA ->
    AHEAPS L RNG s (GzCallA.gz_blocksA LB LBL FK) m -> In kS LBL -> LibBlkMapA.ab3_addr kS = p ->
    248 <= LibBlkMapA.ab3_size kS ->
    (forall a, Xk a -> ~ (p <= a < p + 136)) ->
    p <= A -> A + Z.of_nat (cells_size cs) <= p + 136 ->
    rw_cells psegsAS m A cs -> rw_cells psegsAS m' A cs.
  Proof.
    intros Dk spk tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' s st' d' fc' kS p A cs Hpost TP HA IkS AkS SkS NX HA1 HA2
      RC.
    apply (K_cells_back Dk spk tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' st' d' fc' A cs Hpost); [| exact RC].
    intros a Ha.
    destruct (K_heap_client L RNG s (GzCallA.gz_blocksA LB LBL FK) m kS (bv_unsigned spk) a HA
                (gzw_inLBL LB LBL FK kS IkS) ltac:(rewrite AkS; lia)) as [CL NXS].
    destruct (gzw_belowA _ _ _ _ _ _ _ kS HA IkS) as (B0 & B1 & B2).
    pose proof (@ATOP_hi rc) as AHI.
    split; [lia|]. split; [exact CL|]. split; [| rewrite TP; exact NXS].
    intros HX. exact (NX a HX ltac:(lia)).
  Qed.

   
  Lemma gzw_msg_calleeA : forall (Dk : Z) (spk tp : word) (L : alayout) (RNG RNG' : footprint)
      (LB LBL LBL' : list ablk3) (FK : list ablock) (Xk : Z -> Prop) (lo B : Z) (m m' : mem) (s : astateA)
      (st' : PStateA) (d' : DSA) (fc' : bv 32) (Lx Lx' : N -> option ablk3) (g : gzst) (ma : Z),
    call_postA Dk spk tp L RNG LB LBL FK Xk lo m st' d' m' LBL' fc' B RNG' -> tp = Z_to_bv 64 RATPA ->
    AHEAPS L RNG s (GzCallA.gz_blocksA LB LBL FK) m ->
    (forall bm sm km, gz_msg g = GzMsg bm sm -> Lx bm = Some km ->
       Lx' bm = Some km /\ In km LBL /\ In km LBL'
       /\ forall a, LibBlkMapA.ab3_addr km <= a < LibBlkMapA.ab3_addr km + LibBlkMapA.ab3_size km -> ~ Xk a) ->
    GzStateA.msg_okA m Lx g ma -> GzStateA.msg_okA m' Lx' g ma.
  Proof.
    intros Dk spk tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' s st' d' fc' Lx Lx' g ma Hpost TP HA K MSG.
    pose proof Hpost as Hq. destruct Hq as ((_ & _ & _ & _ & AH2 & _ & AP2 & _) & _).
    apply (gzw_msg_moveA m m' Lx Lx' g ma MSG).
    intros bm sm km EM Lkm. destruct (K bm sm km EM Lkm) as (L'km & Ikm & Ikm' & NX).
    split; [exact L'km|]. intros x Hx.
    destruct (gzw_belowA _ _ _ _ _ _ _ km HA Ikm) as (B0 & B1 & B2).
    pose proof (@ATOP_hi rc) as AHI.
    destruct (K_heap_client L RNG s _ m km (bv_unsigned spk) x HA (gzw_inLBL LB LBL FK km Ikm) Hx) as [CL NXS].
    assert (NOT : ~ (Xk x \/ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp x))
      by (intros [H | H]; [exact (NX x Hx H) | rewrite TP in H; exact (NXS H)]).
    destruct (C_APRES _ _ _ m m' x AP2 ltac:(lia) CL NOT) as [E W].
    split; [exact E|]. split; [| exact W].
    exact (GzFreeStepSA.gz_blk_shadow_sameA AI L RNG s _ m L RNG' _ _ m' (fst (fst km)) (LibBlkMapA.ab3_addr km)
             (LibBlkMapA.ab3_size km) x HA AH2 (gzw_inLBL LB LBL FK km Ikm) (gzw_inLBL LB LBL' FK km Ikm') Hx).
  Qed.
   
  

   
  Lemma gzw_tail2A : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (L : alayout)
      (RNG : footprint) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
      (lo B TB : Z)
      (ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 : word) (F3 : bvmap 5 word) (fc3 : bv 32)
      (m4 : mem) (st3 : PStateA) (d3 : DSA) (LBL3 : list ablk3) (X3 : Z -> Prop) (RNG3 : footprint)
      (kS kp : ablk3) (pa ma ret1 r e' : Z) (sy' : SysState.sysS) (Fd : list N),
    0 < p -> - 2 ^ 31 <= gz_err g < 2 ^ 31 -> - 2 ^ 31 <= gz_fd g < 2 ^ 31 -> - 2 ^ 31 <= ret1 < 2 ^ 31 ->
    Tg <= TB ->
    call_preA GZCLOSE_DEPTH_SA TB L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS LOCPS m tp ->
    GzStateBlkA.gz_in_heapA (PinnedCloseSpecA.gzc_LA d LBL) g LBL -> GzStateBlkA.gz_apartA (PinnedCloseSpecA.gzc_LA d LBL) g p ->
    PinnedCloseSpecA.gzc_LA d LBL (gz_self g) = Some kS -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS ->
    In kS LBL ->
    PinnedCloseSpecA.gzc_LA d LBL (gz_path_blk g) = Some kp -> LibBlkMapA.ab3_addr kp = pa ->
    SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) = (r, e', sy') ->
    call_postA GZCLOSE_DEPTH_SA sp tp L RNG LB LBL FK X3 lo m st3 d3 m4 LBL3 fc3 B RNG3 ->
    (forall a, X3 a -> GzStateBlkA.gzfpA (PinnedCloseSpecA.gzc_LA d LBL) p g a) ->
    (forall a, X3 a -> exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    PinnedCloseKitA.gzk_freed_invA (PinnedCloseSpecA.gzc_LA d LBL) d d3 LBL LBL3 Fd ->
    (forall b, In b Fd -> In b (gz_blks g) /\ b <> gz_self g /\ b <> gz_path_blk g
                          /\ (forall bm sm, gz_msg g = GzMsg bm sm -> b <> bm)) ->
    DState.d_t d3 = DState.d_t d -> DState.d_alloc_n d3 = DState.d_alloc_n d ->
    DState.d_sched32 d3 = DState.d_sched32 d -> DState.d_cfg d3 = DState.d_cfg d ->
    rw_cells psegsAS m4 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsAS m4 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ->
    rw_cells psegsAS m4 (p + 32) [C8 (Z_to_bv 64 pa)] ->
    rw_cells psegsAS m4 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ->
    rw_cells psegsAS m4 (p + 128) [C8 (Z_to_bv 64 ma)] ->
    GzStateA.msg_okA m4 (LibBlkMapA.bmapA (DState.d_blocks d3) LBL3) g ma ->
    gz_blkA m4 p ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG3 (zlA ZHooksD.G0 (fun hk => gzw_k3 g ret1 hk) d3) st3
      (postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo m (PinnedCloseSpecA.gzc_LA d LBL) p g B)
      (MS (mkR ra3 (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t03 t13 t23 (Z_to_bv 64 p) (Z_to_bv 64 SHB) a03 a13 a23 a33
               a43 a53 a63 a73 (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63)
          F3 (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x168)) fc3 None m4 (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc L RNG m st d LB LBL FK p g lo B TB
      ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 fc3 m4 st3 d3 LBL3 X3 RNG3
      kS kp pa ma ret1 r e' sy' Fd
      Hp HER HFD HR1 HTB CP PIN HIH AP LkS AkS SkS IkS Lkp Akp SC INV3 XF3 XH3 FI3 FdB DT3 DA3 DS3 DC3
      FR4 CFD4 CPA4 C1204 C1284 MSG4 GB4.
    set (Lm := PinnedCloseSpecA.gzc_LA d LBL) in *.
    pose proof CP as CPx.
    destruct CPx as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                     (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
    destruct (gzr_sys_preA _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
    unfold GzCallA.GZA_PAGE in P9.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof HD_GZERRN as (HG0 & HG8 & HGD). pose proof HD_FREE as (HF0 & HF8 & HFD').
    pose proof HB as (_ & _ & _ & HTg0 & _).
    assert (BLW : forall k, In k (LB ++ LBL) ->
              0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
              /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hin.
      assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      exact (L3 _ _ _ _ _ _ P1 INB). }
    destruct (BLW kS (in_or_app _ _ _ (or_intror IkS))) as (BS0 & BS1 & BS2).
    assert (SB : p + 248 <= ATOP) by lia.
     
    assert (IkS3 : In kS LBL3).
    { destruct FI3 as (_ & FI3b & _). destruct (FI3b kS IkS) as [H | (b & Hb & Hbk)]; [exact H|].
      exfalso. destruct (FdB b Hb) as (Bin & Bns & _). apply Bns.
      destruct HIH as (_ & _ & HINJ).
      exact (HINJ b (gz_self g) kS kS Bin ltac:(unfold gz_blks; left; reflexivity) Hbk LkS eq_refl). }
    pose proof INV3 as INVx.
    destruct INVx as ((FPK3 & MI3 & STK3 & RX3 & AH3 & LR3 & AP3 & SC3 & EC3 & SR3 & KP3 & RT3 & GL3 & SZ3 & SW3)
                      & XP3 & ND3 & IDS3).
    pose proof (gzw_fpA _ _ _ _ _ _ _ _ p AH3 IkS3 AkS SkS ltac:(lia)) as FP4.
     
    assert (XLOC3 : forall a, GzipRuntimePinA.region LOCPS tp a -> ~ X3 a).
    { intros a Ha HX. destruct (XH3 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzw_blk_offA _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
     
    destruct (K_next_pre GZCLOSE_DEPTH_SA TB GZERRN_DEPTH_SA Tg L RNG RNG3 m st d
                LB LBL FK ra (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x178)) sp tp fc lo B X3 st3 d3 m4 LBL3 fc3
                CP PIN INV3 XLOC3 HG0 HGD ltac:(vm_compute; reflexivity) DS3 DC3 ltac:(lia)
                ltac:(lia)) as [PREg PIN4].
    pose proof PREg as PREgx.
    destruct PREgx as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & MIg & _ & _ & _ & _ & (FSg & _ & FIg & _) & _) _].
     
    assert (MSGB : forall bm sm, gz_msg g = GzMsg bm sm ->
                     exists km, Lm bm = Some km /\ In km LBL
                                /\ LibBlkMapA.bmapA (DState.d_blocks d3) LBL3 bm = Some km
                                /\ In bm (gz_blks g) /\ In bm (GzStateBlkA.gz_ownedA g) /\ bm <> gz_self g).
    { intros bm sm EM. destruct (gzw_msgblkA Lm g LBL bm sm HIH EM) as (IB & IO & (km & Lkm & Ikm)).
      exists km. split; [exact Lkm|]. split; [exact Ikm|]. split.
      - destruct FI3 as (FI3a & _ & _). apply (FI3a bm km); [| exact Lkm].
        intros Hin. destruct (FdB bm Hin) as (_ & _ & _ & NM). exact (NM bm sm EM eq_refl).
      - split; [exact IB|]. split; [exact IO|].
        intros E. destruct HIH as (HND & _ & _).
        assert (HT : In (gz_self g) (GzStateBlkA.gz_ownedA g)) by (rewrite <- E; exact IO).
        unfold GzStateBlkA.gz_ownedA, gz_blks in HT. unfold gz_blks in HND. simpl in HT, HND.
        exact (GzCloseKitP.nodup_cons_notin _ _ HND HT). }
     
    apply gzw_prefixA.
    apply (gzw_m_gerrA RNG3 _ ra3 (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t03 t13 t23 (Z_to_bv 64 SHB)
             a03 a13 a23 a33 a43 a53 a63 a73 (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63 F3 fc3 m4 p
             FIg).
    apply ExecF.evtF_done. cbv beta.
     
    unfold gzw_k3.
    eapply (K_seq RNG3 (fun hk => GzErrorS.gz_msg_free_h hk g) (fun _ hk => gzw_k4 g ret1 hk) d3)
      with (l2 := [ZHooksD.ZF (gz_self g); ZHooksD.ZF (gz_path_blk g)]).
    { exact (GzCloseKitP.run_msg _ _ _ _ _ [] g). }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT3.
      exact (runw_k4 _ _ _ _ _ l g ret1 r e' sy' SC). }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { eapply HGERR with (LB := LB) (LBL := LBL3) (lo := lo) (B := B) (p := p) (g := g) (ma := ma).
      - rewrite unsigned_lit by lia. reflexivity.
      - exact Hp.
      - reflexivity.
      - reflexivity.
      - exact C1204.
      - exact HER.
      - exact C1284.
      - exact MSG4.
      - exists kS. split; [exact IkS3|]. split; [exact AkS | exact SkS].
      - exact GB4.
      - intros bm sm km EM Lkm. destruct (MSGB bm sm EM) as (km0 & Lkm0 & _ & Lkm3 & _ & IO & _).
        rewrite Lkm3 in Lkm. injection Lkm as <-.
        exact (AP bm km0 IO Lkm0).
      - unfold GzCloseCalleeSA.ids_listedA, GzCloseCalleeSA.msg_freesA. destruct (gz_msg_freed g) as [bf |] eqn:EF.
        + assert (EMb : exists sm, gz_msg g = GzMsg bf sm).
          { unfold gz_msg_freed in EF. destruct (gz_msg g) as [| bm sm]; [discriminate|].
            destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection EF as <-. exists sm. reflexivity. }
          destruct EMb as (sm & EM). destruct (MSGB bf sm EM) as (km0 & _ & _ & Lkm3 & _ & _ & _).
          split; [constructor; [intros Hn; inversion Hn | constructor]|].
          intros b [<- | []]. split; [exact (gzw_bmap_lookupA _ _ _ _ Lkm3)|].
          exists km0. split; [exact Lkm3 | exact (LibBlkMapA.bmapA_In _ _ _ _ Lkm3)].
        + split; [constructor|]. intros b [].
      - exact PREg. }
    intros [u4 d4] st4 RNG4 ms4 POST4.
    pose proof (@ATOP_hi rc) as AHI.
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (apply PinnedCloseKitA.gzk_usk; lia).
    assert (RAd4 : 0 <= AddrAS.f_gzclose_w + 0x178 < 2 ^ 64) by (vm_compute; split; [discriminate | reflexivity]).
    assert (RAf0 : 4096 <= AddrAS.f_gzclose_w + 0x194 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
    destruct POST4 as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d
                       & F4 & fc4 & m5 & LBL4 & E4 & CP4 & FD4 & (C120z & C128z)).
    subst ms4. cbn [snd].
    rewrite (ret_pc_even (AddrAS.f_gzclose_w + 0x178) ltac:(lia) ltac:(vm_compute; reflexivity)).
    pose proof FD4 as FD4x. destruct FD4x as (DE4 & LK4 & LS4 & BK4).
    assert (DT4 : DState.d_t d4 = DState.d_t d) by (rewrite DE4; exact DT3).
    assert (DA4 : DState.d_alloc_n d4 = DState.d_alloc_n d) by (rewrite DE4; exact DA3).
    assert (DS4 : DState.d_sched32 d4 = DState.d_sched32 d) by (rewrite DE4; exact DS3).
    assert (DC4 : DState.d_cfg d4 = DState.d_cfg d) by (rewrite DE4; exact DC3).
    set (Xg := GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d3) LBL3) p g) in *.
     
    assert (MSGF : forall b a, gz_msg_freed g = Some b -> GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d3) LBL3) [b] a ->
                     exists km sm, gz_msg g = GzMsg b sm /\ Lm b = Some km /\ In km LBL
                                   /\ LibBlkMapA.ab3_addr km <= a < LibBlkMapA.ab3_addr km + LibBlkMapA.ab3_size km
                                   /\ In b (gz_blks g) /\ In b (GzStateBlkA.gz_ownedA g) /\ b <> gz_self g).
    { intros b a EF (b' & k & [<- | []] & Lk & Hk).
      unfold gz_msg_freed in EF. destruct (gz_msg g) as [| bm sm] eqn:EM; [discriminate|].
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection EF as Eb. subst b.
      destruct (MSGB bm sm eq_refl) as (km & Lkm & Ikm & Lkm3 & IB & IO & NE).
      rewrite Lkm3 in Lk. injection Lk as <-.
      exists km, sm. exact (conj eq_refl (conj Lkm (conj Ikm (conj Hk (conj IB (conj IO NE)))))). }
    assert (XgH : forall a, Xg a -> exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros a [H | [H | (b & EF & HBm)]].
      - exists kS. split; [exact IkS | lia].
      - exists kS. split; [exact IkS | lia].
      - destruct (MSGF b a EF HBm) as (km & sm & _ & _ & Ikm & Hk & _). exists km. exact (conj Ikm Hk). }
    assert (XgF : forall a, Xg a -> GzStateBlkA.gzfpA Lm p g a).
    { intros a [H | [H | (b & EF & HBm)]]; [left; lia | left; lia |].
      destruct (MSGF b a EF HBm) as (km & sm & _ & Lkm & _ & Hk & IB & _ & NE).
      right. exists b, km. exact (conj IB (conj NE (conj Lkm Hk))). }
     
    destruct (gzw_stepA TB L RNG m st d LB LBL FK ra sp tp fc lo B X3 st3 d3 m4 LBL3 fc3 RNG3 GZERRN_DEPTH_SA Xg st4 d4 m5
                LBL4 fc4 RNG4 CP PIN INV3 XH3 DS3 DC3 DA3 HG0 HG8 HGD CP4 XgH) as [INV4 FRK4].
    assert (FR5 : rw_cells psegsAS m5 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (apply FRK4; [lia | cbn [cells_size csize]; lia | exact FR4]).
     
    assert (MSF : forall b, In b (GzCloseCalleeSA.msg_freesA g) -> exists bm sm, gz_msg g = GzMsg bm sm /\ b = bm).
    { unfold GzCloseCalleeSA.msg_freesA. intros b Hb. destruct (gz_msg_freed g) as [bf |] eqn:EF; [| destruct Hb].
      destruct Hb as [<- | []]. unfold gz_msg_freed in EF. destruct (gz_msg g) as [| bm sm] eqn:EM; [discriminate|].
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection EF as Eb. subst bf. exists bm, sm. split; reflexivity. }
    assert (IkS4 : In kS LBL4).
    { apply (LS4 kS IkS3). intros b Hb Lb. destruct (MSF b Hb) as (bm & sm & EM & ->).
      destruct (MSGB bm sm EM) as (km & Lkm & _ & Lkm3 & IBm & _ & NE).
      rewrite Lkm3 in Lb. injection Lb as ->.
      destruct HIH as (_ & _ & HINJ). apply NE.
      exact (HINJ bm (gz_self g) kS kS IBm ltac:(unfold gz_blks; left; reflexivity) Lkm LkS eq_refl). }
    pose proof CP4 as CP4x. destruct CP4x as ((_ & MI5 & STK5 & _ & AH5 & _) & _).
    pose proof (gzw_blk_keepA _ _ _ _ _ _ _ _ m4 m5 kS p AH3 AH5 (gzw_inLBL LB LBL3 FK kS IkS3)
                  (gzw_inLBL LB LBL4 FK kS IkS4) AkS SkS GB4) as GB5.
    assert (SCELL : forall (A : Z) (cs : list cell), p <= A -> A + Z.of_nat (cells_size cs) <= p + 120 ->
                      rw_cells psegsAS m4 A cs -> rw_cells psegsAS m5 A cs).
    { intros A cs HA1 HA2 RC.
      apply (K_cells_back GZERRN_DEPTH_SA (Z_to_bv 64 (bv_unsigned sp - 32)) tp L RNG3 RNG4 LB LBL3 LBL4 FK Xg lo B m4 m5
               st4 d4 fc4 A cs CP4); [| exact RC].
      intros a Ha.
      destruct (K_heap_client L RNG3 _ (GzCallA.gz_blocksA LB LBL3 FK) m4 kS
                  (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32))) a AH3 (gzw_inLBL LB LBL3 FK kS IkS3)
                  ltac:(rewrite AkS; lia)) as [CL NX].
      split; [lia|]. split; [exact CL|]. split; [| rewrite Y1; exact NX].
      intros [H | [H | (b & EF & HBm)]]; [lia | lia |].
      destruct (MSGF b a EF HBm) as (km & sm & _ & Lkm & _ & Hk & _ & IO & _).
      destruct (AP b km IO Lkm); lia. }
    pose proof (SCELL (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CFD4) as CFD5.
    pose proof (SCELL (p + 32) [C8 (Z_to_bv 64 pa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CPA4) as CPA5.
     
    assert (XH4 : forall a, X3 a \/ Xg a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a [H | H]; [exact (XH3 a H) | exact (XgH a H)]).
    assert (XLOC4 : forall a, GzipRuntimePinA.region LOCPS tp a -> ~ (X3 a \/ Xg a)).
    { intros a Ha HX. destruct (XH4 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzw_blk_offA _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    destruct (K_next_pre GZCLOSE_DEPTH_SA TB FREE_DEPTH_SA 0 L RNG RNG4 m st d LB LBL FK ra
                (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x194)) sp tp fc lo B (fun a => X3 a \/ Xg a) st4 d4 m5 LBL4 fc4
                CP PIN INV4 XLOC4 HF0 HFD' ltac:(rewrite unsigned_lit by lia; vm_compute; reflexivity) DS4 DC4
                ltac:(lia) ltac:(lia)) as [PREp PIN5].
    pose proof PREp as PREpx.
    destruct PREpx as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & FIp & _) & _) _].
    pose proof (gzw_fpA _ _ _ _ _ _ _ _ p AH5 IkS4 AkS SkS ltac:(lia)) as FP5.
     
    apply gzw_prefixA.
    apply (gzw_m_pathA RNG4 _ (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x178)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp
             t0d t1d t2d (Z_to_bv 64 SHB) a0d a1d a2d a3d a4d a5d a6d a7d (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3d t4d t5d t6d F4 fc4 m5 p pa Hp ltac:(lia) eq_refl CPA5 MI5 FIp GB5 FP5).
    intros a1'. apply ExecF.evtF_done. cbv beta.
     
    unfold gzw_k4.
    eapply (K_seq RNG4 (fun hk => ZHooksS.gh_free hk (gz_path_blk g)) (fun _ hk => gzw_k5 g ret1 hk) d4)
      with (l2 := [ZHooksD.ZF (gz_self g)]).
    { reflexivity. }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT4.
      exact (runw_k5 _ _ _ _ _ l g ret1 r e' sy' SC). }
     
    assert (PNM : forall bm sm, gz_msg g = GzMsg bm sm -> gz_path_blk g <> bm).
    { intros bm sm EM E. destruct HIH as (HND & _ & _). unfold gz_blks in HND. rewrite EM in HND. cbn [app] in HND.
      inversion HND as [| x l Hx Hl].
      apply (GzCloseKitP.nodup_cons_notin _ _ Hl).
      apply in_or_app; right. apply in_or_app; right. rewrite E. left. reflexivity. }
    assert (PNF : ~ In (gz_path_blk g) Fd) by (intros H; destruct (FdB _ H) as (_ & _ & NP & _); exact (NP eq_refl)).
    assert (PNMF : ~ In (gz_path_blk g) (GzCloseCalleeSA.msg_freesA g)).
    { intros H. destruct (MSF _ H) as (bm & sm & EM & E). exact (PNM bm sm EM E). }
    assert (BKp3 : LibBlkMapA.bmapA (DState.d_blocks d3) LBL3 (gz_path_blk g) = Some kp).
    { destruct FI3 as (FI3a & _ & _). exact (FI3a _ kp PNF Lkp). }
    pose proof (BK4 _ kp PNMF BKp3) as BKp4.
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ BKp4) as Ikp4.
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Lkp) as Ikp.
    destruct (BLW kp (in_or_app _ _ _ (or_intror Ikp))) as (BP0 & BP1 & BP2).
    assert (LKp4 : ZHooksD.blk_lookup (gz_path_blk g) (DState.d_blocks d4) <> None).
    { rewrite LK4, (GzCloseKitP.existsb_notin _ _ PNMF).
      destruct FI3 as (_ & _ & FI3c). rewrite FI3c, (GzCloseKitP.existsb_notin _ _ PNF).
      exact (gzw_bmap_lookupA _ _ _ _ Lkp). }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL4) (lo := lo) (B := B) (b := gz_path_blk g) (k := kp).
      - split; [constructor; [intros Hn; inversion Hn | constructor] |].
        intros b [<- | []]. split; [exact LKp4 | exists kp; exact (conj BKp4 Ikp4)].
      - exact BKp4.
      - rewrite unsigned_lit by lia. symmetry. exact Akp.
      - rewrite USK. rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. exact (proj1 (proj2 (proj2 (H_ROWS L Y13)))).
      - rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. intros HE. vm_compute in HE. discriminate HE.
      - exact PREp. }
    intros [u5 d5] st5 RNG5 ms5 POST5.
    destruct POST5 as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e
                       & F5 & fc5 & m6 & LBL5 & E5 & CP5 & FD5 & _).
    subst ms5. cbn [snd].
    rewrite (ret_pc_even (AddrAS.f_gzclose_w + 0x194) ltac:(lia) ltac:(vm_compute; reflexivity)).
    pose proof FD5 as FD5x. destruct FD5x as (DE5 & LK5 & LS5 & BK5).
    assert (DT5 : DState.d_t d5 = DState.d_t d) by (rewrite DE5; exact DT4).
    assert (DA5 : DState.d_alloc_n d5 = DState.d_alloc_n d) by (rewrite DE5; exact DA4).
    assert (DS5 : DState.d_sched32 d5 = DState.d_sched32 d) by (rewrite DE5; exact DS4).
    assert (DC5 : DState.d_cfg d5 = DState.d_cfg d) by (rewrite DE5; exact DC4).
    set (Xp := GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d4) LBL4) [gz_path_blk g]) in *.
     
    assert (PNS : gz_path_blk g <> gz_self g).
    { intros E. destruct HIH as (HND & _ & _). unfold gz_blks in HND. cbn [app] in HND.
      apply (GzCloseKitP.nodup_cons_notin _ _ HND). rewrite E. left. reflexivity. }
    assert (XpH : forall a, Xp a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros a (b' & k & [<- | []] & Lk & Hk). rewrite BKp4 in Lk. injection Lk as <-.
      exists kp. exact (conj Ikp Hk). }
    assert (XpF : forall a, Xp a -> GzStateBlkA.gzfpA Lm p g a).
    { intros a (b' & k & [<- | []] & Lk & Hk). rewrite BKp4 in Lk. injection Lk as <-.
      right. exists (gz_path_blk g), kp. split; [unfold gz_blks; right; left; reflexivity|].
      exact (conj PNS (conj Lkp Hk)). }
     
    destruct (gzw_stepA TB L RNG m st d LB LBL FK ra sp tp fc lo B (fun a => X3 a \/ Xg a) st4 d4 m5 LBL4 fc4 RNG4
                FREE_DEPTH_SA Xp st5 d5 m6 LBL5 fc5 RNG5 CP PIN INV4 XH4 DS4 DC4 DA4 HF0 HF8 HFD' CP5 XpH)
      as [INV5 FRK5].
    assert (FR6 : rw_cells psegsAS m6 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (apply FRK5; [lia | cbn [cells_size csize]; lia | exact FR5]).
     
    assert (IkS5 : In kS LBL5).
    { apply (LS5 kS IkS4). intros b [<- | []] Lb. rewrite BKp4 in Lb. injection Lb as Ek.
      apply PNS. destruct HIH as (_ & _ & HINJ).
      exact (HINJ _ _ kp kS ltac:(unfold gz_blks; right; left; reflexivity) ltac:(unfold gz_blks; left; reflexivity)
               Lkp LkS (f_equal (fun k => fst (fst k)) Ek)). }
    pose proof CP5 as CP5x. destruct CP5x as ((_ & MI6 & STK6 & _ & AH6 & _) & _).
    pose proof (gzw_blk_keepA _ _ _ _ _ _ _ _ m5 m6 kS p AH5 AH6 (gzw_inLBL LB LBL4 FK kS IkS4)
                  (gzw_inLBL LB LBL5 FK kS IkS5) AkS SkS GB5) as GB6.
    assert (CFD6 : rw_cells psegsAS m6 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))]).
    { apply (K_cells_back FREE_DEPTH_SA (Z_to_bv 64 (bv_unsigned sp - 32)) tp L RNG4 RNG5 LB LBL4 LBL5 FK Xp lo B m5 m6
               st5 d5 fc5 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] CP5); [| exact CFD5].
      intros a Ha. cbn [cells_size csize] in Ha.
      destruct (K_heap_client L RNG4 _ (GzCallA.gz_blocksA LB LBL4 FK) m5 kS
                  (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32))) a AH5 (gzw_inLBL LB LBL4 FK kS IkS4)
                  ltac:(rewrite AkS; lia)) as [CL NX].
      split; [lia|]. split; [exact CL|]. split; [| rewrite Y1; exact NX].
      intros (b' & k & [<- | []] & Lk & Hk). rewrite BKp4 in Lk. injection Lk as <-.
      assert (IOp : In (gz_path_blk g) (GzStateBlkA.gz_ownedA g))
        by (unfold GzStateBlkA.gz_ownedA, gz_blks; simpl; left; reflexivity).
      destruct (AP (gz_path_blk g) kp IOp Lkp); lia. }
     
    assert (XH5 : forall a, (X3 a \/ Xg a) \/ Xp a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a [H | H]; [exact (XH4 a H) | exact (XpH a H)]).
    assert (XLOC5 : forall a, GzipRuntimePinA.region LOCPS tp a -> ~ ((X3 a \/ Xg a) \/ Xp a)).
    { intros a Ha HX. destruct (XH5 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzw_blk_offA _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    destruct (K_resume GZCLOSE_DEPTH_SA TB 0 L RNG RNG5 m st d LB LBL FK ra sp tp fc lo B
                (fun a => (X3 a \/ Xg a) \/ Xp a) st5 d5 m6 LBL5 fc5 CP PIN INV5 XLOC5 ltac:(lia) DS5 DC5
                ltac:(lia) ltac:(lia)) as [CP6 PIN6].
    destruct (K_close_pre GZCLOSE_DEPTH_SA 0 L RNG5 m6 st5 d5 LB LBL5 FK ra sp tp fc5 lo B CP6 HD_CLOSE)
      as (SYP & ERP & RI6 & RL6 & RE6).
    pose proof (gzw_fpA _ _ _ _ _ _ _ _ p AH6 IkS5 AkS SkS ltac:(lia)) as FP6.
     
    assert (RUNC : ZHooksS.gh_close (ZHooksS.hooksS ZHooksD.G0) (gz_fd g) (ZHooksS.gs0 d5)
                   = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
                       (r, ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])).
    { cbn [ZHooksS.hooksS ZHooksS.gh_close]. unfold ZHooksS.sys_step, ZHooksS.gs0.
      cbn [ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT5, SC. reflexivity. }
    unfold gzw_k5.
    eapply (K_seq RNG5 (fun hk => ZHooksS.gh_close hk (gz_fd g)) (fun r0 hk => gzw_k7 g r0 ret1 hk) d5)
      with (l2 := [ZHooksD.ZF (gz_self g)]).
    { exact RUNC. }
    { intros l. exact (runw_k7 _ _ _ _ _ l g ret1 r). }
    apply (K_lift_ghost RNG5 (fun hk => ZHooksS.gh_close hk (gz_fd g)) d5 r
             (ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])).
    { exact RUNC. }
    { reflexivity. }
    cbv beta. cbn [fst snd].
    set (d6 := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])
                 d5) in *.
    assert (ZE1 : DslZlibS.zt_sys (DState.d_t d6) = sy') by reflexivity.
    assert (ZE2 : DslZlibS.zt_errno (DState.d_t d6) = e') by reflexivity.
    assert (ZE3 : DState.d_alloc_n d6 = DState.d_alloc_n d5) by reflexivity.
    assert (ZE4 : DState.d_blocks d6 = DState.d_blocks d5) by reflexivity.
    assert (ZE5 : DState.d_sched32 d6 = DState.d_sched32 d5) by reflexivity.
    assert (ZE6 : DState.d_cfg d6 = DState.d_cfg d5) by reflexivity.
     
    apply (gzw_m_closeA RNG5 _ (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x194)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp
             tp t0e t1e t2e (Z_to_bv 64 SHB) a0e a1e a2e a3e a4e a5e a6e a7e (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3e t4e t5e t6e F5 fc5 m6 p (gz_fd g) Hp ltac:(lia) eq_refl HFD CFD6 MI6 RI6 GB6 FP6).
    intros a1x.
     
    pose proof (HCLOSE RNG5 (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x1b0)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t0e t1e
                  t2e (Z_to_bv 64 p) (Z_to_bv 64 SHB) (Z_to_bv 64 (gz_fd g)) a1x a2e a3e a4e a5e a6e a7e
                  (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e F5 fc5 m6
                  (DslZlibS.zt_sys (DState.d_t d5)) (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d5))) (gz_fd g) lo
                  SYP ERP eq_refl HFD RI6 RL6 RE6) as HC.
    rewrite DT5 in HC.
    destruct (gzw_sys_close_eA _ _ _ _ _ _ SC) as [SC2 EZ].
    rewrite SC2 in HC. cbv beta iota zeta in HC.
    eapply ExecF.evtF_mono; [exact HC|].
    intros ms7 (t0f & t1f & t2f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & m7
                & E7 & MU7 & WM7 & MI7 & ST7 & SC7 & EC7).
    subst ms7. cbv beta.
    assert (RA10c : 4096 <= AddrAS.f_gzclose_w + 0x1b0 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
    assert (RA118 : 4096 <= AddrAS.f_gzclose_w + 0x1c4 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
    rewrite (ret_pc_even (AddrAS.f_gzclose_w + 0x1b0) ltac:(lia) ltac:(vm_compute; reflexivity)).
    rewrite EZ in EC7.
     
    pose proof (K_close_post GZCLOSE_DEPTH_SA 0 L RNG5 m6 m7 st5 d5 d6 LB LBL5 FK ra sp tp fc5 lo B (fun _ => False) sy' e'
                  CP6 HD_CLOSE MU7 WM7 MI7 ST7 SC7 EC7 ZE1 ZE2 ZE3 ZE4 ZE5 ZE6) as POSTc.
    pose proof (K_trans GZCLOSE_DEPTH_SA sp tp L RNG RNG5 RNG5 LB LBL LBL5 LBL5 FK
                  (fun a => (X3 a \/ Xg a) \/ Xp a) (fun _ => False) lo B m m6 m7 st5 st5 d5 d6 fc5 fc5 INV5 POSTc) as INV7.
    assert (FR7 : rw_cells psegsAS m7 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (apply (K_close_frame GZCLOSE_DEPTH_SA 0 L RNG5 m6 m7 st5 d5 LB LBL5 FK ra sp tp fc5 lo B
                   (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] CP6 HD_CLOSE MU7 WM7);
          [lia | cbn [cells_size csize]; lia | exact FR6]).
     
    assert (FV4 : PinnedCloseKitA.gzk_freed_invA Lm d d4 LBL LBL4 (Fd ++ GzCloseCalleeSA.msg_freesA g)).
    { apply (PinnedCloseKitA.gzk_freed_stepA Lm d d3 d4 LBL LBL3 LBL4 Fd _ FI3 FD4).
      intros b Hb. destruct (MSF b Hb) as (bm & sm & EM & ->).
      destruct (MSGB bm sm EM) as (km & Lkm & _). split; [| exists km; exact Lkm].
      intros HF. destruct (FdB bm HF) as (_ & _ & _ & NM). exact (NM bm sm EM eq_refl). }
    assert (FV5 : PinnedCloseKitA.gzk_freed_invA Lm d d5 LBL LBL5
                    ((Fd ++ GzCloseCalleeSA.msg_freesA g) ++ [gz_path_blk g])).
    { apply (PinnedCloseKitA.gzk_freed_stepA Lm d d4 d5 LBL LBL4 LBL5 _ _ FV4 FD5).
      intros b [<- | []]. split; [| exists kp; exact Lkp].
      intros HF. apply in_app_or in HF. destruct HF as [HF | HF]; [exact (PNF HF) | exact (PNMF HF)]. }
    pose proof (PinnedCloseKitA.gzk_freed_sameA Lm d d5 d6 LBL LBL5 _ FV5 ZE4) as FV6.
    assert (SNF : ~ In (gz_self g) ((Fd ++ GzCloseCalleeSA.msg_freesA g) ++ [gz_path_blk g])).
    { intros HF. apply in_app_or in HF. destruct HF as [HF | HF].
      - apply in_app_or in HF. destruct HF as [HF | HF].
        + destruct (FdB _ HF) as (_ & NS & _). exact (NS eq_refl).
        + destruct (MSF _ HF) as (bm & sm & EM & E). destruct (MSGB bm sm EM) as (_ & _ & _ & _ & _ & _ & NE).
          exact (NE (eq_sym E)).
      - destruct HF as [E | []]. exact (PNS E). }
    assert (BKs6 : LibBlkMapA.bmapA (DState.d_blocks d6) LBL5 (gz_self g) = Some kS).
    { rewrite ZE4. destruct FV5 as (I1 & _ & _). exact (I1 _ kS SNF LkS). }
    assert (LKs6 : ZHooksD.blk_lookup (gz_self g) (DState.d_blocks d6) <> None).
    { rewrite ZE4. destruct FV5 as (_ & _ & I3). rewrite I3.
      rewrite (GzCloseKitP.existsb_notin _ _ SNF). exact (gzw_bmap_lookupA _ _ _ _ LkS). }
     
    assert (XH7 : forall a, ((X3 a \/ Xg a) \/ Xp a) \/ False ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a [H | []]; exact (XH5 a H)).
    assert (XLOC7 : forall a, GzipRuntimePinA.region LOCPS tp a -> ~ (((X3 a \/ Xg a) \/ Xp a) \/ False)).
    { intros a Ha HX. destruct (XH7 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzw_blk_offA _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    destruct (K_next_pre GZCLOSE_DEPTH_SA TB FREE_DEPTH_SA 0 L RNG RNG5 m st d LB LBL FK ra
                (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x1c4)) sp tp fc lo B (fun a => ((X3 a \/ Xg a) \/ Xp a) \/ False)
                st5 d6 m7 LBL5 fc5 CP PIN INV7 XLOC7 HF0 HFD'
                ltac:(rewrite unsigned_lit by lia; vm_compute; reflexivity) (eq_trans ZE5 DS5) (eq_trans ZE6 DC5)
                ltac:(rewrite ZE3, DA5; lia) ltac:(rewrite ZE3, DA5; lia))
      as [PREs PIN7].
     
    pose proof (GzCloseKitP.sys_close_r _ _ _ _ _ _ SC) as R01.
    apply gzw_prefixA.
    apply (gzw_m_selfA RNG5 _ (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x1b0)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp
             t0f t1f t2f (Z_to_bv 64 SHB) a1f a2f a3f a4f a5f a6f a7f s3 s4 s5 s6 s7 s8 s9 s10 s11 t3f t4f t5f t6f F5 fc5
             m7 p r ret1 R01 HR1 RI6).
    intros s1w Es1w.
    apply ExecF.evtF_done. cbv beta.
    unfold gzw_k7.
    eapply (K_seq RNG5 (fun hk => ZHooksS.gh_free hk (gz_self g)) (fun _ _ => ZIface.sret (gzw_res r ret1)) d6)
      with (l2 := []).
    { reflexivity. }
    { intros l. reflexivity. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL5) (lo := lo) (B := B) (b := gz_self g) (k := kS).
      - split; [constructor; [intros Hn; inversion Hn | constructor] |].
        intros b [<- | []]. split; [exact LKs6 | exists kS; exact (conj BKs6 IkS5)].
      - exact BKs6.
      - rewrite unsigned_lit by lia. symmetry. exact AkS.
      - rewrite USK. rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. exact (proj2 (proj2 (proj2 (H_ROWS L Y13)))).
      - rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. intros HE. vm_compute in HE. discriminate HE.
      - exact PREs. }
    intros [u8 d8] st8 RNG8 ms8 POST8.
    destruct POST8 as (t0g & t1g & t2g & a0g & a1g & a2g & a3g & a4g & a5g & a6g & a7g & t3g & t4g & t5g & t6g
                       & F8 & fc8 & m8 & LBL8 & E8 & CP8 & FD8 & _).
    subst ms8. cbn [snd fst].
    rewrite (ret_pc_even (AddrAS.f_gzclose_w + 0x1c4) ltac:(lia) ltac:(vm_compute; reflexivity)).
    set (Xs := GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d6) LBL5) [gz_self g]) in *.
    assert (XsH : forall a, Xs a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros a (b' & k & [<- | []] & Lk & Hk). rewrite BKs6 in Lk. injection Lk as <-. exists kS. exact (conj IkS Hk). }
    pose proof FD8 as FD8x. destruct FD8x as (DE8 & _ & _ & _).
    assert (DA8 : DState.d_alloc_n d8 = DState.d_alloc_n d) by (rewrite DE8; exact (eq_trans ZE3 DA5)).
    assert (DS8 : DState.d_sched32 d8 = DState.d_sched32 d) by (rewrite DE8; exact (eq_trans ZE5 DS5)).
    assert (DC8 : DState.d_cfg d8 = DState.d_cfg d) by (rewrite DE8; exact (eq_trans ZE6 DC5)).
    destruct (gzw_stepA TB L RNG m st d LB LBL FK ra sp tp fc lo B (fun a => ((X3 a \/ Xg a) \/ Xp a) \/ False)
                st5 d6 m7 LBL5 fc5 RNG5 FREE_DEPTH_SA Xs st8 d8 m8 LBL8 fc8 RNG8 CP PIN INV7 XH7
                (eq_trans ZE5 DS5) (eq_trans ZE6 DC5) (eq_trans ZE3 DA5) HF0 HF8 HFD' CP8 XsH)
      as [INV8 FRK8].
    assert (FR8 : rw_cells psegsAS m8 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (apply FRK8; [lia | cbn [cells_size csize]; lia | exact FR7]).
    pose proof CP8 as CP8x. destruct CP8x as ((_ & _ & STK8 & _) & _). rewrite USK in STK8.
    assert (FV8 : PinnedCloseKitA.gzk_freed_invA Lm d d8 LBL LBL8
                    (((Fd ++ GzCloseCalleeSA.msg_freesA g) ++ [gz_path_blk g]) ++ [gz_self g])).
    { apply (PinnedCloseKitA.gzk_freed_stepA Lm d d6 d8 LBL LBL5 LBL8 _ _ FV6 FD8).
      intros b [<- | []]. split; [exact SNF | exists kS; exact LkS]. }
     
    assert (XH8 : forall a, (((X3 a \/ Xg a) \/ Xp a) \/ False) \/ Xs a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a [H | H]; [exact (XH7 a H) | exact (XsH a H)]).
    assert (XLOC8 : forall a, GzipRuntimePinA.region LOCPS tp a -> ~ ((((X3 a \/ Xg a) \/ Xp a) \/ False) \/ Xs a)).
    { intros a Ha HX. destruct (XH8 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzw_blk_offA _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    destruct (K_resume GZCLOSE_DEPTH_SA TB 0 L RNG RNG8 m st d LB LBL FK ra sp tp fc lo B
                (fun a => (((X3 a \/ Xg a) \/ Xp a) \/ False) \/ Xs a) st8 d8 m8 LBL8 fc8 CP PIN INV8 XLOC8 ltac:(lia)
                DS8 DC8 ltac:(lia) ltac:(lia)) as [CP9 _].
    pose proof CP9 as CP9x.
    destruct CP9x as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (FS9 & _ & IM9 & _) & _) _].
    assert (RS9 : ExecF.rng RNG8 lo (bv_unsigned sp - lo))
      by (apply (ExecF.rng_sub RNG8 lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo)); [exact FS9 | lia | lia]).
     
    apply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA aptrA (ModelA.amallocD RESV) ModelA.afreeD RNG8 Z ZHooksD.G0
             (fun _ => ZIface.sret (gzw_res r ret1)) (gzw_res r ret1) d8 st8).
    { reflexivity. }
    replace (Z_to_bv 64 (bv_unsigned sp - 32)) with (Z_to_bv 64 (bv_unsigned sp + -32)) by (f_equal; lia).
    apply (@gzw_m_retA rc RNG8 _ ra sp gp tp s0 s1 s2 (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x1c4)) t0g t1g t2g
             (Z_to_bv 64 p) s1w a0g a1g a2g a3g a4g a5g a6g a7g (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3g t4g t5g t6g F8 fc8 m8 lo FR8 STK8 ltac:(lia) ltac:(lia) ltac:(lia) RS9 IM9).
    intros _.
    apply ExecF.evtF_done.
     
    hnf.
    exists t0g, t1g, t2g, a1g, a2g, a3g, a4g, a5g, a6g, a7g, t3g, t4g, t5g, t6g, F8, fc8, m8, LBL8.
    split; [subst s1w; reflexivity|].
    split.
    - apply (K_weaken GZCLOSE_DEPTH_SA sp tp L RNG LB LBL FK _ _ lo m st8 d8 m8 LBL8 fc8 B RNG8 INV8).
      intros a [[[[H | H] | H] | []] | H].
      + left. exact (XF3 a H).
      + left. exact (XgF a H).
      + left. exact (XpF a H).
      + right. destruct H as (b' & k & [<- | []] & Lk & Hk). rewrite BKs6 in Lk. injection Lk as <-.
        exists (gz_self g), kS. split; [left; reflexivity|]. exact (conj LkS Hk).
    - intros k Hk. destruct FV8 as (_ & I2 & _).
      destruct (I2 k Hk) as [H | (b & Hb & Hbk)]; [left; exact H | right].
      exists b. split; [| exact Hbk].
      apply in_app_or in Hb. destruct Hb as [Hb | [<- | []]]; [| unfold gz_blks; left; reflexivity].
      apply in_app_or in Hb. destruct Hb as [Hb | [<- | []]]; [| unfold gz_blks; right; left; reflexivity].
      apply in_app_or in Hb. destruct Hb as [Hb | Hb]; [exact (proj1 (FdB b Hb)) |].
      destruct (MSF b Hb) as (bm & sm & EM & ->). destruct (MSGB bm sm EM) as (_ & _ & _ & _ & IB & _). exact IB.
  Qed.

   
   
   
  Lemma gzw_tail_inA : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (L : alayout)
      (RNG : footprint) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
      (lo B TB : Z)
      (ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 : word) (F3 : bvmap 5 word) (fc3 : bv 32)
      (m4 : mem) (st3 : PStateA) (d3 : DSA) (LBL3 : list ablk3) (X3 : Z -> Prop) (RNG3 : footprint)
      (kS kp kbi : ablk3) (bi : N) (pa ma ia ret1 r e' : Z) (sy' : SysState.sysS) (Fd : list N),
    0 < p -> - 2 ^ 31 <= gz_err g < 2 ^ 31 -> - 2 ^ 31 <= gz_fd g < 2 ^ 31 -> - 2 ^ 31 <= ret1 < 2 ^ 31 ->
    Tg <= TB ->
    call_preA GZCLOSE_DEPTH_SA TB L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS LOCPS m tp ->
    GzStateBlkA.gz_in_heapA (PinnedCloseSpecA.gzc_LA d LBL) g LBL -> GzStateBlkA.gz_apartA (PinnedCloseSpecA.gzc_LA d LBL) g p ->
    PinnedCloseSpecA.gzc_LA d LBL (gz_self g) = Some kS -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS ->
    In kS LBL ->
    PinnedCloseSpecA.gzc_LA d LBL (gz_path_blk g) = Some kp -> LibBlkMapA.ab3_addr kp = pa ->
    SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) = (r, e', sy') ->
    call_postA GZCLOSE_DEPTH_SA sp tp L RNG LB LBL FK X3 lo m st3 d3 m4 LBL3 fc3 B RNG3 ->
    (forall a, X3 a -> GzStateBlkA.gzfpA (PinnedCloseSpecA.gzc_LA d LBL) p g a) ->
    (forall a, X3 a -> exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    PinnedCloseKitA.gzk_freed_invA (PinnedCloseSpecA.gzc_LA d LBL) d d3 LBL LBL3 Fd ->
    (forall b, In b Fd -> In b (gz_blks g) /\ b <> gz_self g /\ b <> gz_path_blk g
                          /\ (forall bm sm, gz_msg g = GzMsg bm sm -> b <> bm)) ->
    DState.d_t d3 = DState.d_t d -> DState.d_alloc_n d3 = DState.d_alloc_n d ->
    DState.d_sched32 d3 = DState.d_sched32 d -> DState.d_cfg d3 = DState.d_cfg d ->
    rw_cells psegsAS m4 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsAS m4 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ->
    rw_cells psegsAS m4 (p + 32) [C8 (Z_to_bv 64 pa)] ->
    rw_cells psegsAS m4 (p + 48) [C8 (Z_to_bv 64 ia)] ->
    rw_cells psegsAS m4 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ->
    rw_cells psegsAS m4 (p + 128) [C8 (Z_to_bv 64 ma)] ->
    GzStateA.msg_okA m4 (LibBlkMapA.bmapA (DState.d_blocks d3) LBL3) g ma ->
    gz_blkA m4 p ->
    In bi (gz_blks g) -> In bi (GzStateBlkA.gz_ownedA g) -> bi <> gz_self g -> bi <> gz_path_blk g ->
    (forall bm sm, gz_msg g = GzMsg bm sm -> bi <> bm) -> ~ In bi Fd ->
    PinnedCloseSpecA.gzc_LA d LBL bi = Some kbi -> LibBlkMapA.ab3_addr kbi = ia ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG3 (zlA ZHooksD.G0 (fun hk => gzw_k2 g bi ret1 hk) d3) st3
      (postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo m (PinnedCloseSpecA.gzc_LA d LBL) p g B)
      (MS (mkR ra3 (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t03 t13 t23 (Z_to_bv 64 p) (Z_to_bv 64 SHB) a03 a13 a23 a33
               a43 a53 a63 a73 (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63)
          F3 (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x14c)) fc3 None m4 (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc L RNG m st d LB LBL FK p g lo B TB
      ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 fc3 m4 st3 d3 LBL3 X3 RNG3
      kS kp kbi bi pa ma ia ret1 r e' sy' Fd
      Hp HER HFD HR1 HTB CP PIN HIH AP LkS AkS SkS IkS Lkp Akp SC INV3 XF3 XH3 FI3 FdB DT3 DA3 DS3 DC3
      FR4 CFD4 CPA4 CIA4 C1204 C1284 MSG4 GB4 Ibi IOi NSi NPi NMi NFi Lkbi Akbi.
    set (Lm := PinnedCloseSpecA.gzc_LA d LBL) in *.
    pose proof CP as CPx.
    destruct CPx as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                     (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
    destruct (gzr_sys_preA _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
    unfold GzCallA.GZA_PAGE in P9.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof HD_FREE as (HF0 & HF8 & HFD').
    pose proof HB as (_ & _ & _ & HTg0 & _).
    assert (BLW : forall k, In k (LB ++ LBL) ->
              0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
              /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hin.
      assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      exact (L3 _ _ _ _ _ _ P1 INB). }
    destruct (BLW kS (in_or_app _ _ _ (or_intror IkS))) as (BS0 & BS1 & BS2).
    assert (PB : p + 248 <= 2 ^ 64) by lia.
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (apply PinnedCloseKitA.gzk_usk; lia).
    assert (RA168 : 4096 <= AddrAS.f_gzclose_w + 0x168 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
    pose proof HIH as (HND & HIN & HINJ).
     
    assert (IkS3 : In kS LBL3).
    { destruct FI3 as (_ & FI3b & _). destruct (FI3b kS IkS) as [H | (b & Hb & Hbk)]; [exact H|].
      exfalso. destruct (FdB b Hb) as (Bin & Bns & _). apply Bns.
      exact (HINJ b (gz_self g) kS kS Bin ltac:(unfold gz_blks; left; reflexivity) Hbk LkS eq_refl). }
    pose proof INV3 as INVx.
    destruct INVx as ((FPK3 & MI3 & STK3 & RX3 & AH3 & LR3 & AP3 & SC3 & EC3 & SR3 & KP3 & RT3 & GL3 & SZ3 & SW3)
                      & XP3 & ND3 & IDS3).
    pose proof (gzw_fpA _ _ _ _ _ _ _ _ p AH3 IkS3 AkS SkS ltac:(lia)) as FP4.
     
    assert (BKi3 : LibBlkMapA.bmapA (DState.d_blocks d3) LBL3 bi = Some kbi).
    { destruct FI3 as (FI3a & _ & _). exact (FI3a _ kbi NFi Lkbi). }
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ BKi3) as Ikbi3.
    assert (Ikbi : In kbi LBL).
    { destruct (HIN bi Ibi) as (k & Lk & Ik). rewrite Lkbi in Lk. injection Lk as <-. exact Ik. }
    destruct (BLW kbi (in_or_app _ _ _ (or_intror Ikbi))) as (KI0 & KI1 & KI2).
    assert (LKi3 : ZHooksD.blk_lookup bi (DState.d_blocks d3) <> None).
    { destruct FI3 as (_ & _ & FI3c). rewrite FI3c, (GzCloseKitP.existsb_notin _ _ NFi).
      exact (gzw_bmap_lookupA _ _ _ _ Lkbi). }
     
    assert (MSGB : forall bm sm, gz_msg g = GzMsg bm sm ->
                     exists km, Lm bm = Some km /\ In km LBL
                                /\ LibBlkMapA.bmapA (DState.d_blocks d3) LBL3 bm = Some km
                                /\ In bm (gz_blks g) /\ In bm (GzStateBlkA.gz_ownedA g) /\ bm <> gz_self g).
    { intros bm sm EM. destruct (gzw_msgblkA Lm g LBL bm sm HIH EM) as (IB & IO & (km & Lkm & Ikm)).
      exists km. split; [exact Lkm|]. split; [exact Ikm|]. split.
      - destruct FI3 as (FI3a & _ & _). apply (FI3a bm km); [| exact Lkm].
        intros Hin. destruct (FdB bm Hin) as (_ & _ & _ & NM). exact (NM bm sm EM eq_refl).
      - split; [exact IB|]. split; [exact IO|].
        intros E. unfold gz_blks in HND.
        assert (HT : In (gz_self g) (GzStateBlkA.gz_ownedA g)) by (rewrite <- E; exact IO).
        unfold GzStateBlkA.gz_ownedA, gz_blks in HT. simpl in HT, HND.
        exact (GzCloseKitP.nodup_cons_notin _ _ HND HT). }
     
    assert (DISJ : forall b1 b2 k1 k2 a, In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 ->
                     Lm b1 = Some k1 -> Lm b2 = Some k2 ->
                     LibBlkMapA.ab3_addr k1 <= a < LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 ->
                     ~ (LibBlkMapA.ab3_addr k2 <= a < LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2)).
    { intros b1 b2 k1 k2 a H1 H2 NE Lk1 Lk2 A1 A2. apply NE.
      assert (IK1 : In k1 LBL).
      { destruct (HIN b1 H1) as (k & Lk & Ik). rewrite Lk1 in Lk. injection Lk as <-. exact Ik. }
      assert (IK2 : In k2 LBL).
      { destruct (HIN b2 H2) as (k & Lk & Ik). rewrite Lk2 in Lk. injection Lk as <-. exact Ik. }
      pose proof (A_BLKEQ L RNG _ _ m k1 k2 a P1 (gzw_inLBL LB LBL FK k1 IK1) (gzw_inLBL LB LBL FK k2 IK2) A1 A2) as E.
      subst k2. exact (HINJ b1 b2 k1 k1 H1 H2 Lk1 Lk2 eq_refl). }
     
    assert (XLOC3 : forall a, GzipRuntimePinA.region LOCPS tp a -> ~ X3 a).
    { intros a Ha HX. destruct (XH3 a HX) as (k & Hk & Hka).
      rewrite Y1 in Ha. exact (proj1 (gzw_blk_offA _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
    destruct (K_next_pre GZCLOSE_DEPTH_SA TB FREE_DEPTH_SA 0 L RNG RNG3 m st d LB LBL FK ra
                (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x168)) sp tp fc lo B X3 st3 d3 m4 LBL3 fc3
                CP PIN INV3 XLOC3 HF0 HFD' ltac:(rewrite unsigned_lit by lia; vm_compute; reflexivity) DS3 DC3
                ltac:(lia) ltac:(lia)) as [PREn PIN4].
    pose proof PREn as PREnx.
    destruct PREnx as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & IMn & _) & _) _].
     
    apply gzw_prefixA.
    apply (gzw_m_inA RNG3 _ ra3 (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t03 t13 t23 (Z_to_bv 64 SHB)
             a03 a13 a23 a33 a43 a53 a63 a73 (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63 F3 fc3
             m4 p ia Hp PB eq_refl CIA4 MI3 IMn GB4 FP4).
    intros a1n. apply ExecF.evtF_done. cbv beta.
     
    unfold gzw_k2.
    eapply (K_seq RNG3 (fun hk => ZHooksS.gh_free hk bi) (fun _ hk => gzw_k3 g ret1 hk) d3)
      with (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: GzCloseKitP.msglog g).
    { reflexivity. }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT3.
      exact (runw_k3 _ _ _ _ _ l g ret1 r e' sy' SC). }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL3) (lo := lo) (B := B) (b := bi) (k := kbi).
      - split; [constructor; [intros Hn; inversion Hn | constructor] |].
        intros b [<- | []]. split; [exact LKi3 | exists kbi; exact (conj BKi3 Ikbi3)].
      - exact BKi3.
      - rewrite unsigned_lit by lia. symmetry. exact Akbi.
      - rewrite USK. rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. exact (proj1 (proj2 (H_ROWS L Y13))).
      - rewrite unsigned_lit by lia. lia.
      - rewrite unsigned_lit by lia. intros HE. vm_compute in HE. discriminate HE.
      - exact PREn. }
    intros [un d5] st5 RNG5 ms5 POST5.
    destruct POST5 as (t0n & t1n & t2n & a0n & a1n' & a2n & a3n & a4n & a5n & a6n & a7n & t3n & t4n & t5n & t6n
                       & F5 & fc5 & m5 & LBL5 & E5 & CP5 & FD5 & _).
    subst ms5. cbn [snd].
    rewrite (ret_pc_even (AddrAS.f_gzclose_w + 0x168) ltac:(lia) ltac:(vm_compute; reflexivity)).
    pose proof FD5 as FD5x. destruct FD5x as (DE5 & LK5 & LS5 & BK5).
    assert (DT5 : DState.d_t d5 = DState.d_t d) by (rewrite DE5; exact DT3).
    assert (DA5 : DState.d_alloc_n d5 = DState.d_alloc_n d) by (rewrite DE5; exact DA3).
    assert (DS5 : DState.d_sched32 d5 = DState.d_sched32 d) by (rewrite DE5; exact DS3).
    assert (DC5 : DState.d_cfg d5 = DState.d_cfg d) by (rewrite DE5; exact DC3).
    set (Xn := GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d3) LBL3) [bi]) in *.
    assert (XnK : forall a, Xn a -> LibBlkMapA.ab3_addr kbi <= a < LibBlkMapA.ab3_addr kbi + LibBlkMapA.ab3_size kbi)
      by (intros a (b' & k & [<- | []] & Lk & Hk); rewrite BKi3 in Lk; injection Lk as <-; exact Hk).
    assert (XnH : forall a, Xn a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a H; exists kbi; exact (conj Ikbi (XnK a H))).
    assert (XnF : forall a, Xn a -> GzStateBlkA.gzfpA Lm p g a)
      by (intros a H; right; exists bi, kbi; exact (conj Ibi (conj NSi (conj Lkbi (XnK a H))))).
    assert (XnS : forall a, Xn a -> ~ (p <= a < p + 136)).
    { intros a H Hpa. pose proof (XnK a H). destruct (AP bi kbi IOi Lkbi); lia. }
    destruct (gzw_stepA TB L RNG m st d LB LBL FK ra sp tp fc lo B X3 st3 d3 m4 LBL3 fc3 RNG3
                FREE_DEPTH_SA Xn st5 d5 m5 LBL5 fc5 RNG5 CP PIN INV3 XH3 DS3 DC3 DA3 HF0 HF8 HFD' CP5 XnH)
      as [INV5 FRK5].
    assert (FR5 : rw_cells psegsAS m5 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (apply FRK5; [lia | cbn [cells_size csize]; lia | exact FR4]).
    pose proof CP5 as CP5x. destruct CP5x as ((_ & MI5 & _ & _ & AH5 & _) & _).
    assert (IkS5 : In kS LBL5).
    { apply (LS5 kS IkS3). intros b [<- | []] Lb. rewrite BKi3 in Lb. injection Lb as Ek. apply NSi.
      exact (HINJ bi (gz_self g) kbi kS Ibi ltac:(unfold gz_blks; left; reflexivity) Lkbi LkS
               (f_equal (fun k => fst (fst k)) Ek)). }
    assert (SC5 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 136 ->
                    rw_cells psegsAS m4 A cs -> rw_cells psegsAS m5 A cs)
      by (intros A cs HA1 HA2 RC; exact (gzw_cells_stepA _ _ _ _ _ _ _ _ _ _ _ _ _ m4 m5 _ _ _ _ kS p A cs CP5 Y1
                                            AH3 IkS3 AkS SkS XnS HA1 HA2 RC)).
    pose proof (SC5 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CFD4) as CFD5.
    pose proof (SC5 (p + 32) [C8 (Z_to_bv 64 pa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CPA4) as CPA5.
    pose proof (SC5 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C1204)
      as C1205.
    pose proof (SC5 (p + 128) [C8 (Z_to_bv 64 ma)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C1284) as C1285.
    pose proof (gzw_blk_keepA _ _ _ _ _ _ _ _ m4 m5 kS p AH3 AH5 (gzw_inLBL LB LBL3 FK kS IkS3)
                  (gzw_inLBL LB LBL5 FK kS IkS5) AkS SkS GB4) as GB5.
    assert (MSG5 : GzStateA.msg_okA m5 (LibBlkMapA.bmapA (DState.d_blocks d5) LBL5) g ma).
    { apply (gzw_msg_calleeA _ _ _ _ _ _ _ _ _ _ _ _ _ m4 m5 _ _ _ _ (LibBlkMapA.bmapA (DState.d_blocks d3) LBL3) _ g ma
               CP5 Y1 AH3); [| exact MSG4].
      intros bm sm km EM Lkm.
      destruct (MSGB bm sm EM) as (km0 & Lkm0 & Ikm0 & Lkm3 & IBm & IOm & NEm).
      rewrite Lkm3 in Lkm. injection Lkm as <-.
      pose proof (NMi bm sm EM) as NEi.
      split; [exact (BK5 bm km0 (fun H => NEi (match H with or_introl E => E | or_intror F => False_ind _ F end))
                       Lkm3)|].
      split; [exact (LibBlkMapA.bmapA_In _ _ _ _ Lkm3)|]. split.
      - apply (LS5 km0 (LibBlkMapA.bmapA_In _ _ _ _ Lkm3)). intros b [<- | []] Lb. rewrite BKi3 in Lb.
        injection Lb as Ek. apply NEi.
        exact (HINJ bi bm kbi km0 Ibi IBm Lkbi Lkm0 (f_equal (fun k => fst (fst k)) Ek)).
      - intros a Ha H. exact (DISJ bm bi km0 kbi a IBm Ibi (fun E => NEi (eq_sym E)) Lkm0 Lkbi Ha (XnK a H)). }
     
    assert (FV5 : PinnedCloseKitA.gzk_freed_invA Lm d d5 LBL LBL5 (Fd ++ [bi])).
    { apply (PinnedCloseKitA.gzk_freed_stepA Lm d d3 d5 LBL LBL3 LBL5 Fd _ FI3 FD5).
      intros b [<- | []]. split; [exact NFi | exists kbi; exact Lkbi]. }
    assert (FdB5 : forall b, In b (Fd ++ [bi]) -> In b (gz_blks g) /\ b <> gz_self g /\ b <> gz_path_blk g
                                /\ (forall bm sm, gz_msg g = GzMsg bm sm -> b <> bm)).
    { intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb | [<- | []]]; [exact (FdB b Hb)|].
      exact (conj Ibi (conj NSi (conj NPi NMi))). }
    assert (XF5 : forall a, X3 a \/ Xn a -> GzStateBlkA.gzfpA Lm p g a)
      by (intros a [H | H]; [exact (XF3 a H) | exact (XnF a H)]).
    assert (XH5 : forall a, X3 a \/ Xn a ->
              exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a [H | H]; [exact (XH3 a H) | exact (XnH a H)]).
     
    exact (gzw_tail2A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc L RNG m st d LB LBL FK p g lo B TB
             (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x168)) t0n t1n t2n a0n a1n' a2n a3n a4n a5n a6n a7n t3n t4n t5n t6n
             F5 fc5 m5 st5 d5 LBL5 (fun a => X3 a \/ Xn a) RNG5 kS kp pa ma ret1 r e' sy' (Fd ++ [bi])
             Hp HER HFD HR1 HTB CP PIN HIH AP LkS AkS SkS IkS Lkp Akp SC INV5 XF5 XH5 FV5 FdB5 DT5 DA5 DS5 DC5
             FR5 CFD5 CPA5 C1205 C1285 MSG5 GB5).
  Qed.

   
  

   
  Lemma gzw_tail1A : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (L : alayout)
      (RNG : footprint) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
      (lo B TB ret1 : Z)
      (ra3 t03 t13 t23 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 : word) (F3 : bvmap 5 word),
    0 < p -> - 2 ^ 31 <= ret1 < 2 ^ 31 -> Tg <= TB ->
    call_preA GZCLOSE_DEPTH_SA TB L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinA.pin psegsAS LOCPS m tp ->
    GzWriteSA.gz_whandleA gz_defrep gz_infrep m d LBL p g ->
    rw_cells psegsAS m (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (zlA ZHooksD.G0 (fun hk => gzw_tail_m g ret1 hk) d) st
      (postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo m (PinnedCloseSpecA.gzc_LA d LBL) p g B)
      (MS (mkR ra3 (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t03 t13 t23 (Z_to_bv 64 p) (Z_to_bv 64 SHB)
               (Z_to_bv 64 (p + 40)) a13 a23 a33 a43 a53 a63 a73 (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t33 t43 t53 t63)
          F3 (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x104)) fc None m (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc L RNG m st d LB LBL FK p g lo B TB ret1
      ra3 t03 t13 t23 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 Hp HR1 HTB CP PIN WH FR1.
    destruct WH as (HMD & HREP & HHV & (HWOK & HWNX) & HIH).
    change (LibBlkMapA.bmapA (DState.d_blocks d) LBL) with (PinnedCloseSpecA.gzc_LA d LBL) in *.
    set (Lm := PinnedCloseSpecA.gzc_LA d LBL) in *.
    destruct (gzw_rfieldsA _ _ _ _ _ _ HREP)
      as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & C120 & C128 & RS & BS & RG & AP & BF & GB).
    destruct (gzw_wfieldsA _ _ _ _ _ _ HREP) as (CDI & CSK).
    destruct BS as (kS & LkS & AkS & SkS).
    destruct RS as ((kp & Lkp & Akp & _) & _ & _ & MSG & BUFS & STRM).
    destruct RG as (_ & _ & _ & RFD & RSZ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RER & _).
    unfold gz_s32, gz_u32 in RFD, RSZ, RER.
    pose proof HIH as (HND & HIN & HINJ).
    assert (IkS : In kS LBL).
    { destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Lk & Ik).
      rewrite LkS in Lk. injection Lk as <-. exact Ik. }
    pose proof CP as CPx.
    destruct CPx as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                     (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
    destruct (gzr_sys_preA _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
    unfold GzCallA.GZA_PAGE in P9.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof HD_CLOSE as HDC. pose proof HD_FREE as (HF0 & HF8 & HFD'). pose proof HD_DEND as (HE0 & HE8 & HED).
    pose proof HB as (_ & _ & _ & HTg0 & _).
    destruct (gzw_belowA _ _ _ _ _ _ _ kS P1 IkS) as (BS0 & BS1 & BS2).
    pose proof (gzw_fpA _ _ _ _ _ _ _ _ p P1 IkS AkS SkS ltac:(lia)) as FP0.
    pose proof P15 as P15x. destruct P15x as (FS0 & _ & FI0 & _).
    assert (PB : p + 248 <= 2 ^ 64) by (clear - BS2 AkS SkS AHI; lia).
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (apply PinnedCloseKitA.gzk_usk; lia).
     
    assert (WFX0 : GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA LB LBL FK) (bv_unsigned sp - 32) (bv_unsigned sp)
                     (fun _ => False) []) by (apply Forall_nil).
    pose proof (K_frame_post GZCLOSE_DEPTH_SA TB L RNG m m st d LB LBL FK ra sp tp fc lo B (fun _ => False) []
                  CP ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [] m) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegsAS m) WFX0 P10 ST0) as POST0.
    destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g))
      as [[r e'] sy'] eqn:SC.
    pose proof HWOK as (WK & WX).
    pose proof WK as (_ & _ & _ & HD & _ & _ & _ & _ & _ & H1).
    pose proof WX as (_ & XB & _).
     
    assert (INB : gz_size g <> 0 -> exists bi bs kbi, gz_in g = Some (bi, bs) /\ Lm bi = Some kbi
                    /\ LibBlkMapA.ab3_addr kbi = ia /\ GzStateP.gz_bufs g = true).
    { intros NZ. destruct (H1 NZ) as (_ & (bi & bs & EIN & _) & _).
      assert (BUF1 : GzStateP.gz_bufs g = true).
      { destruct (GzStateP.gz_bufs g) eqn:EB; [reflexivity|]. destruct (BF eq_refl) as [E _]. rewrite EIN in E.
        discriminate E. }
      destruct (BUFS BUF1) as [BI _]. rewrite EIN in BI. destruct BI as ((kbi & Lkbi & Akbi & _) & _).
      exists bi, bs, kbi. exact (conj EIN (conj Lkbi (conj Akbi BUF1))). }
     
    assert (INFACTS : forall bi bs, gz_in g = Some (bi, bs) ->
              In bi (gz_blks g) /\ In bi (GzStateBlkA.gz_ownedA g) /\ bi <> gz_self g /\ bi <> gz_path_blk g
              /\ (forall bm sm, gz_msg g = GzMsg bm sm -> bi <> bm)).
    { intros bi bs EIN.
      assert (GBE : gz_blks g = gz_self g :: gz_path_blk g :: bi
                                :: ((match gz_out g with Some (b, _) => [b] | None => [] end)
                                    ++ (match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end)
                                    ++ gz_strm_blks (gz_strm g))).
      { unfold gz_blks. rewrite EIN. reflexivity. }
      pose proof HND as HND'. rewrite GBE in HND'.
      pose proof (GzCloseKitP.nodup_cons_notin _ _ HND') as NS.
      inversion HND' as [| x l0 Hx HND2]. pose proof (GzCloseKitP.nodup_cons_notin _ _ HND2) as NP.
      inversion HND2 as [| x2 l2 Hx2 HND3]. pose proof (GzCloseKitP.nodup_cons_notin _ _ HND3) as NI.
      split; [rewrite GBE; right; right; left; reflexivity|].
      split; [unfold GzStateBlkA.gz_ownedA; rewrite GBE; simpl; right; left; reflexivity|].
      split; [intros E; apply NS; rewrite E; right; left; reflexivity|].
      split; [intros E; apply NP; rewrite E; left; reflexivity|].
      intros bm sm EM E. apply NI. rewrite E, EM. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
     
    apply gzw_prefixA.
    apply (gzw_m_sizeA RNG _ ra3 (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp t03 t13 t23 (Z_to_bv 64 SHB)
             a13 a23 a33 a43 a53 a63 a73 (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63 F3 fc m p
             (gz_size g) (gz_direct g) Hp PB eq_refl RSZ HD CSZ CDI P10 FI0 GB FP0).
    -  
      intros a0' a1' SZ0. apply ExecF.evtF_done. cbv beta.
      apply (K_run_eq RNG (fun hk => gzw_tail_m g ret1 hk) (fun hk => gzw_k3 g ret1 hk) d st).
      { exact (runw_prog0 _ _ _ _ _ _ g ret1 r e' sy' SC SZ0). }
      exact (gzw_tail2A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc L RNG m st d LB LBL FK p g lo B TB
               ra3 t03 t13 t23 a0' a1' a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 fc m st d LBL (fun _ => False) RNG
               kS kp pa ma ret1 r e' sy' []
               Hp RER RFD HR1 HTB CP PIN HIH AP LkS AkS SkS IkS Lkp Akp SC POST0
               (fun a H => False_ind _ H) (fun a H => False_ind _ H) (PinnedCloseKitA.gzk_freed_inv0A d LBL)
               (fun b H => False_ind _ H) eq_refl eq_refl eq_refl eq_refl FR1 CFD CPA C120 C128 MSG GB).
    -  
      intros a0' a1' NZ DN.
      destruct (INB NZ) as (bi & bs & kbi & EIN & Lkbi & Akbi & _).
      destruct (INFACTS bi bs EIN) as (Ibi & IOi & NSi & NPi & NMi).
      apply ExecF.evtF_done. cbv beta.
      apply (K_run_eq RNG (fun hk => gzw_tail_m g ret1 hk) (fun hk => gzw_k2 g bi ret1 hk) d st).
      { exact (runw_prog_d1 _ _ _ _ _ _ g ret1 r e' sy' SC bi bs NZ DN EIN). }
      exact (gzw_tail_inA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc L RNG m st d LB LBL FK p g lo B TB
               ra3 t03 t13 t23 a0' a1' a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 fc m st d LBL (fun _ => False) RNG
               kS kp kbi bi pa ma ia ret1 r e' sy' []
               Hp RER RFD HR1 HTB CP PIN HIH AP LkS AkS SkS IkS Lkp Akp SC POST0
               (fun a H => False_ind _ H) (fun a H => False_ind _ H) (PinnedCloseKitA.gzk_freed_inv0A d LBL)
               (fun b H => False_ind _ H) eq_refl eq_refl eq_refl eq_refl FR1 CFD CPA CIA C120 C128 MSG GB
               Ibi IOi NSi NPi NMi (fun H => H) Lkbi Akbi).
    -  
      intros a1' NZ D0.
      destruct (H1 NZ) as (_ & (bi & bs & EIN & _) & _ & _ & HD0).
      destruct (HD0 D0) as (bo & os & z & ds & q & EOUT & _ & _ & EST & _).
      assert (ISC : Deflate.deflateStateCheck ds = false) by exact (proj1 (XB z ds EST)).
      destruct (INB NZ) as (bi' & bs' & kbi & EIN' & Lkbi & Akbi & BUF1).
      rewrite EIN in EIN'. injection EIN' as <- <-.
      destruct (INFACTS bi bs EIN) as (Ibi & IOi & NSi & NPi & NMi).
      destruct (BUFS BUF1) as [_ BO]. rewrite EOUT in BO.
      destruct BO as ((kbo & Lkbo & Akbo & _) & _).
      unfold GzStateA.gz_strm_okA in STRM. rewrite EST in STRM. destruct STRM as [DEF _].
       
      assert (GBE : gz_blks g = [gz_self g; gz_path_blk g; bi; bo] ++ (GzCloseKitP.msg_blks g ++ gz_def_blks ds)).
      { unfold gz_blks, GzCloseKitP.msg_blks. rewrite EIN, EOUT, EST. reflexivity. }
      pose proof HND as HNDb. rewrite GBE in HNDb.
      assert (INB2 : forall b, In b ([gz_self g; gz_path_blk g; bi; bo] ++ (GzCloseKitP.msg_blks g ++ gz_def_blks ds)) ->
                     In b (gz_blks g)) by (intros b Hb; rewrite GBE; exact Hb).
      assert (Ibo : In bo (gz_blks g)) by (apply INB2; right; right; right; left; reflexivity).
      assert (Idef : forall b, In b (gz_def_blks ds) -> In b (gz_blks g))
        by (intros b Hb; apply INB2; apply in_or_app; right; apply in_or_app; right; exact Hb).
      assert (Imsg : forall b, In b (GzCloseKitP.msg_blks g) -> In b (gz_blks g))
        by (intros b Hb; apply INB2; apply in_or_app; right; apply in_or_app; left; exact Hb).
      assert (IKB : forall b k, In b (gz_blks g) -> Lm b = Some k -> In k LBL).
      { intros b k Hb Lk. destruct (HIN b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-. exact Ik'. }
      assert (ND4 : forall x y, In x [gz_self g; gz_path_blk g; bi; bo] ->
                      In y (GzCloseKitP.msg_blks g ++ gz_def_blks ds) -> x <> y)
        by (intros x y Hx Hy; exact (nodup_app_neqW _ _ x y HNDb Hx Hy)).
      assert (NDmd : forall x y, In x (GzCloseKitP.msg_blks g) -> In y (gz_def_blks ds) -> x <> y)
        by (intros x y Hx Hy; exact (nodup_app_neqW _ _ x y (nodup_app_rW _ _ HNDb) Hx Hy)).
      assert (NSo : gz_self g <> bo)
        by exact (nodup_app_neqW [gz_self g; gz_path_blk g; bi] ([bo] ++ (GzCloseKitP.msg_blks g ++ gz_def_blks ds))
                    (gz_self g) bo HNDb (or_introl eq_refl) (or_introl eq_refl)).
      assert (NPo : gz_path_blk g <> bo)
        by exact (nodup_app_neqW [gz_self g; gz_path_blk g; bi] ([bo] ++ (GzCloseKitP.msg_blks g ++ gz_def_blks ds))
                    (gz_path_blk g) bo HNDb (or_intror (or_introl eq_refl)) (or_introl eq_refl)).
      assert (Nio : bi <> bo)
        by exact (nodup_app_neqW [gz_self g; gz_path_blk g; bi] ([bo] ++ (GzCloseKitP.msg_blks g ++ gz_def_blks ds))
                    bi bo HNDb (or_intror (or_intror (or_introl eq_refl))) (or_introl eq_refl)).
      assert (MSGBK : forall bm sm, gz_msg g = GzMsg bm sm -> In bm (GzCloseKitP.msg_blks g))
        by (intros bm sm EM; unfold GzCloseKitP.msg_blks; rewrite EM; left; reflexivity).
      pose proof (IKB bi kbi Ibi Lkbi) as Ikbi. pose proof (IKB bo kbo Ibo Lkbo) as Ikbo.
      destruct (gzw_belowA _ _ _ _ _ _ _ kbi P1 Ikbi) as (KI0 & KI1 & KI2).
      destruct (gzw_belowA _ _ _ _ _ _ _ kbo P1 Ikbo) as (KO0 & KO1 & KO2).
       
      assert (DISJ : forall b1 b2 k1 k2 a, In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 ->
                       Lm b1 = Some k1 -> Lm b2 = Some k2 ->
                       LibBlkMapA.ab3_addr k1 <= a < LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 ->
                       ~ (LibBlkMapA.ab3_addr k2 <= a < LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2)).
      { intros b1 b2 k1 k2 a H1' H2' NE Lk1 Lk2 A1 A2. apply NE.
        pose proof (A_BLKEQ L RNG _ _ m k1 k2 a P1 (gzw_inLBL LB LBL FK k1 (IKB b1 k1 H1' Lk1))
                      (gzw_inLBL LB LBL FK k2 (IKB b2 k2 H2' Lk2)) A1 A2) as E.
        subst k2. exact (HINJ b1 b2 k1 k1 H1' H2' Lk1 Lk2 eq_refl). }
      assert (IOw : forall b, In b (GzCloseKitP.msg_blks g ++ gz_def_blks ds) \/ b = bi \/ b = bo ->
                    In b (GzStateBlkA.gz_ownedA g)).
      { intros b Hb. unfold GzStateBlkA.gz_ownedA. rewrite GBE. simpl.
        destruct Hb as [Hb | [-> | ->]]; [right; right; right; exact Hb | right; left; reflexivity |
                                            right; right; left; reflexivity]. }
       
      apply ExecF.evtF_done. cbv beta.
      apply (K_run_eq RNG (fun hk => gzw_tail_m g ret1 hk) (fun hk => gzw_prog g z ds bo bi ret1 hk) d st).
      { exact (runw_prog_eq _ _ _ _ _ _ g ret1 r e' sy' SC z ds bi bs bo os NZ D0 EST ISC EIN EOUT). }
      unfold gzw_prog.
      eapply (K_seq RNG (fun hk => GzCloseM.gzc_strm_end hk (GzDef z ds)) (fun _ hk => gzw_k1 g bo bi ret1 hk) d)
        with (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g)
                    :: GzCloseKitP.msglog g ++ [ZHooksD.ZF bi; ZHooksD.ZF bo]).
      { exact (run_dendW _ _ _ _ _ [] z ds ISC). }
      { intros l. exact (runw_k1 _ _ _ _ _ l g ret1 r e' sy' SC bo bi). }
       
      assert (IDSD : GzCloseCalleeSA.ids_listedA d LBL (gz_def_blks ds)).
      { split; [exact (nodup_app_rW _ _ (nodup_app_rW _ _ HNDb)) |].
        intros b Hb. destruct (HIN b (Idef b Hb)) as (k & Lk & Ik).
        split; [exact (gzw_bmap_lookupA _ _ _ _ Lk) | exists k; exact (conj Lk Ik)]. }
      assert (NSD : forall b, In b (gz_def_blks ds) -> LibBlkMapA.bmapA (DState.d_blocks d) LBL b <> Some kS).
      { intros b Hb Lb. apply (ND4 (gz_self g) b (or_introl eq_refl) (in_or_app _ _ _ (or_intror Hb))).
        symmetry. exact (HINJ b (gz_self g) kS kS (Idef b Hb) ltac:(unfold gz_blks; left; reflexivity) Lb LkS eq_refl). }
      pose proof (K_first_pre GZCLOSE_DEPTH_SA TB DEND_DEPTH_SA 0 L RNG m m st d LB LBL FK ra
                    (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x130)) sp tp fc lo B []
                    CP HE0 HED ltac:(lia) ltac:(rewrite unsigned_lit by lia; vm_compute; reflexivity)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [] m) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegsAS m) WFX0 P10 ST0) as PREd.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
      { eapply HDEND with (LB := LB) (LBL := LBL) (lo := lo) (B := B) (pv := p + 136) (z := z) (ds := ds).
        - rewrite unsigned_lit by lia. reflexivity.
        - exact DEF.
        - exact ISC.
        - exact IDSD.
        - exists kS. split; [exact IkS|]. split; [lia|]. split; [lia | exact NSD].
        - exact PREd. }
      intros [ud d1] st1 RNG1 ms1 POST1.
      destruct POST1 as (t0i & t1i & t2i & a0i & a1i & a2i & a3i & a4i & a5i & a6i & a7i & t3i & t4i & t5i & t6i
                         & F1 & fc1 & m2 & LBL1 & E1 & CP1 & FD1 & _).
      subst ms1. cbn [snd].
      assert (RA130 : 4096 <= AddrAS.f_gzclose_w + 0x130 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
      rewrite (ret_pc_even (AddrAS.f_gzclose_w + 0x130) ltac:(lia) ltac:(vm_compute; reflexivity)).
      pose proof FD1 as FD1x. destruct FD1x as (DE1 & LK1 & LS1 & BK1).
      assert (DT1 : DState.d_t d1 = DState.d_t d) by (rewrite DE1; reflexivity).
      assert (DA1 : DState.d_alloc_n d1 = DState.d_alloc_n d) by (rewrite DE1; reflexivity).
      assert (DS1 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite DE1; reflexivity).
      assert (DC1 : DState.d_cfg d1 = DState.d_cfg d) by (rewrite DE1; reflexivity).
      set (Xd := fun a => GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) (gz_def_blks ds) a
                          \/ (p + 136 + 56 <= a < p + 136 + 64)) in *.
      assert (XdH : forall a, Xd a ->
                exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
      { intros a [(b & k & Hb & Lk & Hk) | Ha].
        - exists k. split; [exact (IKB b k (Idef b Hb) Lk) | exact Hk].
        - exists kS. split; [exact IkS | lia]. }
      assert (XdF : forall a, Xd a -> GzStateBlkA.gzfpA Lm p g a).
      { intros a [(b & k & Hb & Lk & Hk) | Ha]; [| left; lia].
        right. exists b, k. split; [exact (Idef b Hb)|]. split; [| exact (conj Lk Hk)].
        intros E. apply (ND4 (gz_self g) b (or_introl eq_refl) (in_or_app _ _ _ (or_intror Hb))). symmetry; exact E. }
      assert (XdS : forall a, Xd a -> ~ (p <= a < p + 136)).
      { intros a [(b & k & Hb & Lk & Hk) | Ha] Hpa; [| lia].
        destruct (AP b k (IOw b (or_introl (in_or_app _ _ _ (or_intror Hb)))) Lk); lia. }
      destruct (gzw_stepA TB L RNG m st d LB LBL FK ra sp tp fc lo B (fun _ => False) st d m LBL fc RNG
                  DEND_DEPTH_SA Xd st1 d1 m2 LBL1 fc1 RNG1 CP PIN POST0 (fun a H => False_ind _ H) eq_refl eq_refl
                  eq_refl HE0 HE8 HED CP1 XdH) as [INV1 FRK1].
      assert (FR2 : rw_cells psegsAS m2 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
        by (apply FRK1; [lia | cbn [cells_size csize]; lia | exact FR1]).
      pose proof (LS1 kS IkS NSD) as IkS1.
      pose proof CP1 as CP1x. destruct CP1x as ((_ & MI2 & _ & _ & AH2 & _) & _).
      assert (SC1 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 136 ->
                      rw_cells psegsAS m A cs -> rw_cells psegsAS m2 A cs)
        by (intros A cs HA1 HA2 RC; exact (gzw_cells_stepA _ _ _ _ _ _ _ _ _ _ _ _ _ m m2 _ _ _ _ kS p A cs CP1 Y1
                                              P1 IkS AkS SkS XdS HA1 HA2 RC)).
      pose proof (SC1 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CFD) as CFD2.
      pose proof (SC1 (p + 32) [C8 (Z_to_bv 64 pa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CPA) as CPA2.
      pose proof (SC1 (p + 48) [C8 (Z_to_bv 64 ia)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CIA) as CIA2.
      pose proof (SC1 (p + 56) [C8 (Z_to_bv 64 oa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) COA) as COA2.
      pose proof (SC1 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C120)
        as C1202.
      pose proof (SC1 (p + 128) [C8 (Z_to_bv 64 ma)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C128) as C1282.
      pose proof (gzw_blk_keepA _ _ _ _ _ _ _ _ m m2 kS p P1 AH2 (gzw_inLBL LB LBL FK kS IkS)
                    (gzw_inLBL LB LBL1 FK kS IkS1) AkS SkS GB) as GB2.
      pose proof (gzw_fpA _ _ _ _ _ _ _ _ p AH2 IkS1 AkS SkS ltac:(lia)) as FP2.
      assert (MSG2 : GzStateA.msg_okA m2 (LibBlkMapA.bmapA (DState.d_blocks d1) LBL1) g ma).
      { apply (gzw_msg_calleeA _ _ _ _ _ _ _ _ _ _ _ _ _ m m2 _ _ _ _ Lm _ g ma CP1 Y1 P1); [| exact MSG].
        intros bm sm km EM Lkm.
        pose proof (MSGBK bm sm EM) as Ibm.
        assert (NI : ~ In bm (gz_def_blks ds)) by (intros H; exact (NDmd bm bm Ibm H eq_refl)).
        pose proof (IKB bm km (Imsg bm Ibm) Lkm) as Ikm.
        split; [exact (BK1 bm km NI Lkm)|]. split; [exact Ikm|]. split.
        - apply (LS1 km Ikm). intros b Hb Lb. apply NI.
          rewrite (HINJ b bm km km (Idef b Hb) (Imsg bm Ibm) Lb Lkm eq_refl) in Hb. exact Hb.
        - intros a Ha [(b & k & Hb & Lk & Hk) | Ha2].
          + exact (DISJ bm b km k a (Imsg bm Ibm) (Idef b Hb) (NDmd bm b Ibm Hb) Lkm Lk Ha Hk).
          + destruct (AP bm km (IOw bm (or_introl (in_or_app _ _ _ (or_introl Ibm)))) Lkm); lia. }
       
      assert (XLOC1 : forall a, GzipRuntimePinA.region LOCPS tp a -> ~ (False \/ Xd a)).
      { intros a Ha [[] | HX]. destruct (XdH a HX) as (k & Hk & Hka).
        rewrite Y1 in Ha. exact (proj1 (gzw_blk_offA _ _ _ _ _ _ _ k a P1 Hk Hka) Ha). }
      destruct (K_next_pre GZCLOSE_DEPTH_SA TB FREE_DEPTH_SA 0 L RNG RNG1 m st d LB LBL FK ra
                  (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x14c)) sp tp fc lo B (fun a => False \/ Xd a) st1 d1 m2 LBL1 fc1
                  CP PIN INV1 XLOC1 HF0 HFD' ltac:(rewrite unsigned_lit by lia; vm_compute; reflexivity) DS1 DC1
                  ltac:(rewrite DA1; lia) ltac:(rewrite DA1; lia))
        as [PREo PIN2].
      pose proof PREo as PREox.
      destruct PREox as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & IMo & _) & _) _].
       
      apply gzw_prefixA.
      apply (gzw_m_outA RNG1 _ (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x130)) (Z_to_bv 64 (bv_unsigned sp - 32)) gp tp
               t0i t1i t2i (Z_to_bv 64 SHB) a0i a1i a2i a3i a4i a5i a6i a7i (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3i t4i t5i t6i F1 fc1 m2 p oa Hp PB eq_refl COA2 MI2 IMo GB2 FP2).
      intros a1o. apply ExecF.evtF_done. cbv beta.
      unfold gzw_k1.
      eapply (K_seq RNG1 (fun hk => ZHooksS.gh_free hk bo) (fun _ hk => gzw_k2 g bi ret1 hk) d1)
        with (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: GzCloseKitP.msglog g ++ [ZHooksD.ZF bi]).
      { reflexivity. }
      { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT1.
        exact (runw_k2 _ _ _ _ _ l g ret1 r e' sy' SC bi). }
      assert (NIo : ~ In bo (gz_def_blks ds))
        by (intros H; exact (ND4 bo bo (or_intror (or_intror (or_intror (or_introl eq_refl))))
                               (in_or_app _ _ _ (or_intror H)) eq_refl)).
      pose proof (BK1 bo kbo NIo Lkbo) as BKo1.
      assert (LKo1 : ZHooksD.blk_lookup bo (DState.d_blocks d1) <> None).
      { rewrite LK1, (GzCloseKitP.existsb_notin _ _ NIo). exact (gzw_bmap_lookupA _ _ _ _ Lkbo). }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
      { eapply HFREE with (LB := LB) (LBL := LBL1) (lo := lo) (B := B) (b := bo) (k := kbo).
        - split; [constructor; [intros Hn; inversion Hn | constructor] |].
          intros b [<- | []]. split; [exact LKo1 | exists kbo; exact (conj BKo1 (LibBlkMapA.bmapA_In _ _ _ _ BKo1))].
        - exact BKo1.
        - rewrite unsigned_lit by lia. symmetry. exact Akbo.
        - rewrite USK. rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. exact (proj1 (H_ROWS L Y13)).
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. intros HE. vm_compute in HE. discriminate HE.
        - exact PREo. }
      intros [uo d2] st2 RNG2 ms2 POST2.
      destruct POST2 as (t0o & t1o & t2o & a0o & a1o' & a2o & a3o & a4o & a5o & a6o & a7o & t3o & t4o & t5o & t6o
                         & F2 & fc2 & m3 & LBL2 & E2 & CP2 & FD2 & _).
      subst ms2. cbn [snd].
      assert (RA14c : 4096 <= AddrAS.f_gzclose_w + 0x14c < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
      rewrite (ret_pc_even (AddrAS.f_gzclose_w + 0x14c) ltac:(lia) ltac:(vm_compute; reflexivity)).
      pose proof FD2 as FD2x. destruct FD2x as (DE2 & LK2 & LS2 & BK2).
      assert (DT2 : DState.d_t d2 = DState.d_t d) by (rewrite DE2; exact DT1).
      assert (DA2 : DState.d_alloc_n d2 = DState.d_alloc_n d) by (rewrite DE2; exact DA1).
      assert (DS2 : DState.d_sched32 d2 = DState.d_sched32 d) by (rewrite DE2; exact DS1).
      assert (DC2 : DState.d_cfg d2 = DState.d_cfg d) by (rewrite DE2; exact DC1).
      set (Xo := GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d1) LBL1) [bo]) in *.
      assert (XoK : forall a, Xo a -> LibBlkMapA.ab3_addr kbo <= a < LibBlkMapA.ab3_addr kbo + LibBlkMapA.ab3_size kbo)
        by (intros a (b' & k & [<- | []] & Lk & Hk); rewrite BKo1 in Lk; injection Lk as <-; exact Hk).
      assert (XoH : forall a, Xo a ->
                exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
        by (intros a H; exists kbo; exact (conj Ikbo (XoK a H))).
      assert (XoF : forall a, Xo a -> GzStateBlkA.gzfpA Lm p g a)
        by (intros a H; right; exists bo, kbo; exact (conj Ibo (conj (fun E => NSo (eq_sym E)) (conj Lkbo (XoK a H))))).
      assert (XoS : forall a, Xo a -> ~ (p <= a < p + 136)).
      { intros a H Hpa. pose proof (XoK a H). destruct (AP bo kbo (IOw bo (or_intror (or_intror eq_refl))) Lkbo); lia. }
      assert (XH1 : forall a, False \/ Xd a ->
                exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
        by (intros a [[] | H]; exact (XdH a H)).
      destruct (gzw_stepA TB L RNG m st d LB LBL FK ra sp tp fc lo B (fun a => False \/ Xd a) st1 d1 m2 LBL1 fc1 RNG1
                  FREE_DEPTH_SA Xo st2 d2 m3 LBL2 fc2 RNG2 CP PIN INV1 XH1 DS1 DC1 DA1 HF0 HF8 HFD' CP2 XoH)
        as [INV2 FRK2].
      assert (FR3 : rw_cells psegsAS m3 (bv_unsigned sp - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
        by (apply FRK2; [lia | cbn [cells_size csize]; lia | exact FR2]).
      assert (IkS2 : In kS LBL2).
      { apply (LS2 kS IkS1). intros b [<- | []] Lb. rewrite BKo1 in Lb. injection Lb as Ek. apply NSo.
        symmetry. exact (HINJ bo (gz_self g) kbo kS Ibo ltac:(unfold gz_blks; left; reflexivity) Lkbo LkS
                           (f_equal (fun k => fst (fst k)) Ek)). }
      pose proof CP2 as CP2x. destruct CP2x as ((_ & MI3 & _ & _ & AH3 & _) & _).
      assert (SC2 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 136 ->
                      rw_cells psegsAS m2 A cs -> rw_cells psegsAS m3 A cs)
        by (intros A cs HA1 HA2 RC; exact (gzw_cells_stepA _ _ _ _ _ _ _ _ _ _ _ _ _ m2 m3 _ _ _ _ kS p A cs CP2 Y1
                                              AH2 IkS1 AkS SkS XoS HA1 HA2 RC)).
      pose proof (SC2 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CFD2) as CFD3.
      pose proof (SC2 (p + 32) [C8 (Z_to_bv 64 pa)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CPA2) as CPA3.
      pose proof (SC2 (p + 48) [C8 (Z_to_bv 64 ia)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) CIA2) as CIA3.
      pose proof (SC2 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C1202)
        as C1203.
      pose proof (SC2 (p + 128) [C8 (Z_to_bv 64 ma)] ltac:(lia) ltac:(cbn [cells_size csize]; lia) C1282) as C1283.
      pose proof (gzw_blk_keepA _ _ _ _ _ _ _ _ m2 m3 kS p AH2 AH3 (gzw_inLBL LB LBL1 FK kS IkS1)
                    (gzw_inLBL LB LBL2 FK kS IkS2) AkS SkS GB2) as GB3.
      assert (MSG3 : GzStateA.msg_okA m3 (LibBlkMapA.bmapA (DState.d_blocks d2) LBL2) g ma).
      { apply (gzw_msg_calleeA _ _ _ _ _ _ _ _ _ _ _ _ _ m2 m3 _ _ _ _ (LibBlkMapA.bmapA (DState.d_blocks d1) LBL1) _ g ma
                 CP2 Y1 AH2); [| exact MSG2].
        intros bm sm km EM Lkm.
        pose proof (MSGBK bm sm EM) as Ibm.
        assert (NI : ~ In bm (gz_def_blks ds)) by (intros H; exact (NDmd bm bm Ibm H eq_refl)).
        assert (Lkm0 : Lm bm = Some km).
        { destruct (HIN bm (Imsg bm Ibm)) as (k0 & Lk0 & _). rewrite (BK1 bm k0 NI Lk0) in Lkm. congruence. }
        assert (NEo : bm <> bo)
          by (intros E; exact (ND4 bo bm (or_intror (or_intror (or_intror (or_introl eq_refl))))
                                 (in_or_app _ _ _ (or_introl Ibm)) (eq_sym E))).
        pose proof (IKB bm km (Imsg bm Ibm) Lkm0) as Ikm.
        assert (Ikm1 : In km LBL1).
        { apply (LS1 km Ikm). intros b Hb Lb. apply NI.
          rewrite (HINJ b bm km km (Idef b Hb) (Imsg bm Ibm) Lb Lkm0 eq_refl) in Hb. exact Hb. }
        split; [exact (BK2 bm km (fun H => NEo (match H with or_introl E => eq_sym E | or_intror F => False_ind _ F end))
                         Lkm)|].
        split; [exact Ikm1|]. split.
        - apply (LS2 km Ikm1). intros b [<- | []] Lb. rewrite BKo1 in Lb. injection Lb as Ek. apply NEo.
          symmetry. exact (HINJ bo bm kbo km Ibo (Imsg bm Ibm) Lkbo Lkm0 (f_equal (fun k => fst (fst k)) Ek)).
        - intros a Ha H. exact (DISJ bm bo km kbo a (Imsg bm Ibm) Ibo NEo Lkm0 Lkbo Ha (XoK a H)). }
       
      assert (FV1 : PinnedCloseKitA.gzk_freed_invA Lm d d1 LBL LBL1 ([] ++ gz_def_blks ds)).
      { apply (PinnedCloseKitA.gzk_freed_stepA Lm d d d1 LBL LBL LBL1 [] _ (PinnedCloseKitA.gzk_freed_inv0A d LBL) FD1).
        intros b Hb. split; [intros [] |]. destruct (HIN b (Idef b Hb)) as (k & Lk & _). exists k; exact Lk. }
      assert (FV2 : PinnedCloseKitA.gzk_freed_invA Lm d d2 LBL LBL2 (([] ++ gz_def_blks ds) ++ [bo])).
      { apply (PinnedCloseKitA.gzk_freed_stepA Lm d d1 d2 LBL LBL1 LBL2 _ _ FV1 FD2).
        intros b [<- | []]. split; [exact NIo | exists kbo; exact Lkbo]. }
      assert (FdB2 : forall b, In b (([] ++ gz_def_blks ds) ++ [bo]) ->
                       In b (gz_blks g) /\ b <> gz_self g /\ b <> gz_path_blk g
                       /\ (forall bm sm, gz_msg g = GzMsg bm sm -> b <> bm)).
      { intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb | [<- | []]].
        - cbn [app] in Hb. split; [exact (Idef b Hb)|].
          split; [intros E; exact (ND4 (gz_self g) b (or_introl eq_refl) (in_or_app _ _ _ (or_intror Hb)) (eq_sym E))|].
          split; [intros E; exact (ND4 (gz_path_blk g) b (or_intror (or_introl eq_refl))
                                     (in_or_app _ _ _ (or_intror Hb)) (eq_sym E))|].
          intros bm sm EM E. exact (NDmd bm b (MSGBK bm sm EM) Hb (eq_sym E)).
        - split; [exact Ibo|]. split; [intros E; exact (NSo (eq_sym E))|]. split; [intros E; exact (NPo (eq_sym E))|].
          intros bm sm EM E. exact (ND4 bo bm (or_intror (or_intror (or_intror (or_introl eq_refl))))
                                      (in_or_app _ _ _ (or_introl (MSGBK bm sm EM))) E). }
      assert (NFi2 : ~ In bi (([] ++ gz_def_blks ds) ++ [bo])).
      { intros H. apply in_app_or in H. destruct H as [H | [E | []]].
        - cbn [app] in H. exact (ND4 bi bi (or_intror (or_intror (or_introl eq_refl))) (in_or_app _ _ _ (or_intror H))
                                   eq_refl).
        - exact (Nio (eq_sym E)). }
       
      assert (XF2 : forall a, (False \/ Xd a) \/ Xo a -> GzStateBlkA.gzfpA Lm p g a)
        by (intros a [[[] | H] | H]; [exact (XdF a H) | exact (XoF a H)]).
      assert (XH2 : forall a, (False \/ Xd a) \/ Xo a ->
                exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
        by (intros a [H | H]; [exact (XH1 a H) | exact (XoH a H)]).
       
      exact (gzw_tail_inA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc L RNG m st d LB LBL FK p g lo B TB
               (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x14c)) t0o t1o t2o a0o a1o' a2o a3o a4o a5o a6o a7o t3o t4o t5o t6o
               F2 fc2 m3 st2 d2 LBL2 (fun a => (False \/ Xd a) \/ Xo a) RNG2
               kS kp kbi bi pa ma ia ret1 r e' sy' (([] ++ gz_def_blks ds) ++ [bo])
               Hp RER RFD HR1 HTB CP PIN HIH AP LkS AkS SkS IkS Lkp Akp SC INV2 XF2 XH2 FV2 FdB2 DT2 DA2 DS2 DC2
               FR3 CFD3 CPA3 CIA3 C1203 C1283 MSG3 GB3 Ibi IOi NSi NPi NMi NFi2 Lkbi Akbi).
  Qed.

   
   
   
  Lemma gzw_fpkA : GzFpKeepSA.FPK_A AHEAPS.
  Proof. exact (GzFpKeepSA.fpk_a_of AHEAPS A_BLKEQ A_PTRND). Qed.

   
  Lemma gzfp_stateA : forall (L : N -> option ablk3) (p : Z) (g : gzst) (a : Z),
    p <= a < p + 248 -> GzStateBlkA.gzfpA L p g a.
  Proof. intros L p g a H. left. exact H. Qed.

   
   
   
  Lemma whfp_listedA : forall (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst),
    GzWriteSA.gz_whandleA gz_defrep gz_infrep m d LBL p g ->
    forall a, GzStateBlkA.gzfpA (PinnedCloseSpecA.gzc_LA d LBL) p g a ->
      exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof.
    intros m d LBL p g (_ & HR & _ & _ & HIN) a Ha. unfold PinnedCloseSpecA.gzc_LA in Ha.
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & BSELF & _).
    destruct HIN as (_ & HINB & _).
    destruct Ha as [Hs | (b & k & Hb & _ & Lk & Hk)].
    - destruct BSELF as (k0 & Lk0 & Ak0 & Sk0). destruct (HINB (gz_self g) (or_introl eq_refl)) as (k1 & Lk1 & Ik1).
      rewrite Lk0 in Lk1. injection Lk1 as <-. exists k0. split; [exact Ik1 | rewrite Ak0; lia].
    - destruct (HINB b Hb) as (k1 & Lk1 & Ik1). rewrite Lk in Lk1. injection Lk1 as <-.
      exists k. split; [exact Ik1 | exact Hk].
  Qed.

  Lemma gzw_whinv_frameA : forall (m m' : mem) (sp : Z) (L : N -> option ablk3) (p : Z) (g : gzst),
    munch [(sp - 32, sp)] m m' -> wmono psegsAS m m' -> 0 <= p -> p + 144 <= sp - 32 -> sp <= 2 ^ 64 ->
    GzCallA.gz_whinvA psegsAS m L p g -> GzCallA.gz_whinvA psegsAS m' L p g.
  Proof.
    intros m m' sp L p g MU WM HP0 HP1 HSP (W & H). split; [exact W|]. intros NZ.
    destruct (H NZ) as (b & s & k & E & Lk & RC). exists b, s, k. split; [exact E|]. split; [exact Lk|].
    apply (gzw_frame_keepA m m' sp (p + 136) _ MU WM); [lia | simpl; lia | lia | exact RC].
  Qed.

   
   
   
   
  Lemma nodup_listW : forall (l : list N), stdpp.base.NoDup l -> List.NoDup l.
  Proof.
    induction l as [| a l IH]; intros ND; [constructor|].
    pose proof (GzCloseKitP.nodup_cons_notin _ _ ND) as NA.
    inversion ND as [| a' l' Ha' ND']. constructor; [exact NA | exact (IH ND')].
  Qed.

   
  Lemma gzw_keepsA : forall (RNG : footprint) {A : Type} (m : GH -> ZIface.SM ZHooksS.zgS A) (n : Z) (d : DSA)
      (own : list N) (st : PStateA) (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state)
      (a : A) (gh' : ZHooksS.zgS) (es : list ZHooksD.zev),
    m HK0 (ZHooksS.gs0 d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') ->
    ZHooksS.gs_log gh' = rev es ->
    GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es -> Z.of_nat (GzRunS.gz_ntick es) <= n ->
    List.NoDup own -> incl own (map fst (DState.d_blocks d)) -> List.NoDup (map fst (DState.d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    0 <= DState.d_alloc_n d -> DState.d_alloc_n d + n <= 2 ^ 32 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (zlA ZHooksD.G0 m d) st Q ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (zlA ZHooksD.G0 m d) st
      (fun r s' RNG' ms' => (Q r s' RNG' ms' /\ GzZeroLiftF.gz_oldkeepF d (snd r))
                            /\ GzOwnKeepF.gz_ownkeepF own d (snd r)) ms.
  Proof.
    intros RNG A m n d own st Q ms a gh' es E EL EV EN NDO INC ND LT T0 TR H.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.implMDA_is_implMF in H |- *.
    apply (GzOwnKeepF.zliftS_ownkeep_coreF _ _ _ _ _ RNG A ZHooksD.G0 m n d own st _ ms a gh' es E EL EV EN LT T0 TR).
    exact (GzZeroLiftF.zliftS_oldkeep_coreF _ _ _ _ _ RNG A ZHooksD.G0 m n d own st Q ms a gh' es E EL EV EN NDO INC ND
             LT T0 TR H).
  Qed.

   
  Lemma gzw_seq_dA : forall (RNG : footprint) {A B : Type} (m1 : GH -> ZIface.SM ZHooksS.zgS A)
      (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B) (d : DSA) (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z)
      (l1 : list ZHooksD.zev) (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev) (st : PStateA)
      (Q1 : A * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (Q : B * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m1 HK0 (ZHooksS.gs0 d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
                               (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) ->
    (forall l, m2 a1 HK0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
               = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
                   (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (zlA ZHooksD.G0 m1 d) st Q1 ms ->
    (forall d1 s1' RNG1 ms1, Q1 (a1, d1) s1' RNG1 ms1 ->
       DState.d_alloc_n d1 = t1 -> DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_t d1 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) s1) e1 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG1 (zlA ZHooksD.G0 (m2 a1) d1) s1' Q ms1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (zlA ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
  Proof.
    intros RNG A B m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms E1 E2 H1 HC.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.implMDA_is_implMF in H1.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.implMDA_is_implMF.
    apply (GzZeroLiftF.zliftS_seq_dF _ _ _ _ _ RNG A B ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms
             E1 E2 H1).
    intros d1 s1' RNG1 ms1 HQ HA HS HC2 HT _.
    rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.implMDA_is_implMF. exact (HC d1 s1' RNG1 ms1 HQ HA HS HC2 HT).
  Qed.

   
  

   
  Section HeadInvA.
    Variables (Lh : alayout) (RNGh : footprint) (mh : mem) (sth : PStateA) (dh : DSA) (LBh LBLh : list ablk3)
              (FKh : list ablock) (ph : Z) (gh0 : gzst) (rah sph tph : word) (fch : bv 32) (loh Bh : Z)
              (s0h s1h s2h : word).
    Hypothesis CPh : call_preA GZCLOSE_DEPTH_SA GzCloseM.GZCLOSE_TICKS_S Lh RNGh mh sth dh LBh LBLh FKh rah sph tph fch loh Bh.
    Hypothesis PINh : GzipRuntimePinA.pin psegsAS LOCPS mh tph.
    Hypothesis WHh : GzWriteSA.gz_whandleA gz_defrep gz_infrep mh dh LBLh ph gh0.

    Definition XeWA (a : Z) : Prop :=
      GzStateBlkA.gzfpA (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 a
      \/ GzStateBlkA.gz_blks_fpA (PinnedCloseSpecA.gzc_LA dh LBLh) [gz_self gh0] a.
    Definition lkeepWA (d1 : DSA) (LBL1 : list ablk3) : Prop :=
      forall x e k, ZHooksD.blk_lookup x (DState.d_blocks dh) = Some e ->
        ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
        LibBlkMapA.bmapA (DState.d_blocks dh) LBLh x = Some k -> In k LBL1.
    Definition INVWA (m1 : mem) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (fc1 : bv 32) (RNG1 : footprint)
        (g1 : gzst) : Prop :=
      (forall T, 0 <= T -> DState.d_alloc_n d1 + T < 2 ^ 31 ->
         call_preA GZCLOSE_DEPTH_SA T Lh RNG1 m1 st1 d1 LBh LBL1 FKh rah sph tph fc1 loh Bh)
      /\ GzipRuntimePinA.pin psegsAS LOCPS m1 tph
      /\ call_postA GZCLOSE_DEPTH_SA sph tph Lh RNGh LBh LBLh FKh XeWA loh mh st1 d1 m1 LBL1 fc1 Bh RNG1
      /\ GzCallA.gz_bkeepA dh d1 LBLh XeWA
      /\ lkeepWA d1 LBL1
      /\ rw_cells psegsAS m1 (bv_unsigned sph - 32) [C8 s2h; C8 s1h; C8 s0h; C8 rah]
      /\ DState.d_alloc_n dh <= DState.d_alloc_n d1
      /\ GzWriteSA.gz_whandleA gz_defrep gz_infrep m1 d1 LBL1 ph g1
      /\ gz_self g1 = gz_self gh0
      /\ GzZeroLiftF.gz_oldkeepF dh d1
      /\ gz_ownkeepA (gz_blks gh0) dh d1
      /\ (forall b, In b (gz_blks g1) -> In b (gz_blks gh0) \/ DState.d_alloc_n dh <= Z.of_N b).

     
    Lemma invw_initA : forall m0,
      munch [(bv_unsigned sph - 32, bv_unsigned sph)] mh m0 -> wmono psegsAS mh m0 ->
      mem_inv psegsAS m0 -> stk psegsAS m0 loh (bv_unsigned sph) ->
      rw_cells psegsAS m0 (bv_unsigned sph - 32) [C8 s2h; C8 s1h; C8 s0h; C8 rah] ->
      INVWA m0 sth dh LBLh fch RNGh gh0.
    Proof.
      intros m0 MU WM MI0 ST0 FR0.
      pose proof CPh as CPx.
      destruct CPx as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
      destruct (gzr_sys_preA _ _ _ _ _ _ P6) as (SC0 & STa & LD).
      unfold GzCallA.GZA_PAGE in P9.
      pose proof (bv_unsigned_in_range _ sph) as SPR. unfold bv_modulus in SPR.
      pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
      pose proof HD_CLOSE as HDC.
      pose proof HB as (HTz0 & _ & _ & _ & HTz & _).
      assert (WFX : GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA LBh LBLh FKh) (bv_unsigned sph - 32) (bv_unsigned sph)
                      (fun _ => False) [(bv_unsigned sph - 32, bv_unsigned sph)])
        by (apply Forall_cons; [left; cbn [fst snd]; lia | apply Forall_nil]).
      pose proof (K_frame_post GZCLOSE_DEPTH_SA GzCloseM.GZCLOSE_TICKS_S Lh RNGh mh m0 sth dh LBh LBLh FKh rah sph tph fch
                    loh Bh (fun _ => False) [(bv_unsigned sph - 32, bv_unsigned sph)] CPh ltac:(lia) MU WM WFX MI0 ST0)
        as POST0.
      assert (RES : forall T, 0 <= T -> DState.d_alloc_n dh + T < 2 ^ 31 ->
                 call_preA GZCLOSE_DEPTH_SA T Lh RNGh m0 sth dh LBh LBLh FKh rah sph tph fch loh Bh
                 /\ GzipRuntimePinA.pin psegsAS LOCPS m0 tph).
      { intros T HT0 HT.
        exact (K_resume GZCLOSE_DEPTH_SA GzCloseM.GZCLOSE_TICKS_S T Lh RNGh RNGh mh sth dh LBh LBLh FKh rah sph tph fch
                 loh Bh (fun _ => False) sth dh m0 LBLh fch CPh PINh POST0 (fun a _ H => H) ltac:(lia) eq_refl eq_refl
                 (Z.le_refl _) HT). }
       
      assert (BELOW : forall a, GzStateBlkA.gzfpA (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 a -> 0 <= a < ATOP).
      { intros a Ha. destruct (whfp_listedA mh dh LBLh ph gh0 WHh a Ha) as (k & Ik & Hk).
        destruct (gzw_belowA Lh RNGh (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m sth) LBh LBLh FKh mh k P1 Ik) as (B0 & B1 & B2). lia. }
      assert (OUT : forall x, 0 <= x < bv_unsigned sph - 32 -> m0 (Mem.wa x) = mh (Mem.wa x)).
      { intros x Hx. apply MU. rewrite Mem.wa_unsigned by lia. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd]. split; [lia | exact I]. }
      assert (SHOUT : forall x, 0 <= x < 2 ^ 47 -> m0 (Mem.wa (shadow_of x)) = mh (Mem.wa (shadow_of x))).
      { intros x Hx. destruct (gzw_shadow_lowA x Hx) as [S0 S1]. apply OUT. unfold HIGHMEM_LO in S1. lia. }
      pose proof WHh as (MD & HR & HV & WI & HIN).
      assert (WH0 : GzWriteSA.gz_whandleA gz_defrep gz_infrep m0 dh LBLh ph gh0).
      { refine (conj MD (conj _ (conj HV (conj _ HIN)))).
        - eapply GzStateA.gzrepA_agree.
          + eapply GzStateKeepA.gz_defrep_frame_of_keepA. exact FDK.
          + eapply GzStateKeepA.gz_infrep_frame_of_keepA. exact FIK.
          + exact HR.
          + exact WM.
          + intros b _. reflexivity.
          + split.
            * intros a Ha. pose proof (BELOW a Ha) as Ba. split; [apply OUT; lia | apply SHOUT; lia].
            * intros b k Hb Lk. destruct HIN as (_ & HINB & _).
              destruct (HINB b Hb) as (k1 & Lk1 & Ik1). rewrite Lk in Lk1.
              injection Lk1 as <-.
              destruct (gzw_belowA Lh RNGh (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m sth) LBh LBLh FKh mh k P1 Ik1) as (B0 & B1 & B2).
              apply SHOUT. lia.
        - assert (PB : 0 <= ph /\ ph + 248 <= ATOP)
            by (pose proof (BELOW ph (gzfp_stateA (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 ph ltac:(lia)));
                pose proof (BELOW (ph + 247) (gzfp_stateA (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 (ph + 247) ltac:(lia)));
                lia).
          exact (gzw_whinv_frameA mh m0 (bv_unsigned sph) _ ph gh0 MU WM ltac:(lia) ltac:(lia) ltac:(lia) WI). }
      unfold INVWA.
      refine (conj (fun T HT0 HT => proj1 (RES T HT0 HT)) (conj (proj2 (RES 0 ltac:(lia) ltac:(lia))) (conj _ (conj _
               (conj _ (conj FR0 (conj (Z.le_refl _) (conj WH0 (conj eq_refl (conj _ (conj _ _))))))))))).
      - exact (K_weaken GZCLOSE_DEPTH_SA sph tph Lh RNGh LBh LBLh FKh _ _ loh mh sth dh m0 LBLh fch Bh RNGh POST0
                 (fun a H => False_ind _ H)).
      - intros x e Lx. left. exact Lx.
      - intros x e k _ _ Lk. exact (LibBlkMapA.bmapA_In _ _ _ _ Lk).
      - intros x e _ E. exact E.
      - intros x e _ E. exact E.
      - intros b Hb. left. exact Hb.
    Qed.

    

    Lemma invw_postA : forall (m1 : mem) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (fc1 : bv 32) (RNG1 : footprint)
        (g1 : gzst) (Dk : Z) (m2 : mem) (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (fc2 : bv 32) (RNG2 : footprint)
        (g2 : gzst),
      INVWA m1 st1 d1 LBL1 fc1 RNG1 g1 ->
      0 < Dk -> Dk mod 8 = 0 -> Dk + 32 <= GZCLOSE_DEPTH_SA ->
      call_postA Dk (Z_to_bv 64 (bv_unsigned sph - 32)) tph Lh RNG1 LBh LBL1 FKh
        (GzStateBlkA.gzfpA (PinnedCloseSpecA.gzc_LA d1 LBL1) ph g1) loh m1 st2 d2 m2 LBL2 fc2 Bh RNG2 ->
      GzCallA.gz_bkeepA d1 d2 LBL1 (GzStateBlkA.gzfpA (PinnedCloseSpecA.gzc_LA d1 LBL1) ph g1) ->
      GzCallA.gz_lkeepA d1 d2 LBL1 LBL2 -> GzZeroLiftF.gz_oldkeepF d1 d2 -> gz_ownkeepA (gz_blks g1) d1 d2 ->
      GzWriteSA.gz_whandleA gz_defrep gz_infrep m2 d2 LBL2 ph g2 -> gz_self g2 = gz_self g1 ->
      (forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
      DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
      DState.d_alloc_n d1 <= DState.d_alloc_n d2 -> DState.d_alloc_n d2 < 2 ^ 31 ->
      INVWA m2 st2 d2 LBL2 fc2 RNG2 g2.
    Proof.
      intros m1 st1 d1 LBL1 fc1 RNG1 g1 Dk m2 st2 d2 LBL2 fc2 RNG2 g2 INV HK0 HK8 HKD POSTk BK LK OK OWN HW2 Eself
        BREL Esc Ecf AM AL2.
      destruct INV as (P1 & PIN1 & POST1 & BK0 & LK0 & FR & AN & WH1 & ES1 & OK0 & OW0 & BR0).
      set (Xk := GzStateBlkA.gzfpA (PinnedCloseSpecA.gzc_LA d1 LBL1) ph g1) in *.
      pose proof CPh as CPhx.
      destruct CPhx as [(HAh & LRh & NDh & _) (Y1h & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDSh & _)].
      pose proof (P1 0 ltac:(lia) ltac:(lia)) as CP1.
      pose proof CP1 as CP1x.
      destruct CP1x as [(HA1 & LR1 & ND1 & _ & SPB1 & P61 & _ & _ & PG1 & _) (Y11 & _ & _ & _ & YB1 & _)].
      destruct (gzr_sys_preA _ _ _ _ _ _ P61) as (_ & ST1 & LD1).
      unfold GzCallA.GZA_PAGE in PG1.
      pose proof (bv_unsigned_in_range _ sph) as SPR. unfold bv_modulus in SPR.
      pose proof (@ATOP_lo rc) as ALO.
      pose proof HD_CLOSE as HDC.
      assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sph - 32)) = bv_unsigned sph - 32)
        by (apply PinnedCloseKitA.gzk_usk; lia).
       
      assert (XkL : forall a, Xk a ->
                exists k, In k LBL1 /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
        by (intros a Ha; exact (whfp_listedA m1 d1 LBL1 ph g1 WH1 a Ha)).
      assert (XkFR : forall a, bv_unsigned sph - 32 <= a < bv_unsigned sph -> ~ Xk a).
      { intros a Ha HX. destruct (XkL a HX) as (k & Hk & Hka).
        destruct (gzw_belowA Lh RNG1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st1) LBh LBL1 FKh m1 k HA1 Hk) as (B0 & B1 & B2). lia. }
      assert (XkSH : forall a, bv_unsigned sph - GZCLOSE_DEPTH_SA <= a < bv_unsigned sph -> ~ Xk (shadow_of a)).
      { intros a Ha HX. destruct (XkL _ HX) as (k & Hk & Hka).
        exact (proj2 (gzw_blk_offA _ _ _ _ _ _ _ k _ HA1 Hk Hka) a ltac:(lia) eq_refl). }
      assert (XkLOC : forall a, GzipRuntimePinA.region LOCPS tph a -> ~ Xk a).
      { intros a Ha HX. destruct (XkL a HX) as (k & Hk & Hka).
        rewrite Y11 in Ha. exact (proj1 (gzw_blk_offA _ _ _ _ _ _ _ k a HA1 Hk Hka) Ha). }
       
      pose proof (K_callee_post GZCLOSE_DEPTH_SA 0 Dk Lh RNG1 m1 st1 d1 LBh LBL1 FKh rah sph tph fc1 loh Bh
                    Xk Xk st2 d2 m2 LBL2 fc2 RNG2 CP1 HK0 HK8 HKD POSTk (fun a H => H) XkFR XkSH) as STEP.
       
      assert (RES : forall T, 0 <= T -> DState.d_alloc_n d2 + T < 2 ^ 31 ->
                 call_preA GZCLOSE_DEPTH_SA T Lh RNG2 m2 st2 d2 LBh LBL2 FKh rah sph tph fc2 loh Bh
                 /\ GzipRuntimePinA.pin psegsAS LOCPS m2 tph).
      { intros T HT0 HT.
        exact (K_resume GZCLOSE_DEPTH_SA 0 T Lh RNG1 RNG2 m1 st1 d1 LBh LBL1 FKh rah sph tph fc1 loh Bh Xk st2 d2 m2
                 LBL2 fc2 CP1 PIN1 STEP XkLOC ltac:(lia) Esc Ecf AM HT). }
       
      pose proof (K_trans GZCLOSE_DEPTH_SA sph tph Lh RNGh RNG1 RNG2 LBh LBLh LBL1 LBL2 FKh XeWA Xk loh Bh mh m1 m2
                    st1 st2 d1 d2 fc1 fc2 POST1 STEP) as TR.
      pose proof POST1 as POST1x.
      destruct POST1x as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LV1 & _) & _).
      assert (ATSP : ATOP <= bv_unsigned sph) by lia.
      assert (PREM : forall a, Xk a -> XeWA a \/ ~ aclientS (GzCallA.gz_blocksA LBh LBLh FKh) (bv_unsigned sph) a).
      { exact (GzPostFoldA.gz_win_premiseA AHEAPS aclientS gzw_fpkA A_FRESH A_FKAP L3 Lh Lh RNGh RNG1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m sth)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st1) dh d1 LBh LBLh LBL1 FKh mh m1 ph gh0 g1 XeWA XeWA (bv_unsigned sph) HAh HA1 LRh NDh LR1 ND1
                 LV1 BK0 IDSh ES1 BR0 (fun a H => or_introl H) (fun a H => H) ATSP). }
      pose proof (GzPostFoldA.gz_call_post_foldA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
                    sys_fpA rt_cellsS glob_shzS aclientS A_NONCL C_HEAP GZCLOSE_DEPTH_SA sph tph Lh RNGh LBh LBLh FKh
                    XeWA Xk loh mh st2 d2 m2 LBL2 fc2 Bh RNG2 TR PREM) as POST2.
       
      assert (BK2 : GzCallA.gz_bkeepA dh d2 LBLh (fun a => XeWA a \/ Xk a)).
      { intros x e E0. destruct (BK0 x e E0) as [E1 | W0].
        - destruct (BK x e E1) as [E2 | W1]; [left; exact E2 | right].
          intros k Hk Hke a Ha. destruct (LV1 k Hk) as [Hk1 | HX];
            [right; exact (W1 k Hk1 Hke a Ha) | left; exact (HX a Ha)].
        - right. intros k Hk Hke a Ha. left. exact (W0 k Hk Hke a Ha). }
      pose proof (GzPostFoldA.gz_bkeep_foldA aclientS C_HEAP dh d2 LBh LBLh FKh XeWA Xk (bv_unsigned sph) BK2 PREM)
        as BK3.
       
      assert (OLD : forall x e, ZHooksD.blk_lookup x (DState.d_blocks dh) = Some e -> Z.of_N x < DState.d_alloc_n dh).
      { intros x e E0. destruct (lookup_bmapW _ _ x e LRh E0) as (k & Bk & _).
        pose proof (GzFpKeepSA.bmapA_key _ _ _ _ Bk) as Hx. apply in_map_iff in Hx.
        destruct Hx as ([y q] & Ey & Hy). cbn [fst] in Ey. subst y. pose proof IDSh as (HL & _).
        rewrite Forall_forall in HL. exact (HL _ Hy). }
       
      assert (NDP1 : List.NoDup (map (fun k0 : ablk3 => fst (fst k0)) LBL1)).
      { pose proof (A_PTRND _ _ _ _ _ _ _ HA1) as NDA. rewrite map_app in NDA. exact (List.NoDup_app_remove_l _ _ NDA). }
      assert (LK2 : lkeepWA d2 LBL2).
      { intros x e k E0 E2 Lx.
        pose proof (OK x e ltac:(pose proof (OLD x e E0); lia) E2) as E1.
        pose proof (LK0 x e k E0 E1 Lx) as Ik1.
        destruct (bmapA_lookup_eqA _ _ x k LRh Lx) as (e0 & E0' & Pe0).
        assert (Pe : fst e = fst (fst k)) by congruence.
        pose proof (bmapA_keepA _ _ x e k LR1 NDP1 E1 Pe Ik1) as Lx1.
        exact (LK x e k E1 E2 Lx1). }
       
      assert (FR2 : rw_cells psegsAS m2 (bv_unsigned sph - 32) [C8 s2h; C8 s1h; C8 s0h; C8 rah]).
      { apply (K_frame_back Dk (Z_to_bv 64 (bv_unsigned sph - 32)) tph Lh RNG1 RNG2 LBh LBL1 LBL2 FKh Xk loh Bh m1 m2 st2
                 d2 fc2 (bv_unsigned sph - 32) [C8 s2h; C8 s1h; C8 s0h; C8 rah] POSTk Y11);
          [rewrite USK; lia | rewrite USK; lia | cbn [cells_size csize]; lia | | exact FR].
        intros a Ha. cbn [cells_size csize] in Ha. apply XkFR. lia. }
      unfold INVWA.
      refine (conj (fun T HT0 HT => proj1 (RES T HT0 HT)) (conj (proj2 (RES 0 ltac:(lia) ltac:(lia))) (conj POST2
               (conj BK3 (conj LK2 (conj FR2 (conj _ (conj HW2 (conj _
               (conj _ (conj _ _))))))))))).
      - lia.
      - congruence.
      - intros x e Hx E2. apply OK0; [exact Hx |]. apply OK; [lia | exact E2].
      - intros x e NI E0. pose proof (OW0 x e NI E0) as E1. pose proof (OLD x e E0) as Xold.
        apply OWN; [| exact E1]. intros Hx1. destruct (BR0 x Hx1) as [Hg | Hf]; [exact (NI Hg) | lia].
      - intros b Hb. destruct (BREL b Hb) as [H1 | H1]; [exact (BR0 b H1) | right; lia].
    Qed.

    

    Lemma gzw_baseA : forall (m1 : mem) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (fc1 : bv 32) (RNG1 : footprint)
        (g1 : gzst) (gp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ret1 : Z)
        (ra3 t03 t13 t23 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 : word) (F3 : bvmap 5 word)
        (Q : Z * DSA -> PStateA -> footprint -> machine_state -> Prop),
      INVWA m1 st1 d1 LBL1 fc1 RNG1 g1 -> 0 < ph -> - 2 ^ 31 <= ret1 < 2 ^ 31 ->
      DState.d_alloc_n d1 + Tg < 2 ^ 31 ->
      (forall res st' RNG' ms',
         postA rah sph gp tph s0h s1h s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 Lh RNG1 LBh LBL1 FKh loh m1
           (PinnedCloseSpecA.gzc_LA d1 LBL1) ph g1 Bh res st' RNG' ms' -> Q res st' RNG' ms') ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG1 (zlA ZHooksD.G0 (fun hk => gzw_tail_m g1 ret1 hk) d1) st1 Q
        (MS (mkR ra3 (Z_to_bv 64 (bv_unsigned sph - 32)) gp tph t03 t13 t23 (Z_to_bv 64 ph) (Z_to_bv 64 SHB)
                 (Z_to_bv 64 (ph + 40)) a13 a23 a33 a43 a53 a63 a73 (Z_to_bv 64 ret1) s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t33 t43 t53 t63)
            F3 (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x104)) fc1 None m1 (seg_rom psegsAS)).
    Proof.
      intros m1 st1 d1 LBL1 fc1 RNG1 g1 gp s3 s4 s5 s6 s7 s8 s9 s10 s11 ret1
        ra3 t03 t13 t23 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 Q INV Hp HR1 AT JOIN.
      pose proof HB as (_ & _ & _ & HTg0 & _).
      destruct INV as (P1 & PIN1 & _ & _ & _ & FR & _ & WH1 & _).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
      { exact (gzw_tail1A rah sph gp tph s0h s1h s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 fc1 Lh RNG1 m1 st1 d1 LBh LBL1 FKh ph g1
                 loh Bh Tg ret1 ra3 t03 t13 t23 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 Hp HR1 (Z.le_refl Tg)
                 (P1 Tg HTg0 AT) PIN1 WH1 FR). }
      exact JOIN.
    Qed.

    

    Lemma invw_joinA : forall (m1 : mem) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (fc1 : bv 32) (RNG1 : footprint)
        (g1 : gzst) (gp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (res : Z * DSA) (st' : PStateA) (RNG' : footprint)
        (ms' : machine_state),
      INVWA m1 st1 d1 LBL1 fc1 RNG1 g1 ->
      postA rah sph gp tph s0h s1h s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 Lh RNG1 LBh LBL1 FKh loh m1
        (PinnedCloseSpecA.gzc_LA d1 LBL1) ph g1 Bh res st' RNG' ms' ->
      postA rah sph gp tph s0h s1h s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 Lh RNGh LBh LBLh FKh loh mh
        (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 Bh res st' RNG' ms'.
    Proof.
      intros m1 st1 d1 LBL1 fc1 RNG1 g1 gp s3 s4 s5 s6 s7 s8 s9 s10 s11 [r d'] st' RNG' ms' INV POST.
      destruct INV as (P1 & PIN1 & POST1 & BK0 & LK0 & FR & AN & WH1 & ES1 & OK0 & OW0 & BR0).
      pose proof POST1 as POST1x.
      destruct POST1x as ((_ & _ & _ & _ & HA1 & LR1 & _ & _ & _ & _ & LV1 & _) & _ & ND1 & _).
      pose proof CPh as CPhx.
      destruct CPhx as [(HAh & LRh & NDh & _ & _ & P6h & _ & _ & PGh & _)
                        (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDSh & _)].
      destruct (gzr_sys_preA _ _ _ _ _ _ P6h) as (_ & _ & LDh).
      unfold GzCallA.GZA_PAGE in PGh.
      pose proof HD_CLOSE as HDC.
      assert (ATSP : ATOP <= bv_unsigned sph) by lia.
      assert (NDP1 : List.NoDup (map (fun k0 : ablk3 => fst (fst k0)) LBL1)).
      { pose proof (A_PTRND _ _ _ _ _ _ _ HA1) as NDA. rewrite map_app in NDA. exact (List.NoDup_app_remove_l _ _ NDA). }
       
      assert (OLD : forall x e, ZHooksD.blk_lookup x (DState.d_blocks dh) = Some e -> Z.of_N x < DState.d_alloc_n dh).
      { intros x e E0. destruct (lookup_bmapW _ _ x e LRh E0) as (k & Bk & _).
        pose proof (GzFpKeepSA.bmapA_key _ _ _ _ Bk) as Hx. apply in_map_iff in Hx.
        destruct Hx as ([y q] & Ey & Hy). cbn [fst] in Ey. subst y. pose proof IDSh as (HL & _).
        rewrite Forall_forall in HL. exact (HL _ Hy). }
       
      pose proof WHh as (_ & HR & _).
      destruct HR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & BSELF & _).
      destruct BSELF as (kS & LkS & _ & _).
      pose proof WH1 as (_ & HR1 & _).
      destruct HR1 as (pb & mb & ib & ob & nxb & stb & jkb & hwb & efb & rsb & fnb & nib & nob & aob & pdb1 & pdb2 & zrb1
                       & zrb2 & BSELF1 & _).
      destruct BSELF1 as (kS1 & LkS1 & _ & _). rewrite ES1 in LkS1.
      destruct (bmapA_lookup_eqA _ _ _ _ LRh LkS) as (e0 & E0 & Pe0).
      destruct (bmapA_lookup_eqA _ _ _ _ LR1 LkS1) as (e1 & E1 & _).
      assert (Ee : e1 = e0) by (pose proof (OK0 _ _ (OLD _ _ E0) E1); congruence).
      subst e1.
      pose proof (LK0 _ _ _ E0 E1 LkS) as IkS1.
      assert (LS1 : LibBlkMapA.bmapA (DState.d_blocks d1) LBL1 (gz_self gh0) = Some kS)
        by exact (bmapA_keepA _ _ _ _ _ LR1 NDP1 E1 Pe0 IkS1).
      unfold PinnedCloseSpecA.gzclose_post_sA in POST |- *. cbv beta iota in POST |- *.
      destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m' & LBL' & EMS &
                        CPb & LCb).
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m', LBL'.
      split; [exact EMS |]. split.
      -  
        set (Yb := fun a => GzStateBlkA.gzfpA (PinnedCloseSpecA.gzc_LA d1 LBL1) ph g1 a
                     \/ GzStateBlkA.gz_blks_fpA (PinnedCloseSpecA.gzc_LA d1 LBL1) [gz_self g1] a).
        pose proof (K_trans GZCLOSE_DEPTH_SA sph tph Lh RNGh RNG1 RNG' LBh LBLh LBL1 LBL' FKh XeWA Yb loh Bh mh m1 m'
                      st1 st' d1 d' fc1 fc' POST1 CPb) as TR.
        assert (PREM : forall a, Yb a -> XeWA a \/ ~ aclientS (GzCallA.gz_blocksA LBh LBLh FKh) (bv_unsigned sph) a).
        { intros a [Ha | (b & k & [<- | []] & Lk & Hk)].
          - exact (GzPostFoldA.gz_win_premiseA AHEAPS aclientS gzw_fpkA A_FRESH A_FKAP L3 Lh Lh RNGh RNG1
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m sth)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st1) dh d1 LBh LBLh LBL1 FKh mh m1 ph gh0 g1
                     XeWA XeWA (bv_unsigned sph) HAh HA1 LRh NDh LR1 ND1 LV1 BK0 IDSh ES1 BR0 (fun a H => or_introl H)
                     (fun a H => H) ATSP a Ha).
          - left. right. unfold PinnedCloseSpecA.gzc_LA in Lk. rewrite ES1, LS1 in Lk. injection Lk as Ek. subst k.
            exists (gz_self gh0), kS. split; [left; reflexivity |]. split; [exact LkS | exact Hk]. }
        exact (GzPostFoldA.gz_call_post_foldA psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
                 sys_fpA rt_cellsS glob_shzS aclientS A_NONCL C_HEAP GZCLOSE_DEPTH_SA sph tph Lh RNGh LBh LBLh FKh
                 XeWA Yb loh mh st' d' m' LBL' fc' Bh RNG' TR PREM).
      -  
        intros k Hk.
        destruct (GzFpKeepSA.bmapA_named _ _ k LRh NDh Hk) as (x & Lx).
        destruct (in_dec N.eq_dec x (gz_blks gh0)) as [Xg | Xn].
        { right. exists x. split; [exact Xg | exact Lx]. }
        destruct (bmapA_lookup_eqA _ _ _ _ LRh Lx) as (e & E0x & Pe).
        pose proof (OW0 x e Xn E0x) as E1x.
        pose proof (LK0 x e k E0x E1x Lx) as Ik1.
        pose proof (bmapA_keepA _ _ _ _ _ LR1 NDP1 E1x Pe Ik1) as Lx1.
        destruct (LCb k Ik1) as [IkL | (b & Hb & Lb)]; [left; exact IkL |].
        exfalso. unfold PinnedCloseSpecA.gzc_LA in Lb.
        pose proof (GzFpKeepSA.bmapA_inj _ _ _ _ _ LR1 ND1 NDP1 Lb Lx1) as Ebx. subst b.
        destruct (BR0 x Hb) as [Hg | Hf]; [exact (Xn Hg) |]. pose proof (OLD x e E0x). lia.
    Qed.

    

    Lemma gzw_cretA : forall (m2 : mem) (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (fc2 : bv 32) (RNG2 : footprint)
        (g2 : gzst) (c ret0 rac : Z) (gp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
        (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F2 : bvmap 5 word),
      INVWA m2 st2 d2 LBL2 fc2 RNG2 g2 -> 0 < ph -> (c = 0 \/ c = -1) -> - 2 ^ 31 <= ret0 < 2 ^ 31 ->
      (rac = AddrAS.f_gzclose_w + 0x8c \/ rac = AddrAS.f_gzclose_w + 0xd0) ->
      DState.d_alloc_n d2 + Tg < 2 ^ 31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG2 (zlA ZHooksD.G0 (fun hk => gzw_tail_m g2 (if c =? -1 then gz_err g2 else ret0) hk) d2) st2
        (postA rah sph gp tph s0h s1h s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 Lh RNGh LBh LBLh FKh loh mh
           (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 Bh)
        (MS (mkR (Z_to_bv 64 rac) (Z_to_bv 64 (bv_unsigned sph - 32)) gp tph t0 t1 t2 (Z_to_bv 64 ph) (Z_to_bv 64 SHB)
                 (Z_to_bv 64 c) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 ret0) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F2 (Z_to_bv 64 rac) fc2 None m2 (seg_rom psegsAS)).
    Proof.
      intros m2 st2 d2 LBL2 fc2 RNG2 g2 c ret0 rac gp s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
        t3 t4 t5 t6 F2 INV Hp RC R0R RAC AT.
      pose proof HB as (_ & _ & _ & HTg0 & _).
      pose proof (@ATOP_hi rc) as AHI.
      pose proof INV as (P1 & _ & _ & _ & _ & _ & _ & WH1 & _).
      pose proof (P1 0 ltac:(lia) ltac:(lia)) as CP2.
      destruct CP2 as [(HA2 & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _ & _ & _ & _ & FP02 & _) _].
      pose proof FP02 as (_ & _ & FI2 & _).
      pose proof WH1 as (_ & HREP & _ & _ & HIH).
      destruct (gzw_rfieldsA _ _ _ _ _ _ HREP)
        as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & C120 & C128 & RS & BS & RG & AP & BF & GB).
      destruct BS as (kS & LkS & AkS & SkS).
      destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RER & _).
      unfold gz_s32 in RER.
      pose proof HIH as (_ & HIN & _).
      assert (IkS : In kS LBL2).
      { destruct (HIN (gz_self g2) ltac:(unfold gz_blks; left; reflexivity)) as (k & Lk & Ik).
        rewrite LkS in Lk. injection Lk as <-. exact Ik. }
      destruct (gzw_belowA _ _ _ _ _ _ _ kS HA2 IkS) as (BS0 & BS1 & BS2).
      pose proof (gzw_fpA _ _ _ _ _ _ _ _ ph HA2 IkS AkS SkS ltac:(lia)) as FP2.
      assert (PB : ph + 248 <= 2 ^ 64) by (clear - BS2 AkS SkS AHI; lia).
      assert (JOIN : forall res st' RNG' ms',
                postA rah sph gp tph s0h s1h s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 Lh RNG2 LBh LBL2 FKh loh m2
                  (PinnedCloseSpecA.gzc_LA d2 LBL2) ph g2 Bh res st' RNG' ms' ->
                postA rah sph gp tph s0h s1h s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 Lh RNGh LBh LBLh FKh loh mh
                  (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 Bh res st' RNG' ms')
        by (intros res st' RNG' ms' H;
            exact (invw_joinA m2 st2 d2 LBL2 fc2 RNG2 g2 gp s3 s4 s5 s6 s7 s8 s9 s10 s11 res st' RNG' ms' INV H)).
      apply gzw_prefixA.
      destruct RAC as [-> | ->].
      - eapply gzw_m_cret0A with (c := c); [destruct RC as [-> | ->]; lia | exact FI2 | |].
        + intros a1' Ec. subst c.
          eapply gzw_m_cerrA with (p := ph) (err := gz_err g2);
            [exact Hp | exact PB | reflexivity | exact RER | exact C120 | exact MI2 | exact FI2 | exact GB | exact FP2 |].
          intros a1''. apply ExecF.evtF_done. cbv beta.
          exact (gzw_baseA m2 st2 d2 LBL2 fc2 RNG2 g2 gp s3 s4 s5 s6 s7 s8 s9 s10 s11 (gz_err g2) _ t0 t1 t2 a1'' a2 a3 a4
                   a5 a6 a7 t3 t4 t5 t6 F2 _ INV Hp RER AT JOIN).
        + intros a1' Ec.
          eapply gzw_m_sz94A with (p := ph);
            [exact Hp | exact PB | reflexivity | exact MI2 | exact FI2 | exact GB | exact FP2 |].
          intros a1''. apply ExecF.evtF_done. cbv beta.
          replace (c =? -1) with false by (symmetry; apply Z.eqb_neq; exact Ec).
          exact (gzw_baseA m2 st2 d2 LBL2 fc2 RNG2 g2 gp s3 s4 s5 s6 s7 s8 s9 s10 s11 ret0 _ t0 t1 t2 a1'' a2 a3 a4
                   a5 a6 a7 t3 t4 t5 t6 F2 _ INV Hp R0R AT JOIN).
      - eapply gzw_m_cret1A with (c := c); [destruct RC as [-> | ->]; lia | exact FI2 | |].
        + intros a1' Ec. subst c.
          eapply gzw_m_cerrA with (p := ph) (err := gz_err g2);
            [exact Hp | exact PB | reflexivity | exact RER | exact C120 | exact MI2 | exact FI2 | exact GB | exact FP2 |].
          intros a1''. apply ExecF.evtF_done. cbv beta.
          exact (gzw_baseA m2 st2 d2 LBL2 fc2 RNG2 g2 gp s3 s4 s5 s6 s7 s8 s9 s10 s11 (gz_err g2) _ t0 t1 t2 a1'' a2 a3 a4
                   a5 a6 a7 t3 t4 t5 t6 F2 _ INV Hp RER AT JOIN).
        + intros a1' Ec.
          eapply gzw_m_sz94A with (p := ph);
            [exact Hp | exact PB | reflexivity | exact MI2 | exact FI2 | exact GB | exact FP2 |].
          intros a1''. apply ExecF.evtF_done. cbv beta.
          replace (c =? -1) with false by (symmetry; apply Z.eqb_neq; exact Ec).
          exact (gzw_baseA m2 st2 d2 LBL2 fc2 RNG2 g2 gp s3 s4 s5 s6 s7 s8 s9 s10 s11 ret0 _ t0 t1 t2 a1'' a2 a3 a4
                   a5 a6 a7 t3 t4 t5 t6 F2 _ INV Hp R0R AT JOIN).
    Qed.

    

    Lemma gzw_compA : forall (m1 : mem) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (fc1 : bv 32) (RNG1 : footprint)
        (g1 : gzst) (ret0 rac : Z) (gp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
        (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F1 : bvmap 5 word),
      INVWA m1 st1 d1 LBL1 fc1 RNG1 g1 -> 0 < ph -> - 2 ^ 31 <= ret0 < 2 ^ 31 ->
      (rac = AddrAS.f_gzclose_w + 0x8c \/ rac = AddrAS.f_gzclose_w + 0xd0) ->
      DState.d_alloc_n d1 - DState.d_alloc_n dh <= (if gz_size g1 =? 0 then 7 else 8) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG1 (zlA ZHooksD.G0 (fun hk => ZIface.sbind (compxA g1 hk) (fun x => mw_ckA ret0 x hk)) d1) st1
        (postA rah sph gp tph s0h s1h s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 Lh RNGh LBh LBLh FKh loh mh
           (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 Bh)
        (MS (mkR (Z_to_bv 64 rac) (Z_to_bv 64 (bv_unsigned sph - 32)) gp tph t0 t1 t2 (Z_to_bv 64 ph) (Z_to_bv 64 SHB)
                 (Z_to_bv 64 ph) (Z_to_bv 64 4) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 ret0) s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            F1 (Z_to_bv 64 AddrAS.f_gz_comp) fc1 None m1 (seg_rom psegsAS)).
    Proof.
      intros m1 st1 d1 LBL1 fc1 RNG1 g1 ret0 rac gp s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7
        t3 t4 t5 t6 F1 INV Hp R0R RAC SP1.
      pose proof HB as (HTz0 & HTc0 & HTb0 & HTg0 & HTzT & HTcT & HTbT & HTc7 & HTg15).
      pose proof HD_COMP as (HC0 & HC8 & HCD).
      pose proof HD_CLOSE as HDC.
      pose proof (@ATOP_hi rc) as AHI.
      pose proof INV as (P1 & PIN1 & _ & _ & _ & _ & AN & WH1 & _).
      pose proof CPh as CPhx.
      destruct CPhx as [_ (_ & _ & _ & _ & _ & _ & _ & Y8h & Y9h & _)].
      assert (AL1 : DState.d_alloc_n d1 <= DState.d_alloc_n dh + 8)
        by (revert SP1; destruct (gz_size g1 =? 0); intros; lia).
      pose proof (P1 0 ltac:(lia) ltac:(lia)) as CP1.
      pose proof CP1 as CP1x.
      destruct CP1x as [(HA1 & LR1 & ND1 & _ & _ & P61 & _ & _ & _ & MI1 & _)
                        (_ & _ & _ & _ & _ & _ & _ & Y81 & _ & _ & IDS1 & _)].
      destruct (gzr_sys_preA _ _ _ _ _ _ P61) as (SC1 & ST1 & _).
      pose proof (gzw_syswfA _ _ SC1) as SW1.
      pose proof WH1 as (_ & _ & _ & (WW1 & _) & HIN1).
      pose proof WW1 as (WK1 & _).
      pose proof WK1 as (_ & _ & WANT & _ & _ & _ & _ & _ & H0 & H1).
      assert (PB : 0 <= ph < 2 ^ 64).
      { destruct (whfp_listedA m1 d1 LBL1 ph g1 WH1 ph
                    (gzfp_stateA (PinnedCloseSpecA.gzc_LA d1 LBL1) ph g1 ph ltac:(lia))) as (k & Ik & Hk).
        destruct (gzw_belowA _ _ _ _ _ _ _ k HA1 Ik) as (B0 & B1 & B2). lia. }
      assert (RAB : 4096 <= rac < 2 ^ 47)
        by (destruct RAC as [-> | ->]; (vm_compute; split; [discriminate | reflexivity])).
      assert (RAE : bv_unsigned (Z_to_bv 64 rac) mod 2 = 0) by (destruct RAC as [-> | ->]; vm_compute; reflexivity).
       
      destruct (comp_run_atA g1 d1 WW1 SW1) as (x & gh' & es & E1 & L1 & S1 & C1 & EV & T1 & N1 & SW' & WR & RR).
      destruct gh' as [tk1 sc1 cf1 sy1 e1 l1].
      cbn [ZHooksS.gs_log ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in L1, S1, C1, T1. subst sc1 cf1.
      destruct x as [[r g2] ext']. cbn [fst snd] in WR, RR.
      destruct (SysState.sys_close sy1 e1 (gz_fd g2)) as [[rcl ecl] syl] eqn:SCL.
      destruct (tail_run_allA g2 (if r =? -1 then gz_err g2 else ret0) tk1 (DState.d_sched32 d1) (DState.d_cfg d1) sy1 e1
                  rcl ecl syl SCL (proj1 WR)) as (lg & TR).
       
      pose proof IDS1 as (LT1 & _).
      pose proof HIN1 as (NDB1x & HINB1 & _).
      pose proof (nodup_listW _ NDB1x) as NDB1.
      assert (INC1 : incl (gz_blks g1) (map fst (DState.d_blocks d1))).
      { intros b Hb. destruct (HINB1 b Hb) as (k & Lk & _).
        destruct (bmapA_lookup_eqA _ _ _ _ LR1 Lk) as (e0 & E0 & _).
        exact (GzOwnKeepF.okF_lookup_some_in b e0 _ E0). }
      assert (N8 : Z.of_nat (GzRunS.gz_ntick es) <= 8) by (revert N1; destruct (gz_size g1 =? 0); intros; lia).
      assert (NOGP : forall a, gz_next_in g1 = GpAt a -> 0 < gz_avail_in g1 -> False).
      { intros a Ea Hav.
        destruct (Z.eq_dec (gz_size g1) 0) as [SZ|NZ]; [destruct (H0 SZ) as (_ & _ & _ & A0); lia|].
        destruct (H1 NZ) as (_ & _ & [(A0 & _)|(q & Eq & _)] & _); [lia| rewrite Ea in Eq; discriminate Eq]. }
      assert (WANTA : gz_size g1 = 0 -> 2 * gz_want g1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX).
      { intros _. apply (Z.le_trans _ 8388640); [exact WANT|]. apply Z.leb_le. vm_compute. reflexivity. }
       
      eapply (gzw_seq_dA RNG1 (compxA g1) (fun x hk => mw_ckA ret0 x hk) d1 (r, g2, ext') tk1 sy1 e1 l1
                (gzw_res rcl (if r =? -1 then gz_err g2 else ret0)) tk1 syl ecl lg st1).
      { exact E1. }
      { intros l. exact (TR l). }
      { eapply (gzw_keepsA RNG1 (compxA g1) 8 d1 (gz_blks g1) st1 _ _ (r, g2, ext') _ es E1 L1 EV N8 NDB1 INC1 ND1 LT1 Y81
                 ltac:(lia)).
        destruct (Z.eq_dec (gz_size g1) 0) as [SZ|NZ].
        - rewrite SZ in SP1. cbn [Z.eqb] in SP1.
          eapply HCOMP0 with (AL := Lh) (LB := LBh) (LBL := LBL1) (FK := FKh) (lo := loh) (B := Bh) (p := ph) (flush := 4)
                             (ext := []).
          + rewrite unsigned_lit by lia. reflexivity.
          + reflexivity.
          + lia.
          + eapply GzWriteSA.gz_whandle_whandle_cA. exact WH1.
          + intros a Ea Hav. exfalso. exact (NOGP a Ea Hav).
          + intros _. reflexivity.
          + exact WANTA.
          + intros a ptr positive; exfalso; exact (NOGP a ptr positive).
          + exact PIN1.
          + exact (K_first_pre GZCLOSE_DEPTH_SA Tc GZCOMP_DEPTH_A Tc Lh RNG1 m1 m1 st1 d1 LBh LBL1 FKh rah (Z_to_bv 64 rac)
                     sph tph fc1 loh Bh [] (P1 Tc HTc0 ltac:(lia)) HC0 HCD (Z.le_refl _) RAE (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [] m1)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegsAS m1) (Forall_nil _) MI1 ST1).
        - replace (gz_size g1 =? 0) with false in SP1 by (symmetry; apply Z.eqb_neq; exact NZ).
          eapply HCOMPB with (AL := Lh) (LB := LBh) (LBL := LBL1) (FK := FKh) (lo := loh) (B := Bh) (p := ph) (flush := 4)
                             (ext := []).
          + rewrite unsigned_lit by lia. reflexivity.
          + reflexivity.
          + lia.
          + eapply GzWriteSA.gz_whandle_whandle_cA. exact WH1.
          + exact NZ.
          + intros a Ea Hav. exfalso. exact (NOGP a Ea Hav).
          + intros _. reflexivity.
          + exact WANTA.
          + intros a ptr positive; exfalso; exact (NOGP a ptr positive).
          + exact PIN1.
          + exact (K_first_pre GZCLOSE_DEPTH_SA Tb GZCOMP_DEPTH_A Tb Lh RNG1 m1 m1 st1 d1 LBh LBL1 FKh rah (Z_to_bv 64 rac)
                     sph tph fc1 loh Bh [] (P1 Tb HTb0 ltac:(lia)) HC0 HCD (Z.le_refl _) RAE (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [] m1)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegsAS m1) (Forall_nil _) MI1 ST1). }
       
      intros d2 st2 RNG2 ms2 HQ1 Ean Esc Ecf _.
      destruct HQ1 as ((POST & OKk) & OWk).
      unfold GzWriteSA.gz_c_post_cA, GzWriteSA.gz_w_postA in POST. cbv beta iota in POST.
      destruct POST as (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & F2 & fc2 & m2 &
                        LBL2 & EMS & CPk & BKk & LKk & (HWC2 & BUFK & HSTR & AVL & NXT & INBK)).
      subst ms2.
      rewrite (ret_pc_even rac ltac:(lia) ltac:(destruct RAC as [-> | ->]; vm_compute; reflexivity)).
      pose proof (HSTR WH1) as HW2.
      pose proof WR as (WW2 & PK2 & ES2 & EE2).
      assert (TE : tk1 = DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite T1. unfold GzRunFacts.gz_tick_end. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; lia. }
      assert (AM : DState.d_alloc_n d1 <= DState.d_alloc_n d2) by lia.
      assert (BREL : forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b).
      { intros b Hb. apply (Permutation.Permutation_in _ PK2) in Hb.
        exact (kept_freshA es (DState.d_alloc_n d1) (gz_blks g1) b Y81 ltac:(lia) EV Hb). }
       
      assert (ALT : DState.d_alloc_n d2 + Tg < 2 ^ 31) by (revert SP1 N1; destruct (gz_size g1 =? 0); intros; lia).
      assert (AL2 : DState.d_alloc_n d2 < 2 ^ 31) by lia.
      pose proof (invw_postA m1 st1 d1 LBL1 fc1 RNG1 g1 GZCOMP_DEPTH_A m2 st2 d2 LBL2 fc2 RNG2 g2 INV HC0 HC8 HCD CPk BKk
                    LKk OKk OWk HW2 ES2 BREL Esc Ecf AM AL2) as INV2.
      exact (gzw_cretA m2 st2 d2 LBL2 fc2 RNG2 g2 r ret0 rac gp s3 s4 s5 s6 s7 s8 s9 s10 s11 t0a t1a t2a a1a a2a a3a a4a
               a5a a6a a7a t3a t4a t5a t6a F2 INV2 Hp RR R0R RAC ALT).
    Qed.

    

    Lemma gzw_zeroA : forall (m0 : mem) (gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
        (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F1 : bvmap 5 word),
      INVWA m0 sth dh LBLh fch RNGh gh0 -> 0 < ph -> 0 < gz_skip gh0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNGh (zlA ZHooksD.G0 (fun hk => ZIface.sbind (zeromA gh0 hk) (fun rz => mw_zkA rz hk)) dh) sth
        (postA rah sph gp tph s0h s1h s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 Lh RNGh LBh LBLh FKh loh mh
           (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 Bh)
        (MS (mkR (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x74)) (Z_to_bv 64 (bv_unsigned sph - 32)) gp tph t0 t1 t2
                 (Z_to_bv 64 ph) (Z_to_bv 64 SHB) (Z_to_bv 64 ph) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            F1 (Z_to_bv 64 AddrAS.f_gz_zero) fch None m0 (seg_rom psegsAS)).
    Proof.
      intros m0 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F1 INV Hp SKP.
      pose proof HB as (HTz0 & HTc0 & HTb0 & HTg0 & HTzT & HTcT & HTbT & HTc7 & HTg15).
      pose proof HD_ZERO as (HZ0 & HZ8 & HZD).
      pose proof HD_CLOSE as HDC.
      pose proof (@ATOP_hi rc) as AHI.
      pose proof INV as (P1 & PIN1 & _ & _ & _ & _ & AN & WH0 & _).
      pose proof CPh as CPhx.
      destruct CPhx as [_ (_ & _ & _ & _ & _ & _ & _ & Y8h & Y9h & _)].
      pose proof (P1 0 ltac:(lia) ltac:(lia)) as CP0.
      pose proof CP0 as CP0x.
      destruct CP0x as [(HA0 & LR0 & ND0 & _ & _ & P60 & _ & _ & _ & MI0 & _)
                        (_ & _ & _ & _ & _ & _ & _ & Y80 & _ & _ & IDS0 & _)].
      destruct (gzr_sys_preA _ _ _ _ _ _ P60) as (SC0 & ST0 & _).
      pose proof (gzw_syswfA _ _ SC0) as SW0.
      pose proof WH0 as (_ & _ & _ & (WW0 & _) & HIN0).
      pose proof WW0 as (WK0 & _).
      pose proof WK0 as (_ & _ & WANT & _ & _ & _ & _ & _ & _ & _).
      assert (PB : 0 <= ph < 2 ^ 64).
      { destruct (whfp_listedA m0 dh LBLh ph gh0 WH0 ph
                    (gzfp_stateA (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 ph ltac:(lia))) as (k & Ik & Hk).
        destruct (gzw_belowA _ _ _ _ _ _ _ k HA0 Ik) as (B0 & B1 & B2). lia. }
       
      destruct (zero_fine_rA gh0 WW0 SKP (ZHooksS.gs0 dh) SW0)
        as ([r g1] & gh1 & es & E1 & L1 & S1 & C1 & EV & T1 & N1 & _ & _ & SW1 & (WR & RR)).
      cbn [ZHooksS.gs_log ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in L1, S1, C1, EV, T1.
      rewrite app_nil_r in L1.
      destruct gh1 as [tk1 sc1 cf1 sy1 e1 l1].
      cbn [ZHooksS.gs_log ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys] in L1, S1, C1, T1, SW1.
      subst sc1 cf1.
      cbn [fst snd] in WR, RR, N1.
      pose proof WR as (W1 & PK1 & ES1 & EE1). cbn [snd] in W1, PK1, ES1, EE1.
      destruct (comp_x_full_rA g1 4 W1 ltac:(lia) (ZHooksS.mkGS tk1 (DState.d_sched32 dh) (DState.d_cfg dh) sy1 e1 []) SW1)
        as ([[c g2] ext] & gh2 & es2 & Ec & Lc & Sc & Cc & _ & _ & _ & _ & _ & _ & (WRc & RRc)).
      destruct gh2 as [tk2 sc2 cf2 sy2 e2 l2].
      cbn [ZHooksS.gs_log ZHooksS.gs_sched32 ZHooksS.gs_cfg] in Lc, Sc, Cc. subst sc2 cf2. rewrite app_nil_r in Lc.
      cbn [fst snd] in WRc, RRc.
      destruct (SysState.sys_close sy2 e2 (gz_fd g2)) as [[rcl ecl] syl] eqn:SCL.
      destruct (tail_run_allA g2 (if c =? -1 then gz_err g2 else (if r =? -1 then gz_err g1 else 0)) tk2
                  (DState.d_sched32 dh) (DState.d_cfg dh) sy2 e2 rcl ecl syl SCL (proj1 WRc)) as (lg & TR).
      assert (E2l : forall l, mw_zkA (r, g1) HK0 (ZHooksS.mkGS tk1 (DState.d_sched32 dh) (DState.d_cfg dh) sy1 e1 l)
                = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet
                    (gzw_res rcl (if c =? -1 then gz_err g2 else (if r =? -1 then gz_err g1 else 0)),
                     ZHooksS.mkGS tk2 (DState.d_sched32 dh) (DState.d_cfg dh) syl ecl ((lg ++ l2) ++ l))).
      { intros l.
        pose proof (GzWriteRunPf.lfr_comp_x ZHooksD.G0 g1 [] 4 _ _ _ Ec l) as Ecl.
        unfold GzRunFacts.gs_app, ZHooksS.gs_with in Ecl.
        cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log app] in Ecl.
        rewrite (mw_zk_eqA (r, g1) _ (c, g2, ext) _ Ecl).
        unfold mw_ckA, mw_tailA. cbn [fst snd].
        rewrite (TR (l2 ++ l)). rewrite app_assoc. reflexivity. }
       
      pose proof IDS0 as (LT0 & _).
      pose proof HIN0 as (NDB0x & HINB0 & _).
      pose proof (nodup_listW _ NDB0x) as NDB0.
      assert (INC0 : incl (gz_blks gh0) (map fst (DState.d_blocks dh))).
      { intros b Hb. destruct (HINB0 b Hb) as (k & Lk & _).
        destruct (bmapA_lookup_eqA _ _ _ _ LR0 Lk) as (e0 & E0 & _).
        exact (GzOwnKeepF.okF_lookup_some_in b e0 _ E0). }
      assert (N8 : Z.of_nat (GzRunS.gz_ntick es) <= 8) by (revert N1; destruct (gz_size g1 =? 0); intros; lia).
      assert (WANTA : gz_size gh0 = 0 -> 2 * gz_want gh0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX).
      { intros _. apply (Z.le_trans _ 8388640); [exact WANT|]. apply Z.leb_le. vm_compute. reflexivity. }
      assert (RA74 : 4096 <= AddrAS.f_gzclose_w + 0x74 < 2 ^ 47) by (vm_compute; split; [discriminate | reflexivity]).
      assert (RAE : bv_unsigned (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x74)) mod 2 = 0) by (vm_compute; reflexivity).
       
      eapply (gzw_seq_dA RNGh (zeromA gh0) (fun rz hk => mw_zkA rz hk) dh (r, g1) tk1 sy1 e1 l1 _ tk2 syl ecl
                (lg ++ l2) sth).
      { exact E1. }
      { intros l. exact (E2l l). }
      { eapply (gzw_keepsA RNGh (zeromA gh0) 8 dh (gz_blks gh0) sth _ _ (r, g1) _ es E1 L1 EV N8 NDB0 INC0 ND0 LT0 Y80
                 ltac:(lia)).
        eapply HZERO with (AL := Lh) (LB := LBh) (LBL := LBLh) (FK := FKh) (lo := loh) (B := Bh) (p := ph).
        - rewrite unsigned_lit by lia. reflexivity.
        - exact WH0.
        - exact SKP.
        - exact WANTA.
        - exact PIN1.
        - exact (K_first_pre GZCLOSE_DEPTH_SA Tz GZZERO_DEPTH_A Tz Lh RNGh m0 m0 sth dh LBh LBLh FKh rah
                   (Z_to_bv 64 (AddrAS.f_gzclose_w + 0x74)) sph tph fch loh Bh [] (P1 Tz HTz0 ltac:(lia)) HZ0 HZD
                   (Z.le_refl _) RAE (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [] m0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegsAS m0) (Forall_nil _) MI0 ST0). }
       
      intros d1 st1 RNG1 ms1 HQ1 Ean Esc Ecf Edt.
      destruct HQ1 as ((POST & OKk) & OWk).
      unfold GzWriteSA.gz_w_postA in POST. cbv beta iota in POST.
      destruct POST as (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & F2 & fc1 & m1 &
                        LBL1 & EMS & CPk & BKk & LKk & HW1).
      subst ms1.
      rewrite (ret_pc_even (AddrAS.f_gzclose_w + 0x74) ltac:(lia) ltac:(vm_compute; reflexivity)).
      assert (TE : tk1 = DState.d_alloc_n dh + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite T1. unfold GzRunFacts.gz_tick_end. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; lia. }
      assert (AM : DState.d_alloc_n dh <= DState.d_alloc_n d1) by lia.
      assert (BREL : forall b, In b (gz_blks g1) -> In b (gz_blks gh0) \/ DState.d_alloc_n dh <= Z.of_N b).
      { intros b Hb. apply (Permutation.Permutation_in _ PK1) in Hb.
        exact (kept_freshA es (DState.d_alloc_n dh) (gz_blks gh0) b Y80 ltac:(lia) EV Hb). }
      assert (AL1 : DState.d_alloc_n d1 < 2 ^ 31) by lia.
      pose proof (invw_postA m0 sth dh LBLh fch RNGh gh0 GZZERO_DEPTH_A m1 st1 d1 LBL1 fc1 RNG1 g1 INV HZ0 HZ8 HZD CPk BKk
                    LKk OKk OWk HW1 ES1 BREL Esc Ecf AM AL1) as INV1.
      assert (SP1 : DState.d_alloc_n d1 - DState.d_alloc_n dh <= (if gz_size g1 =? 0 then 7 else 8))
        by (revert N1; destruct (gz_size g1 =? 0); intros; lia).
       
      assert (GS1 : ZHooksS.gs0 d1 = ZHooksS.mkGS tk1 (DState.d_sched32 dh) (DState.d_cfg dh) sy1 e1 []).
      { unfold ZHooksS.gs0. rewrite Ean, Esc, Ecf, Edt. reflexivity. }
       
      pose proof INV1 as (P11 & _ & _ & _ & _ & _ & _ & _ & _).
      pose proof (P11 0 ltac:(lia) ltac:(lia)) as CP1.
      destruct CP1 as [(HA1 & _ & _ & _ & _ & _ & _ & _ & _ & MI1 & _ & _ & _ & _ & FP01 & _) _].
      pose proof FP01 as (_ & _ & FI1 & _).
      pose proof HW1 as (_ & HREP & _ & _ & HIH).
      destruct (gzw_rfieldsA _ _ _ _ _ _ HREP)
        as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & C120 & C128 & RS & BS & RG & AP & BF & GB).
      destruct BS as (kS & LkS & AkS & SkS).
      destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RER & _).
      unfold gz_s32 in RER.
      pose proof HIH as (_ & HIN & _).
      assert (IkS : In kS LBL1).
      { destruct (HIN (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (k & Lk & Ik).
        rewrite LkS in Lk. injection Lk as <-. exact Ik. }
      destruct (gzw_belowA _ _ _ _ _ _ _ kS HA1 IkS) as (BS0 & BS1 & BS2).
      pose proof (gzw_fpA _ _ _ _ _ _ _ _ ph HA1 IkS AkS SkS ltac:(lia)) as FP1.
      assert (PB2 : ph + 248 <= 2 ^ 64) by (clear - BS2 AkS SkS AHI; lia).
       
      apply gzw_prefixA.
      destruct RR as [-> | ->].
      -  
        eapply gzw_m_zretA with (r := 0); [lia | exact FI1 | intros a1' E0; exfalso; lia |].
        intros a1' _.
        eapply gzw_m_comp0A; [exact FI1 |].
        apply ExecF.evtF_done. cbv beta.
        apply (K_run_eq RNG1 (fun hk => mw_zkA (0, g1) hk)
                 (fun hk => ZIface.sbind (compxA g1 hk) (fun x => mw_ckA 0 x hk)) d1 st1).
        { cbv beta. rewrite GS1.
          rewrite (mw_zk_eqA (0, g1) _ (c, g2, ext) _ Ec). rewrite (mw_ck_formA g1 0 _ (c, g2, ext) _ Ec). reflexivity. }
        exact (gzw_compA m1 st1 d1 LBL1 fc1 RNG1 g1 0 (AddrAS.f_gzclose_w + 0x8c) gp s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t0a t1a t2a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a F2 INV1 Hp ltac:(lia) (or_introl eq_refl) SP1).
      -  
        eapply gzw_m_zretA with (r := -1); [lia | exact FI1 | | intros a1' E0; exfalso; lia].
        intros a1' _.
        eapply gzw_m_zerrA with (p := ph) (err := gz_err g1);
          [lia | exact PB2 | reflexivity | exact RER | exact C120 | exact MI1 | exact FI1 | exact GB | exact FP1 |].
        apply ExecF.evtF_done. cbv beta.
        apply (K_run_eq RNG1 (fun hk => mw_zkA (-1, g1) hk)
                 (fun hk => ZIface.sbind (compxA g1 hk) (fun x => mw_ckA (gz_err g1) x hk)) d1 st1).
        { cbv beta. rewrite GS1.
          rewrite (mw_zk_eqA (-1, g1) _ (c, g2, ext) _ Ec). rewrite (mw_ck_formA g1 (gz_err g1) _ (c, g2, ext) _ Ec).
          reflexivity. }
        exact (gzw_compA m1 st1 d1 LBL1 fc1 RNG1 g1 (gz_err g1) (AddrAS.f_gzclose_w + 0xd0) gp s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t0a t1a t2a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a F2 INV1 Hp RER (or_intror eq_refl) SP1).
    Qed.

    

    Lemma gzw_entryA : forall (gp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
        (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      a0 = Z_to_bv 64 ph -> 0 < ph ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNGh (zlA ZHooksD.G0 (fun hk => GzCloseM.gzclose_w_m hk gh0) dh) sth
        (postA rah sph gp tph s0h s1h s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 Lh RNGh LBh LBLh FKh loh mh
           (PinnedCloseSpecA.gzc_LA dh LBLh) ph gh0 Bh)
        (MS (mkR rah sph gp tph t0 t1 t2 s0h s1h a0 a1 a2 a3 a4 a5 a6 a7 s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzclose_w) fch None mh (seg_rom psegsAS)).
    Proof.
      intros gp s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F A0 Hp.
      subst a0.
      pose proof CPh as CPx.
      destruct CPx as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
      destruct (gzr_sys_preA _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
      pose proof (gzw_syswfA _ _ SC0) as SW0.
      unfold GzCallA.GZA_PAGE in P9.
      pose proof (bv_unsigned_in_range _ sph) as SPR. unfold bv_modulus in SPR.
      pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
      pose proof HD_CLOSE as HDC.
      pose proof WHh as (MW & HREP & HAVE & (WW & WC) & HIH).
      destruct (gzw_rfieldsA _ _ _ _ _ _ HREP)
        as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & C120 & C128 & RS & BS & RG & AP & BF & GB).
      destruct (gzw_wfieldsA _ _ _ _ _ _ HREP) as (CDI & CSK).
      destruct BS as (kS & LkS & AkS & SkS).
      assert (IkS : In kS LBLh).
      { destruct HIH as (_ & HIN & _). destruct (HIN (gz_self gh0) ltac:(unfold gz_blks; left; reflexivity)) as (k & Lk & Ik).
        rewrite LkS in Lk. injection Lk as <-. exact Ik. }
      destruct (gzw_belowA _ _ _ _ _ _ _ kS P1 IkS) as (BS0 & BS1 & BS2).
      pose proof (gzw_fpA _ _ _ _ _ _ _ _ ph P1 IkS AkS SkS ltac:(lia)) as FP0.
      pose proof P15 as P15x. destruct P15x as (FS0 & _ & FI0 & _).
      assert (FST : rng RNGh loh (bv_unsigned sph - loh))
        by (apply (ExecF.rng_sub RNGh loh (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top Lh - loh));
            [exact FS0 | lia | lia]).
      assert (PB : ph + 248 <= 2 ^ 64) by (clear - BS2 AkS SkS AHI; lia).
      assert (LO32 : loh + 32 <= bv_unsigned sph) by (clear - LD HDC; lia).
      assert (LOA : ATOP <= loh) by (clear - P9; lia).
      assert (SEP0 : ph + 248 <= bv_unsigned sph - 32 \/ bv_unsigned sph <= ph)
        by (left; clear - BS2 AkS SkS P9 LD HDC; lia).
      rewrite MW in CMD.
      pose proof WW as ((_ & _ & _ & _ & SKGE & _) & _).
      destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RSK & _).
      unfold gz_s64, gz_u32, gz_s32 in RSK.
      apply gzw_prefixA.
      eapply gzw_m_entryA with (lo := loh) (p := ph) (sk := gz_skip gh0);
        [reflexivity | exact Hp | exact PB | lia | exact CMD | exact CSK | exact P10 | exact ST0 | exact LO32 | exact LOA
        | exact FST | exact FI0 | exact (L6 mh P11) | exact GB | exact FP0 | exact SEP0 |].
      intros m0 a0' a1' a2' MU0 WM0 MI0 ST0' FR0.
      assert (STm0 : stk psegsAS m0 loh (bv_unsigned sph)).
      { replace (bv_unsigned sph) with (bv_unsigned sph + -32 + Z.of_nat (cells_size [C8 s2h; C8 s1h; C8 s0h; C8 rah]))
          by (cbn [cells_size csize]; lia).
        apply stk_release; [replace (bv_unsigned sph + -32) with (bv_unsigned sph - 32) by lia; exact ST0' | exact FR0 | lia]. }
      replace (bv_unsigned sph + -32) with (bv_unsigned sph - 32) in FR0 by lia.
      pose proof (invw_initA m0 MU0 WM0 MI0 STm0 FR0) as INV0.
      split.
      -  
        intros SKN. assert (SKP : 0 < gz_skip gh0) by lia.
        apply ExecF.evtF_done. cbv beta.
        destruct (zero_fine_rA gh0 WW SKP (ZHooksS.gs0 dh) SW0) as (rz & gh1 & es & Ez & _).
        apply (K_run_eq RNGh (fun hk => GzCloseM.gzclose_w_m hk gh0)
                 (fun hk => ZIface.sbind (zeromA gh0 hk) (fun rz => mw_zkA rz hk)) dh sth).
        { cbv beta. rewrite (mw_skip1_eqA gh0 _ rz gh1 SKN Ez). rewrite (mw_skip1_formA gh0 _ rz gh1 Ez). reflexivity. }
        replace (bv_unsigned sph + -32) with (bv_unsigned sph - 32) by lia.
        exact (gzw_zeroA m0 gp s2h s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV0 Hp SKP).
      -  
        intros SKZ.
        eapply gzw_m_comp0A; [exact FI0 |].
        apply ExecF.evtF_done. cbv beta.
        destruct (comp_run_atA gh0 dh WW SW0) as (x & gh' & es & Ec & _).
        apply (K_run_eq RNGh (fun hk => GzCloseM.gzclose_w_m hk gh0)
                 (fun hk => ZIface.sbind (compxA gh0 hk) (fun x => mw_ckA 0 x hk)) dh sth).
        { cbv beta. rewrite (mw_skip0_eqA gh0 _ x gh' SKZ Ec). rewrite (mw_skip0_formA gh0 _ x gh' Ec). reflexivity. }
        replace (bv_unsigned sph + -32) with (bv_unsigned sph - 32) by lia.
        exact (gzw_compA m0 sth dh LBLh fch RNGh gh0 0 (AddrAS.f_gzclose_w + 0x8c) gp s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t0 t1 t2 a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV0 Hp ltac:(lia) (or_introl eq_refl)
                 ltac:(destruct (gz_size gh0 =? 0); lia)).
    Qed.
  End HeadInvA.

   
   
   
  Theorem gzclose_w_walkA : gzclose_w_walk_goalA.
  Proof.
    unfold gzclose_w_walk_goalA, PinnedCloseSpecA.gzclose_w_spec_sA_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc L RNG m st d LB LBL FK p g lo B Ha0 Hp MW PIN PRE.
    unfold PinnedCloseSpecA.gzclose_preA, PinnedCloseSpecA.cpreA in PRE.
    destruct PRE as (CP & (HREP & _ & HWI) & HIH).
    destruct (HWI MW) as (HAVE & WHI).
    assert (WH : GzWriteSA.gz_whandleA gz_defrep gz_infrep m d LBL p g)
      by exact (conj MW (conj HREP (conj HAVE (conj WHI HIH)))).
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    unfold PinnedCloseSpecA.gzclose_w_zA.
    eapply gzw_entryA; eassumption.
  Qed.
End PinnedCloseWriteA.
