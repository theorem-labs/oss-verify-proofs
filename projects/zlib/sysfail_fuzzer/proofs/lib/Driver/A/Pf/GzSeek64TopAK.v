(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzErrorS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzSeekPS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostMonoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzSeekSA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateKeepA GzEntryKitA GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateRebuildA GzStateRewinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRewindPfA GzSk64WalkLibA GzSk64WalkStmtA GzDirectPfSAK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFreeRouteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFreeStepSA GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzSeekSAK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRewindPfAK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSeek64PfAK GzSk64ErrInlinePfA
  GzSk64W1A GzSk64W2A GzSk64W3A GzSk64W4A GzSk64W5A GzSk64W6A GzSk64W7A GzSk64W8A GzSk64W9A GzSk64W10A.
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

Section Contract.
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
  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallA.GZA_APRES_STK rc psegsAS apresS.
  Hypothesis L6 : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.
  Hypothesis FDK : GzStateKeepA.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzStateKeepA.GZA_INFREP_HEAP_KEEP gz_infrep.
  Lemma L1_64 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Proof. unfold GzCallA.GZA_SYS_PRE. intros D m s sp tp lo (H1 & H2 & H3 & _). exact (conj H1 (conj H2 H3)). Qed.
  Lemma L2_64 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Proof. unfold GzCallA.GZA_ERRNO_CELL. intros D m sp tp errv (H1 & _). exact H1. Qed.
   
  Hypothesis LSEEK : TrampSysStmtSA.tramp_sys_lseekSA_stmt.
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
  

  Variable LOCPS : Z.
  Hypothesis N_SYS : GzCallA.GZA_SYS_NEXT psegsAS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallA.GZA_ERRNO_NEXT psegsAS errno_preA errno_addrA.
  Hypothesis P_APRES : GzCallA.GZA_LOCPIN_APRES psegsAS apresS RATPA LOCPS.
  Hypothesis P_XSYS : GzCallA.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis Z_ERRNO : @GzCallA.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis A_LIST : GzCallA.GZA_APRES_LIST apresS.
  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis K_RAUXV : GzCallA.GZA_RAUXV_KEEP apresS rauxv_okA.
  Hypothesis K_SCHED : GzCallA.GZA_SCHED_KEEP apresS sched_rep.
  Hypothesis K_SYS : GzCallA.GZA_SYS_KEEP apresS sys_cellsA.
  Hypothesis K_ERRNO : GzCallA.GZA_ERRNO_KEEP psegsAS apresS errno_addrA RATPA.
  Hypothesis K_RT : GzCallA.GZA_RT_HEAP AHEAPS apresS rt_cellsS.
  Hypothesis K_GLOB : GzCallA.GZA_GLOB_KEEP apresS glob_shzS.
  Hypothesis K_STKSH : @GzCallA.GZA_STKSH_KEEP rc psegsAS apresS.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallA.GZA_APRES_MONO apresS.
  Hypothesis A_DROP : GzCallA.GZA_APRES_DROP AHEAPS apresS.
  Hypothesis A_BRIDGE : forall LBs sp (X : Z -> Prop) (m m' : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aheap_pres (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) LBs sp m m' -> apresS LBs sp X m m'.
  Hypothesis S_BLOCKS : GzCallA.GZA_SCHED_BLOCKS sched_rep.
  Hypothesis H_ROW : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; AddrAS.f_gzrewind + 472] (ABase.al_U L) /\
    In [ABase.AFREE_PC; AddrAS.f_gzseek64 + 588] (ABase.al_U L).
   
  Hypothesis A_POS : GzCallA.GZA_AHEAP_POS AHEAPS.
  

  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Hypothesis P_SYS : GzCallA.GZA_SYS_PUSH psegsAS sys_preA.
  Hypothesis P_ERRNO : GzCallA.GZA_ERRNO_PUSH errno_preA.
  Hypothesis C_APRES : GzCallA.GZA_APRES_CLIENT psegsAS apresS aclientS.
  Hypothesis A_SHIFT : GzCallA.GZA_APRES_SHIFT apresS.
  Hypothesis C_STKSH : GzCallA.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : GzCallA.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis W_LOCALE : @GzCallA.GZA_LOCALE_WR rc psegsAS AHEAPS RATPA.
  Hypothesis P_FRAME : @GzCallA.GZA_LOCPIN_FRAME rc psegsAS RATPA LOCPS.
  Hypothesis A_OFFSH : GzCallA.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis C_ABOVE : GzCallA.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis X_BELOW : @GzCallA.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_HEAP : GzCallA.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_OFFH : GzCallA.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.

  Theorem gzseek64_spec_sAK :
    @GzSeekSAK.gzseek64_spec_sAK_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA LOCPS rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep
      GzSeek64PfAK.GZSEEK64_STACK_SA.
  Proof.
    pose proof (fun L HL => proj1 (H_ROW L HL)) as ROW_REWIND.
    pose proof (fun L HL => proj2 (H_ROW L HL)) as ROW_INLINE.
    eapply GzSeek64PfAK.gzseek64_spec_sAK with (AI := AI)
      (WK_refuse_checks := GzSk64W1A.gzsk_refuse_checksA)
      (WK_epi_ref := GzSk64W1A.gzsk_epi_refA)
      (WK_checks_ok := GzSk64W2A.gzsk_checks_okA)
      (WK_plan := GzSk64W3A.gzsk_planA)
      (WK_dispatch := GzSk64W4A.gzsk_dispatchA)
      (WK_tail_write := GzSk64W5A.gzsk_tail_writeA)
      (WK_tail_read := GzSk64W6A.gzsk_tail_readA)
      (WK_back_ret := GzSk64W7A.gzsk_back_retA)
      (WK_copy_call := GzSk64W8A.gzsk_copy_callA)
      (WK_copy_ret := GzSk64W9A.gzsk_copy_retA)
      (WK_copy_end := GzSk64W10A.gzsk_copy_endA); try eassumption.
    eapply GzSk64ErrInlinePfA.gzsk_err_inlineA with (AI := AI);
      first [ eassumption | exact L1_64 | exact L2_64 ].
  Qed.
End Contract.
