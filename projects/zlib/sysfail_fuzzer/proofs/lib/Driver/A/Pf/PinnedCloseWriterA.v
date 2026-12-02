(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedWriteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedWriteAtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedCloseSpecA.


From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzStateKeepA GzCloseFullSA GzCloseCalleeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCloseWCalleeSA GzCloseCalleeAtSA GzWriteSA PinnedWriteAtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzWDepthBindA GzFpKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRclientInstSA GzCallInstFkSA GzPostFoldInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA F_tramp_sys_close GzFreeStepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PinnedCloseWriteA GzFreeInstA GzDEndA GzErrNullAtA PinnedZeroA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCloseRInstA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.



#[local] Abbreviation DEFL_W := GzStackDepthsSA.DEFL_STACK_SA.
#[local] Abbreviation TMALLOC_W := GzStackDepthsSA.TMALLOC_STACK_SA.
#[local] Abbreviation FREE_W := GzStackDepthsSA.FREE_STACK_SA.
#[local] Abbreviation TSWRITE_W := GzWDepthBindA.TSWRITE_DEPTH_BA.
#[local] Abbreviation GZERROR_W := GzStackDepthsSA.GZERROR_STACK_SA.
#[local] Abbreviation MEMSET_W := GzStackDepthsSA.MEMSET_STACK_SA.
#[local] Abbreviation STRERR_W := GzWDepthBindA.STRERR_DEPTH_BA.
#[local] Abbreviation ERRNO_W := GzStackDepthsSA.ERRNO_STACK_SA.
#[local] Abbreviation ZDEPTH_W :=
  (GzWriteSA.GZZERO_DEPTH_A DEFL_W TMALLOC_W FREE_W TSWRITE_W GZERROR_W MEMSET_W STRERR_W ERRNO_W).
#[local] Abbreviation CDEPTH_W :=
  (GzWriteSA.GZCOMP_DEPTH_A DEFL_W TMALLOC_W FREE_W TSWRITE_W GZERROR_W MEMSET_W STRERR_W ERRNO_W).

 
Lemma gzwi_numA :
  0 < ABase.AFREE_STACK /\ ABase.AFREE_STACK mod 8 = 0 /\ (80 + ABase.AFREE_STACK) mod 8 = 0
  /\ 80 + ABase.AFREE_STACK <= ZDEPTH_W /\ 0 < ZDEPTH_W /\ ZDEPTH_W mod 8 = 0
  /\ 0 < CDEPTH_W /\ CDEPTH_W mod 8 = 0 /\ CDEPTH_W <= ZDEPTH_W /\ 16 <= ZDEPTH_W
  /\ 0 < TMALLOC_W /\ 0 < MEMSET_W /\ 2224 <= MEMSET_W
  /\ DEFL_W mod 8 = 0 /\ TMALLOC_W mod 8 = 0 /\ FREE_W mod 8 = 0 /\ TSWRITE_W mod 8 = 0
  /\ GZERROR_W mod 8 = 0 /\ MEMSET_W mod 8 = 0 /\ STRERR_W mod 8 = 0 /\ ERRNO_W mod 8 = 0
  /\ GzWriteSA.GZINIT_TICKS_A <= 15 /\ GzCloseM.GZCLOSE_TICKS_S = 15.
Proof. vm_compute. repeat split; congruence. Qed.

Section GzCloseWInstA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  Hypothesis prefix : GzipRuntimePinA.prefix_client AI.
  Variable RESV : list (Z * Z).
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable GZCLOSE_DEPTH_SA : Z.
  Variable gzc_LOCPA : Z.

   
  Hypothesis gzc_aci_rauxvA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= DASImg.RAUXV_CELL /\ DASImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis gzc_aci_schedA :
    (exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= DASImg.PAEF_BLOCK /\ DASImg.PAEF_BLOCK + 24 <= snd iv)
    /\ (exists iv, In iv (AMalloc_iface.aci AI)
          /\ fst iv <= DASImg.PAEF_EXT /\ DASImg.PAEF_EXT + 4096 <= snd iv).
  Hypothesis gzc_aci_sysA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent /\ TrampSysStmt.SYS_END AddrAS.d_fabsent <= snd iv.
  Hypothesis gzc_aci_errnoA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= GzCallInstSA.gzc_errno_addrA (Z_to_bv 64 GzCallInstSA.gzc_RATPA)
    /\ GzCallInstSA.gzc_errno_addrA (Z_to_bv 64 GzCallInstSA.gzc_RATPA) + 4 <= snd iv.
  

  Hypothesis gzc_aci_strerrA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d__ZN14__interception13real_strerrorE
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d__ZN14__interception13real_strerrorE + 8 <= snd iv.
   
  Hypothesis gzc_aheap_tp16A : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP + 16) [C4 (Z_to_bv 64 0)].
  Hypothesis gzc_glob_keepH : forall m m' : mem, GzCallInstSA.gzc_glob_shzA m ->
    (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    GzCallInstSA.gzc_glob_shzA m'.
  Hypothesis gzc_locp_imgA : 0 <= gzc_LOCPA /\ gzc_LOCPA + 48 <= ABase.AIMG_HI.
  Hypothesis gzc_locpin_xsysA :
    GzCallA.GZA_LOCPIN_XSYS GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      GzCallInstSA.gzc_RATPA gzc_LOCPA.
  Hypothesis gzc_aci_locale1A : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= bv_unsigned (Z_to_bv 64 GzCallInstSA.gzc_RATPA) - 48
    /\ bv_unsigned (Z_to_bv 64 GzCallInstSA.gzc_RATPA) - 48 + 8 <= snd iv.
  Hypothesis gzc_aci_locale2A : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= gzc_LOCPA + 40 /\ gzc_LOCPA + 40 + 8 <= snd iv.

   
  Hypothesis HD_W : ZDEPTH_W + 32 <= GZCLOSE_DEPTH_SA.

   
  Hypothesis FDK : GzStateKeepA.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzStateKeepA.GZA_INFREP_HEAP_KEEP gz_infrep.
  Hypothesis H_DEFCELLS : GzDEndA.GZA_DEFREP_CELLS gz_defrep.

   
  Hypothesis H_ROWS : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x14c] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x168] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x194] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAS.f_gzclose_w + 0x1c4] (ABase.al_U L).
  Hypothesis H_ROWE : forall L : alayout, atraces_okS L -> In [ABase.AFREE_PC; AddrAS.f_gz_error + 132] (ABase.al_U L).
  Hypothesis H_DE_ROWS : GzDEndA.GZA_DE_ROWS atraces_okS.

   
  Hypothesis HCOMP0 :
    @PinnedWriteA.gz_comp_stmtA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
      GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
      GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA
      GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS gzc_LOCPA RESV gz_defrep gz_infrep
      (GzCallInstSA.gzc_aclientA AI) DEFL_W TMALLOC_W FREE_W TSWRITE_W GZERROR_W MEMSET_W STRERR_W ERRNO_W 8.
  Hypothesis HCOMPB :
    @PinnedWriteAtA.gz_comp_bufs_stmtA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
      GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
      GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA
      GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS gzc_LOCPA RESV gz_defrep gz_infrep
      (GzCallInstSA.gzc_aclientA AI) DEFL_W TMALLOC_W FREE_W TSWRITE_W GZERROR_W MEMSET_W STRERR_W ERRNO_W 7.
  Hypothesis HINIT :
    @GzWriteSA.gz_init_stmtA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
      GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
      GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA
      GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS gzc_LOCPA RESV gz_defrep gz_infrep
      DEFL_W TMALLOC_W FREE_W GZERROR_W MEMSET_W.

   
   
   
  Theorem gzclose_w_instA :
    @PinnedCloseSpecA.gzclose_w_spec_sA_stmt rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
      GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS RESV
      gz_defrep gz_infrep gz_rhinv GZCLOSE_DEPTH_SA gzc_LOCPA.
  Proof using prefix gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA gzc_aci_errnoA gzc_aci_strerrA gzc_aheap_tp16A gzc_glob_keepH
    gzc_locp_imgA gzc_locpin_xsysA gzc_aci_locale1A gzc_aci_locale2A HD_W FDK FIK H_DEFCELLS H_ROWS H_ROWE H_DE_ROWS
    HCOMP0 HCOMPB HINIT.
    destruct gzwi_numA as (AF0 & AF8 & AD8 & AZ & Z0 & Z8 & C0 & C8 & CZ & Z16 & TM0 & MS0 & MS2224 & D8D & D8T & D8F
                           & D8W & D8G & D8M & D8S & D8E & TINIT & TCL).
     
    pose proof (@GzFreeInstA.gz_free_spec_instA rc AI RESV atraces_okS aresv_okS gzc_aci_rauxvA gzc_aci_schedA
                  gzc_aci_sysA gzc_aci_errnoA gzc_aci_strerrA gzc_aheap_tp16A gzc_glob_keepH) as HFREE.
     
    pose proof (@GzDEndA.dend_gz_spec_zSA rc AI atraces_okS aresv_okS RESV gz_defrep gzc_aci_rauxvA gzc_aci_schedA
                  gzc_aci_sysA gzc_aci_errnoA gzc_aci_strerrA gzc_aheap_tp16A gzc_glob_keepH H_DEFCELLS H_DE_ROWS
                  (80 + ABase.AFREE_STACK) (Z.le_refl _)) as HDEND.
     
    assert (HGERR : @GzCloseCalleeAtSA.gz_error_null_spec_zSA_stmt_at rc (GzCallInstSA.gzc_AHEAPA AI)
                      (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA
                      GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
                      GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
                      GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS
                      RESV (80 + ABase.AFREE_STACK) 0).
    { exact (@GzErrNullAtA.gz_error_null_spec_zSA_at0 rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
                GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
                GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA
                GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA
                GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS RESV ABase.AFREE_STACK (80 + ABase.AFREE_STACK)
                ltac:(eapply GzCallInstSA.gzc_pre_frameA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_sys_pre_lawA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_errno_cell_lawA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_aheap_below_lawA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_aheap_fp_lawA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_rt_shbase_lawA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_aheap_wrA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_rauxv_wrA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_sched_wrA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_sys_wrA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_errno_wrA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_rt_wrA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_glob_wrA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_stksh_wrA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_apres_wr_lawA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_apres_transA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_apres_monoA; eassumption)
                H_ROWE HFREE ltac:(lia) (GzCallInstSA.gzc_aclientA AI)
                ltac:(eapply GzCallInstSA.gzc_sys_pushA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_errno_pushA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_apres_clientA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_aclient_aboveA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_xsys_belowA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_aclient_heapA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_aheap_off_xsysA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_aclient_stkshA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_xsys_off_stkshA; eassumption)
                ltac:(eapply GzCallInstSA.gzc_aheap_off_shadowA; eassumption)
                ltac:(intros L L' RNG RNG' s s' LBs LBs' m m' k x H1 H2 I1 I2 Hx; destruct k as [[p A] n];
                      exact (GzFreeStepSA.gz_blk_shadow_sameA AI L RNG s LBs m L' RNG' s' LBs' m' p A n x H1 H2 I1 I2 Hx))
                AF0
                ltac:(eapply GzCallInstSA.gzc_aheap_posA; eassumption)). }
     

     
    pose proof (@PinnedZeroA.gz_zero_okA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
                  GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA
                  GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA
                  GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA
                  GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS (GzCallInstSA.gzc_aclientA AI) gzc_LOCPA RESV
                  gz_defrep gz_infrep DEFL_W TMALLOC_W FREE_W TSWRITE_W GZERROR_W MEMSET_W STRERR_W ERRNO_W 8
                  ltac:(lia)
                  ltac:(eapply GzCallInstSA.gzc_pre_frameA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_sys_pre_lawA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_sys_pushA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_errno_pushA; eassumption)
                  TM0 MS0
                  ltac:(eapply GzCallInstSA.gzc_aheap_fp_lawA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_aheap_winA; eassumption)
                  (GzPostFoldInstSA.gzc_aheap_blk_shA AI)
                  ltac:(eapply GzCallInstSA.gzc_aheap_blk_eqA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_errno_cell_lawA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_aheap_below_lawA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_aheap_wrA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_rauxv_wrA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_sched_wrA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_sys_wrA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_errno_wrA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_rt_wrA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_glob_wrA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_stksh_wrA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_apres_wr_lawA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_apres_transA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_apres_monoA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_apres_listA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_sys_nextA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_errno_nextA; eassumption)
                  ltac:(eapply GzipRuntimePinA.across_call; [eapply LocPin0InstSA.gzc_locpin0_apresA; eassumption|exact prefix])
                  (GzipRuntimePinA.outside_controls _ gzc_locpin_xsysA)
                  ltac:(eapply GzCallInstSA.gzc_errno_zapartA; eassumption)
                  ltac:(eapply GzipRuntimePinA.outside_heap; eapply GzCallInstSA.gzc_aheap_off_localeA; eassumption)
                  (GzFpKeepSA.fpk_a_of _ ltac:(eapply GzCallInstSA.gzc_aheap_blk_eqA; eassumption)
                     (GzCallInstFkSA.gzc_aheap_ptr_nodupA AI))
                  (GzRclientInstSA.gzc_aclient_freshA AI)
                  (GzCallInstFkSA.gzc_aheap_fk_apartA AI)
                  (GzRclientInstSA.gzc_apres_nonclientA AI)
                  ltac:(eapply GzCallInstSA.gzc_aclient_heapA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_apres_clientA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_aclient_aboveA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_aclient_stkshA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_xsys_off_stkshA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_xsys_belowA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_apres_stk_lawA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_rt_shbase_lawA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_aheap_frameA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_rauxv_frameA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_sched_frameA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_rt_frameA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_glob_frameA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_aheap_id_eqA; eassumption)
                  ltac:(eapply GzCallInstSA.gzc_aheap_off_shadowA; eassumption)
                  D8D D8T D8F D8W D8G D8M D8S D8E MS2224
                  HCOMP0 HINIT
                  (GzStateKeepA.gz_defrep_frame_of_keepA gz_defrep FDK)
                  (GzStateKeepA.gz_infrep_frame_of_keepA gz_infrep FIK)
                  GzPostFoldInstSA.gzc_rt_memset_instA
                  ltac:(eapply GzCallInstSA.gzc_aheap_posA; eassumption)
                  ltac:(intros m s H; exact (SysCellsP.sys_cells_wf psegsAS AddrAS.d_fabsent m s H))
                  15 ltac:(lia) ltac:(lia)) as HZERO.
    exact (@PinnedCloseWriteA.gzclose_w_walkA rc AI (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
             GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA
             GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS RESV gz_defrep gz_infrep gz_rhinv GZCLOSE_DEPTH_SA gzc_LOCPA
             ABase.AFREE_STACK (80 + ABase.AFREE_STACK) (80 + ABase.AFREE_STACK)
             DEFL_W TMALLOC_W FREE_W TSWRITE_W GZERROR_W MEMSET_W STRERR_W ERRNO_W 15 8 7 0
             ltac:(eapply GzCallInstSA.gzc_pre_frameA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aheap_below_lawA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aheap_fp_lawA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_rt_shbase_lawA; eassumption)
             FIK FDK
             ltac:(eapply GzCallInstSA.gzc_aheap_wrA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_rauxv_wrA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_sched_wrA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_sys_wrA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_errno_wrA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_rt_wrA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_glob_wrA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_stksh_wrA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_apres_wr_lawA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_locale_wrA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_sys_pushA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_errno_pushA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_sys_nextA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_errno_nextA; eassumption)
             ltac:(eapply GzipRuntimePinA.across_call; [eapply LocPin0InstSA.gzc_locpin0_apresA; eassumption|exact prefix])
             (GzipRuntimePinA.outside_controls _ gzc_locpin_xsysA)
             ltac:(eapply GzCallInstSA.gzc_errno_zapartA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_apres_transA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_apres_monoA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_apres_listA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_apres_shiftA; eassumption)
             (GzCallInstSA.gzc_aclientA AI)
             ltac:(eapply GzCallInstSA.gzc_apres_clientA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aclient_aboveA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aclient_stkshA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_xsys_off_stkshA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_xsys_belowA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aheap_off_shadowA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aclient_heapA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aheap_off_xsysA; eassumption)
             ltac:(eapply GzipRuntimePinA.outside_heap; eapply GzCallInstSA.gzc_aheap_off_localeA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aheap_blk_eqA; eassumption)
             (GzRclientInstSA.gzc_apres_nonclientA AI)
             (GzRclientInstSA.gzc_aclient_freshA AI)
             (GzCallInstFkSA.gzc_aheap_fk_apartA AI)
             (GzCallInstFkSA.gzc_aheap_ptr_nodupA AI)
             (@GzCloseRInstA.gzc_sys_postA rc AI atraces_okS aresv_okS gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA
                gzc_aci_errnoA gzc_glob_keepH)
             (fun a Ha => Ha)
             HFREE HDEND HGERR F_tramp_sys_close.tramp_sys_closeSA_spec HZERO HCOMP0 HCOMPB
             ltac:(lia)
             ltac:(split; [exact AF0 | split; [exact AF8 | lia]])
             ltac:(split; [lia | split; [exact AD8 | lia]])
             ltac:(split; [lia | split; [exact AD8 | lia]])
             ltac:(split; [exact Z0 | split; [exact Z8 | exact HD_W]])
             ltac:(split; [exact C0 | split; [exact C8 | lia]])
             ltac:(lia)
             H_ROWS).
  Qed.
End GzCloseWInstA.
