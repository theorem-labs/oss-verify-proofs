(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedCloseSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU.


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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzLeafKeepAU GzCloseFullSAU GzCloseCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCloseCallee2SAU GzWriteSAU PinnedWriteAtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU GzFpKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRclientInstSAU GzCallInstFkSAU GzCallInstAhSAU GzMemsetLawAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU F_tramp_sys_close GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PinnedCloseWriteAU GzFreeInstAU DriverDeflateEndAU GzErrNullAU PinnedZeroAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCloseRInstAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.



#[local] Abbreviation DEFL_W := GzStackDepthsSA.DEFL_STACK_SA.
#[local] Abbreviation TMALLOC_W := GzStackDepthsSA.TMALLOC_STACK_SA.
#[local] Abbreviation FREE_W := GzStackDepthsSA.FREE_STACK_SA.
#[local] Abbreviation TSWRITE_W := TrampSysStmt2SAU.WRITE_DEPTH_A.
#[local] Abbreviation GZERROR_W := GzStackDepthsSA.GZERROR_STACK_SA.
#[local] Abbreviation MEMSET_W := GzStackDepthsSA.MEMSET_STACK_SA.
#[local] Abbreviation STRERR_W := StrErrorStmtSAU.STRERROR_DEPTH_AU.
#[local] Abbreviation ERRNO_W := GzStackDepthsSA.ERRNO_STACK_SA.
#[local] Abbreviation ZDEPTH_W :=
  (GzWriteSAU.GZZERO_DEPTH_AU DEFL_W TMALLOC_W FREE_W TSWRITE_W GZERROR_W MEMSET_W STRERR_W ERRNO_W).
#[local] Abbreviation CDEPTH_W :=
  (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_W TMALLOC_W FREE_W TSWRITE_W GZERROR_W MEMSET_W STRERR_W ERRNO_W).

 
Lemma gzwi_numA :
  0 < ABase.AFREE_STACK /\ ABase.AFREE_STACK mod 8 = 0 /\ (80 + ABase.AFREE_STACK) mod 8 = 0
  /\ 80 + ABase.AFREE_STACK <= ZDEPTH_W /\ 0 < ZDEPTH_W /\ ZDEPTH_W mod 8 = 0
  /\ 0 < CDEPTH_W /\ CDEPTH_W mod 8 = 0 /\ CDEPTH_W <= ZDEPTH_W /\ 16 <= ZDEPTH_W
  /\ 0 < TMALLOC_W /\ 0 < MEMSET_W /\ 2224 <= MEMSET_W
  /\ DEFL_W mod 8 = 0 /\ TMALLOC_W mod 8 = 0 /\ FREE_W mod 8 = 0 /\ TSWRITE_W mod 8 = 0
  /\ GZERROR_W mod 8 = 0 /\ MEMSET_W mod 8 = 0 /\ STRERR_W mod 8 = 0 /\ ERRNO_W mod 8 = 0
  /\ GzWriteSAU.GZINIT_TICKS_AU <= 15 /\ GzCloseM.GZCLOSE_TICKS_S = 15.
Proof. vm_compute. repeat split; congruence. Qed.

Section GzCloseWInstA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  Hypothesis prefix : GzipRuntimePinAU.prefix_client AI.
  Hypothesis free_shadow : AFreeIshzSAU.AFREE_ISHZ AI.
  Variable RESV : list (Z * Z).
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable GZCLOSE_DEPTH_SA : Z.
  Variable gzc_LOCPA : Z.

   
  Hypothesis gzc_aci_rauxvA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= DAUSImg.RAUXV_CELL /\ DAUSImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis gzc_aci_schedA :
    (exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= DAUSImg.PAEF_BLOCK /\ DAUSImg.PAEF_BLOCK + 24 <= snd iv)
    /\ (exists iv, In iv (AMalloc_iface.aci AI)
          /\ fst iv <= DAUSImg.PAEF_EXT /\ DAUSImg.PAEF_EXT + 4096 <= snd iv).
  Hypothesis gzc_aci_sysA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent /\ TrampSysStmt.SYS_END AddrAUS.d_fabsent <= snd iv.
  Hypothesis gzc_aci_errnoA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= GzCallInstSAU.gzc_errno_addrA (Z_to_bv 64 GzCallInstSAU.gzc_RATPA)
    /\ GzCallInstSAU.gzc_errno_addrA (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) + 4 <= snd iv.
  Hypothesis gzc_glob_keepH : forall m m' : mem, GzCallInstSAU.gzc_glob_shzA m ->
    (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    GzCallInstSAU.gzc_glob_shzA m'.
  Hypothesis gzc_locp_imgA : 0 <= gzc_LOCPA /\ gzc_LOCPA + 48 <= ABase.AIMG_HI.
  Hypothesis gzc_locpin_xsysA :
    GzCallAU.GZA_LOCPIN_XSYS GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
      GzCallInstSAU.gzc_RATPA gzc_LOCPA.
  Hypothesis gzc_aci_locale1A : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= bv_unsigned (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) - 48
    /\ bv_unsigned (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) - 48 + 8 <= snd iv.
  Hypothesis gzc_aci_locale2A : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= gzc_LOCPA + 40 /\ gzc_LOCPA + 40 + 8 <= snd iv.

   
  Hypothesis HD_W : ZDEPTH_W + 32 <= GZCLOSE_DEPTH_SA.

   
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
  Hypothesis H_DEFCELLS : DriverDeflateEndAU.GZA_DEFREP_CELLS gz_defrep.

   
  Hypothesis H_ROWS : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; AddrAUS.f_gzclose_w + 0x154] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAUS.f_gzclose_w + 0x170] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAUS.f_gzclose_w + 0x19c] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAUS.f_gzclose_w + 0x1cc] (ABase.al_U L).
  Hypothesis H_ROWE : forall L : alayout, atraces_okS L -> In [ABase.AFREE_PC; AddrAUS.f_gz_error + 0x90] (ABase.al_U L).
  Hypothesis H_DE_ROWS : DriverDeflateEndAU.GZA_DE_ROWS atraces_okS.

   
  Hypothesis HCOMP0 :
    @PinnedWriteAtAU.zcomp_atAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA
      GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
      GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA
      GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS gzc_LOCPA RESV gz_defrep gz_infrep
      (GzCallInstSAU.gzc_aclientA AI) CDEPTH_W 8.
  Hypothesis HCOMPB :
    @PinnedWriteAtAU.zcomp_atAU_bufs rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA
      GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
      GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA
      GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS gzc_LOCPA RESV gz_defrep gz_infrep
      (GzCallInstSAU.gzc_aclientA AI) CDEPTH_W 7.
  Hypothesis HINIT :
    @GzWriteSAU.gz_init_stmtAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA
      GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
      GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA
      GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS gzc_LOCPA RESV gz_defrep gz_infrep
      DEFL_W TMALLOC_W FREE_W GZERROR_W MEMSET_W.

   
   
   
  Theorem gzclose_w_instAU :
    @PinnedCloseSpecAU.gzclose_w_spec_sAU_stmt rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
      GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
      GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
      GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS RESV
      gz_defrep gz_infrep gz_rhinv GZCLOSE_DEPTH_SA gzc_LOCPA.
  Proof using prefix free_shadow gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA gzc_aci_errnoA gzc_glob_keepH
    gzc_locp_imgA gzc_locpin_xsysA gzc_aci_locale1A gzc_aci_locale2A HD_W FDK FIK H_DEFCELLS H_ROWS H_ROWE H_DE_ROWS
    HCOMP0 HCOMPB HINIT.
    destruct gzwi_numA as (AF0 & AF8 & AD8 & AZ & Z0 & Z8 & C0 & C8 & CZ & Z16 & TM0 & MS0 & MS2224 & D8D & D8T & D8F
                           & D8W & D8G & D8M & D8S & D8E & TINIT & TCL).
     
    pose proof (@GzFreeInstAU.gz_free_spec_instA rc AI RESV atraces_okS aresv_okS gzc_aci_rauxvA gzc_aci_schedA
                  gzc_aci_sysA gzc_aci_errnoA gzc_glob_keepH) as HFREE.
     
    pose proof (@DriverDeflateEndAU.dend_gz_spec_zSA rc AI free_shadow atraces_okS aresv_okS RESV gz_defrep gzc_aci_rauxvA gzc_aci_schedA
                  gzc_aci_sysA gzc_aci_errnoA gzc_glob_keepH H_DEFCELLS H_DE_ROWS
                  (80 + ABase.AFREE_STACK) (Z.le_refl _)) as HDEND.
     
    assert (HGERR : @GzCloseCallee2SAU.gz_error_null_at_zSAU_stmt rc (GzCallInstSAU.gzc_AHEAPA AI)
                      (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA
                      GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
                      GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
                      GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS
                      RESV (80 + ABase.AFREE_STACK) 0).
    { exact (@GzErrNullAU.gz_error_null_at_zSAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
                GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
                GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA
                GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA
                GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS RESV ABase.AFREE_STACK (80 + ABase.AFREE_STACK)
                ltac:(eapply GzCallInstSAU.gzc_pre_frameA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_sys_pre_lawA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_errno_cell_lawA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_aheap_below_lawA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_aheap_fp_lawA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_rt_shbase_lawA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_aheap_wrA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_rauxv_wrA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_sched_wrA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_sys_wrA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_errno_wrA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_rt_wrA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_glob_wrA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_stksh_wrA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_apres_wr_lawA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_apres_transA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_apres_monoA; eassumption)
                H_ROWE HFREE ltac:(lia) (GzCallInstSAU.gzc_aclientA AI)
                ltac:(eapply GzCallInstSAU.gzc_sys_pushA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_errno_pushA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_apres_clientA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_aclient_aboveA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_xsys_belowA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_aclient_heapA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_aheap_off_xsysA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_aclient_stkshA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_xsys_off_stkshA; eassumption)
                ltac:(eapply GzCallInstSAU.gzc_aheap_off_shadowA; eassumption)
                ltac:(intros L L' RNG RNG' s s' LBs LBs' m m' k x H1 H2 I1 I2 Hx; destruct k as [[p A] n];
                      exact (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG s LBs m L' RNG' s' LBs' m' p A n x H1 H2 I1 I2 Hx))
                AF0
                ltac:(eapply GzCallInstSAU.gzc_aheap_posA; eassumption) 0 (Z.le_refl _)). }
     

     
    pose proof (@PinnedZeroAU.gz_zero_okA rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
                  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
                  GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA
                  GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA
                  GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS (GzCallInstSAU.gzc_aclientA AI) gzc_LOCPA RESV
                  gz_defrep gz_infrep DEFL_W TMALLOC_W FREE_W TSWRITE_W GZERROR_W MEMSET_W STRERR_W ERRNO_W 8
                  ltac:(lia)
                  ltac:(eapply GzCallInstSAU.gzc_pre_frameA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_sys_pre_lawA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_sys_pushA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_errno_pushA; eassumption)
                  TM0 MS0
                  ltac:(eapply GzCallInstSAU.gzc_aheap_fp_lawA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_aheap_winA; eassumption)
                  (GzCallInstAhSAU.gzc_aheap_blk_shA AI)
                  ltac:(eapply GzCallInstSAU.gzc_aheap_blk_eqA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_errno_cell_lawA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_aheap_below_lawA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_aheap_wrA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_rauxv_wrA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_sched_wrA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_sys_wrA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_errno_wrA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_rt_wrA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_glob_wrA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_stksh_wrA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_apres_wr_lawA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_apres_transA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_apres_monoA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_apres_listA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_sys_nextA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_errno_nextA; eassumption)
                  ltac:(eapply GzipRuntimePinAU.across_call; [eapply LocPin0InstSAU.gzc_locpin0_apresA; eassumption|exact prefix])
                  (GzipRuntimePinAU.outside_controls _ gzc_locpin_xsysA)
                  ltac:(eapply GzCallInstSAU.gzc_errno_zapartA; eassumption)
                  ltac:(eapply GzipRuntimePinAU.outside_heap; eapply GzCallInstSAU.gzc_aheap_off_localeA; eassumption)
                  (GzFpKeepSAU.fpk_a_of _ ltac:(eapply GzCallInstSAU.gzc_aheap_blk_eqA; eassumption)
                     (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI))
                  (GzRclientInstSAU.gzc_aclient_freshA AI)
                  (GzCallInstFkSAU.gzc_aheap_fk_apartA AI)
                  (GzRclientInstSAU.gzc_apres_nonclientA AI)
                  ltac:(eapply GzCallInstSAU.gzc_aclient_heapA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_apres_clientA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_aclient_aboveA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_aclient_stkshA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_xsys_off_stkshA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_xsys_belowA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_apres_stk_lawA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_rt_shbase_lawA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_aheap_frameA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_rauxv_frameA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_sched_frameA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_rt_frameA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_glob_frameA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_aheap_id_eqA; eassumption)
                  ltac:(eapply GzCallInstSAU.gzc_aheap_off_shadowA; eassumption)
                  D8D D8T D8F D8W D8G D8M D8S D8E MS2224
                  HCOMP0 HINIT
                  (GzLeafKeepAU.gz_defrep_frame_of_keepA gz_defrep FDK)
                  (GzLeafKeepAU.gz_infrep_frame_of_keepA gz_infrep FIK)
                  GzMemsetLawAU.gzc_rt_memset_lawA
                  ltac:(eapply GzCallInstSAU.gzc_aheap_posA; eassumption)
                  ltac:(intros m s H; exact (SysCellsP.sys_cells_wf psegsAUS AddrAUS.d_fabsent m s H))
                  15 ltac:(lia) ltac:(lia)) as HZERO.
    exact (@PinnedCloseWriteAU.gzclose_w_walkAU rc AI (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA
             GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA
             GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS RESV gz_defrep gz_infrep gz_rhinv GZCLOSE_DEPTH_SA gzc_LOCPA
             ABase.AFREE_STACK (80 + ABase.AFREE_STACK) (80 + ABase.AFREE_STACK)
             DEFL_W TMALLOC_W FREE_W TSWRITE_W GZERROR_W MEMSET_W STRERR_W ERRNO_W 15 8 7 0
             ltac:(eapply GzCallInstSAU.gzc_pre_frameA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aheap_below_lawA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aheap_fp_lawA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_rt_shbase_lawA; eassumption)
             FIK FDK
             ltac:(eapply GzCallInstSAU.gzc_aheap_wrA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_rauxv_wrA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_sched_wrA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_sys_wrA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_errno_wrA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_rt_wrA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_glob_wrA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_stksh_wrA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_apres_wr_lawA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_locale_wrA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_sys_pushA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_errno_pushA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_sys_nextA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_errno_nextA; eassumption)
             ltac:(eapply GzipRuntimePinAU.across_call; [eapply LocPin0InstSAU.gzc_locpin0_apresA; eassumption|exact prefix])
             (GzipRuntimePinAU.outside_controls _ gzc_locpin_xsysA)
             ltac:(eapply GzCallInstSAU.gzc_errno_zapartA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_apres_transA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_apres_monoA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_apres_listA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_apres_shiftA; eassumption)
             (GzCallInstSAU.gzc_aclientA AI)
             ltac:(eapply GzCallInstSAU.gzc_apres_clientA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aclient_aboveA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aclient_stkshA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_xsys_off_stkshA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_xsys_belowA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aheap_off_shadowA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aclient_heapA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aheap_off_xsysA; eassumption)
             ltac:(eapply GzipRuntimePinAU.outside_heap; eapply GzCallInstSAU.gzc_aheap_off_localeA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aheap_blk_eqA; eassumption)
             (GzRclientInstSAU.gzc_apres_nonclientA AI)
             (GzRclientInstSAU.gzc_aclient_freshA AI)
             (GzCallInstFkSAU.gzc_aheap_fk_apartA AI)
             (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI)
             (@GzCloseRInstAU.gzc_sys_postA rc AI free_shadow atraces_okS aresv_okS gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA
                gzc_aci_errnoA gzc_glob_keepH)
             (fun a Ha => Ha)
             HFREE HDEND HGERR F_tramp_sys_close.tramp_sys_closeSAU_spec HZERO HCOMP0 HCOMPB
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
