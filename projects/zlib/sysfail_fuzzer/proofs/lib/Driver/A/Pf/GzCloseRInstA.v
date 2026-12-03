(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzStateKeepA GzCloseFullSA GzCloseCalleeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA F_tramp_sys_close GzFreeStepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCloseKitA GzCloseRWalkA GzFreeInstA GzErrNullA GzIEndZcBrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_iendStmtS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzCloseRInstA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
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

   
  Hypothesis HD : ABase.AFREE_STACK + 112 <= GZCLOSE_DEPTH_SA.

  

  Hypothesis FIK : GzStateKeepA.GZA_INFREP_HEAP_KEEP gz_infrep.
  Hypothesis RHINV_BUFSA : forall (m : mem) (L : N -> option ablk3) p g, gz_rhinv m L p g -> gz_size g <> 0 ->
    (exists bi si, gz_in g = Some (bi, si)) /\ (exists bo so, gz_out g = Some (bo, so))
    /\ exists z s, gz_strm g = GzInf z s /\ Inflate.inflateStateCheck s = false.

   
  Hypothesis H_ROWS : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; AddrAS.f_gzclose_r + 0x90] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAS.f_gzclose_r + 0xac] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAS.f_gzclose_r + 0xf0] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAS.f_gzclose_r + 0x118] (ABase.al_U L).
  Hypothesis H_ROWE : forall L : alayout, atraces_okS L -> In [ABase.AFREE_PC; AddrAS.f_gz_error + 132] (ABase.al_U L).

   
  Hypothesis H_CELLS : forall (m : mem) (L : N -> option ablk3) (pv : Z) (z : ZIface.zstrm) (s : InflateState.inflate_state),
    gz_infrep m L pv z s ->
    0 < pv /\ pv mod 8 = 0 /\ LayoutA.amem_rng pv 112 /\ AddrAS.img_hi <= pv
    /\ shz0 psegsAS m (pv + 56) 32
    /\ exists (kS : ablk3) (opq mode W : Z),
         L (InflateState.is_self_blk s) = Some kS
         /\ LibBlkMapA.ab3_addr kS + 96 <= LibBlkMapA.ab3_addr kS + LibBlkMapA.ab3_size kS
         /\ LibBlkMapA.ab3_addr kS mod 8 = 0 /\ LayoutA.amem_rng (LibBlkMapA.ab3_addr kS) 96
         /\ AddrAS.img_hi <= LibBlkMapA.ab3_addr kS
         /\ (pv + 112 <= LibBlkMapA.ab3_addr kS \/ LibBlkMapA.ab3_addr kS + 96 <= pv)
         /\ shz0 psegsAS m (LibBlkMapA.ab3_addr kS) 96
         /\ match InflateState.is_window_blk s with
            | Some iW => exists kW, L iW = Some kW /\ W = LibBlkMapA.ab3_addr kW /\ iW <> InflateState.is_self_blk s
            | None => W = 0
            end
         /\ 0 <= opq < 2 ^ 64
         /\ rw_cells psegsAS m (pv + 56)
              (A_iendStmtS.aie_strm (LibBlkMapA.ab3_addr kS) AddrAS.f_zcalloc AddrAS.f_zcfree opq)
         /\ rw_cells psegsAS m (LibBlkMapA.ab3_addr kS) [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]
         /\ rw_cells psegsAS m (LibBlkMapA.ab3_addr kS + 88) [C8 (Z_to_bv 64 W)]
         /\ A_iendStmtS.IE_HEAD <= mode <= A_iendStmtS.IE_SYNC.
   
  Hypothesis H_IE_ROWS : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; A_iendStmtS.A_IE_RA_W] (ABase.al_U L) /\ In [ABase.AFREE_PC; A_iendStmtS.A_IE_RA_S] (ABase.al_U L).

   
   
   
   
  #[local] Ltac gzs_swr FW :=
    unfold GzCallA.gz_swr_okA; eapply Forall_impl; [| exact FW];
    let l := fresh "l" in let h := fresh "h" in let H := fresh "H" in
    intros [l h] H; cbn [fst snd] in *;
    destruct H as [H | [[H _] | H]]; [left; exact H | right; left; exact H | right; right; exact H].

  Lemma gzc_sys_postA : forall (D T : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d d' : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)) (s' : SysState.sysS) (e' : Z),
    @GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (GzCallInstSA.gzc_AHEAPA AI) GzCallInstSA.gzc_sched_repA
      GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_errno_addrA
      GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS
      D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch W m m' -> wmono psegsAS m m' ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                      \/ ((exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                              /\ LibBlkMapA.ab3_addr k <= fst iv
                              /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                          /\ (forall a, fst iv <= a < snd iv -> X a))
                      \/ (fst iv < snd iv /\ forall a, fst iv <= a < snd iv -> GzCallInstSA.gzc_sys_fpA a)
                      \/ (GzCallInstSA.gzc_errno_addrA tp <= fst iv /\ snd iv <= GzCallInstSA.gzc_errno_addrA tp + 4)) W ->
    mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
    GzCallInstSA.gzc_sys_cellsA m' s' -> rw_cells psegsAS m' (GzCallInstSA.gzc_errno_addrA tp) [C4 (Z_to_bv 64 e')] ->
    DslZlibS.zt_sys (DState.d_t d') = s' -> DslZlibS.zt_errno (DState.d_t d') = e' ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_blocks d' = DState.d_blocks d ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    @GzCallA.gz_call_postA rc psegsAS (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA
      GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
      D sp tp L RNG LB LBL FK X lo m st d' m' LBL fc B RNG.
  Proof using gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA gzc_aci_errnoA gzc_glob_keepH.
    intros D T L RNG m m' st d d' LB LBL FK ra sp tp fc lo B X W s' e' Hpre MU WM FW MI' ST' SC' EC' ES EE EA EB ES32 ECF.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
    destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; lia).
    assert (HBD : forall b0, In b0 (GzCallA.gz_blocksA LB LBL FK) -> ABase.ab_addr b0 + ABase.ab_size b0 <= ATOP)
      by (intros b0 Hb0; exact (proj2 (proj2 (GzCallInstSA.gzc_aheap_below_lawA AI _ _ _ _ _ _ P1 Hb0)))).
    split; [| split; [exact Y4 | split; [rewrite EB; exact P3 | rewrite EB, EA; exact Y11]]].
    split; [apply AFpZone.fpk_refl|].
    split; [exact MI'|].
    split; [exact ST'|].
    split; [eapply GzCallInstSA.gzc_rauxv_swrA; try eassumption; gzs_swr FW|].
    split; [eapply GzCallInstSA.gzc_aheap_swrA; try eassumption; gzs_swr FW|].
    split; [rewrite EB; exact P2|].
    split.
    { eapply GzCallInstSA.gzc_apres_wrA; [exact LA | exact HBD | exact MU | exact WM |].
      eapply Forall_impl; [| exact FW]. intros [l h] H. cbn [fst snd] in *.
      destruct H as [H | [[_ H] | [[_ H] | H]]].
      - left. exact H.
      - right. intros a Ha. left. exact (H a Ha).
      - right. intros a Ha. right. unfold GzCallA.gz_xsysA. left. exact (H a Ha).
      - right. intros a Ha. right. unfold GzCallA.gz_xsysA. right. left. cbv beta in *. lia. }
    split; [rewrite ES; exact SC'|].
    split; [rewrite EE; exact EC'|].
    split.
    { eapply GzCallInstSA.gzc_sched_tA; [| exact ES32 | exact EA | exact ECF].
      eapply GzCallInstSA.gzc_sched_swrA; try eassumption; gzs_swr FW. }
    split; [intros k Hk; left; exact Hk|].
    split; [eapply GzCallInstSA.gzc_rt_swrA; try eassumption; gzs_swr FW|].
    split; [eapply GzCallInstSA.gzc_glob_swrA; try eassumption; gzs_swr FW|].
    eapply GzCallInstSA.gzc_stksh_swrA; try eassumption; gzs_swr FW.
  Qed.

   
   
   
  Theorem gzclose_r_instA :
    @GzCloseFullSA.gzclose_r_spec_sA_stmt rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
      GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS RESV
      gz_defrep gz_infrep gz_rhinv GZCLOSE_DEPTH_SA gzc_LOCPA.
  Proof using gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA gzc_aci_errnoA gzc_aci_strerrA gzc_aheap_tp16A gzc_glob_keepH
    gzc_locp_imgA gzc_locpin_xsysA
    gzc_aci_locale1A gzc_aci_locale2A HD FIK RHINV_BUFSA H_ROWS H_ROWE H_CELLS H_IE_ROWS.
    pose proof (@GzIEndZcBrA.gz_iend_zc_brA rc AI RESV atraces_okS aresv_okS gz_infrep gzc_aci_rauxvA gzc_aci_schedA
                  gzc_aci_sysA gzc_aci_errnoA gzc_aci_strerrA gzc_aheap_tp16A gzc_glob_keepH H_CELLS H_IE_ROWS) as HIEND.
    pose proof (@GzFreeInstA.gz_free_spec_instA rc AI RESV atraces_okS aresv_okS gzc_aci_rauxvA gzc_aci_schedA
                  gzc_aci_sysA gzc_aci_errnoA gzc_aci_strerrA gzc_aheap_tp16A gzc_glob_keepH) as HFREE.
    assert (HGERR : @GzCloseCalleeSA.gz_error_null_spec_zSA_stmt rc (GzCallInstSA.gzc_AHEAPA AI)
                      (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA
                      GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
                      GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
                      GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS
                      RESV (80 + ABase.AFREE_STACK)).
    { eapply (@GzErrNullA.gz_error_null_spec_zSA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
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
                ltac:(unfold ABase.AFREE_STACK; lia)
                ltac:(eapply GzCallInstSA.gzc_aheap_posA; eassumption)). }
    exact (@GzCloseRWalkA.gzclose_r_walkA rc AI (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
             GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA
             GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS RESV gz_defrep gz_infrep gz_rhinv GZCLOSE_DEPTH_SA gzc_LOCPA
             ABase.AFREE_STACK (64 + ABase.AFREE_STACK) (80 + ABase.AFREE_STACK)
             HFREE HIEND HGERR F_tramp_sys_close.tramp_sys_closeSA_spec
             ltac:(pose proof HD as HD0; unfold ABase.AFREE_STACK in HD0 |- *; split; [lia | split; [reflexivity | lia]])
             ltac:(pose proof HD as HD0; unfold ABase.AFREE_STACK in HD0 |- *; split; [lia | split; [reflexivity | lia]])
             ltac:(pose proof HD as HD0; unfold ABase.AFREE_STACK in HD0 |- *; split; [lia | split; [reflexivity | lia]])
             ltac:(pose proof HD as HD0; unfold ABase.AFREE_STACK in HD0; lia)
             H_ROWS RHINV_BUFSA
             ltac:(eapply GzCallInstSA.gzc_pre_frameA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aheap_below_lawA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aheap_fp_lawA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_rt_shbase_lawA; eassumption)
             FIK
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
             ltac:(eapply GzCallInstSA.gzc_locpin_apresA; eassumption)
             gzc_locpin_xsysA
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
             ltac:(eapply GzCallInstSA.gzc_aheap_off_localeA; eassumption)
             ltac:(eapply GzCallInstSA.gzc_aheap_blk_eqA; eassumption)
             gzc_sys_postA
             (fun a Ha => Ha)).
  Qed.
End GzCloseRInstA.
