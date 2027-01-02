(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCloseCallee2SAU.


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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzLeafKeepAU GzCloseFullSAU GzCloseCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU F_tramp_sys_close GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCloseKitAU DriverCloseReadAU GzFreeInstAU GzErrNullAU GzIEndZcBrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iendStmtS.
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

Section GzCloseRInstAU.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Hypothesis free_shadow : AFreeIshzSAU.AFREE_ISHZ AI.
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

   
  Hypothesis HD : ABase.AFREE_STACK + 112 <= GZCLOSE_DEPTH_SA.

  

  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
  Hypothesis RHINV_BUFSA : forall (m : mem) (L : N -> option ablk3) p g, gz_rhinv m L p g -> gz_size g <> 0 ->
    (exists bi si, gz_in g = Some (bi, si)) /\ (exists bo so, gz_out g = Some (bo, so))
    /\ exists z s, gz_strm g = GzInf z s /\ Inflate.inflateStateCheck s = false.

   
  Hypothesis H_ROWS : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; AddrAUS.f_gzclose_r + 0x98] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAUS.f_gzclose_r + 0xb4] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAUS.f_gzclose_r + 0xf8] (ABase.al_U L)
    /\ In [ABase.AFREE_PC; AddrAUS.f_gzclose_r + 0x130] (ABase.al_U L).
  Hypothesis H_ROWE : forall L : alayout, atraces_okS L -> In [ABase.AFREE_PC; AddrAUS.f_gz_error + 0x90] (ABase.al_U L).

   
  Hypothesis H_CELLS : forall (m : mem) (L : N -> option ablk3) (pv : Z) (z : ZIface.zstrm) (s : InflateState.inflate_state),
    gz_infrep m L pv z s ->
    0 < pv /\ pv mod 8 = 0 /\ LayoutA.amem_rng pv 112 /\ AddrAUS.img_hi <= pv
    /\ shz0 psegsAUS m (pv + 56) 32
    /\ exists (kS : ablk3) (opq mode W : Z),
         L (InflateState.is_self_blk s) = Some kS
         /\ LibBlkMapA.ab3_addr kS + 96 <= LibBlkMapA.ab3_addr kS + LibBlkMapA.ab3_size kS
         /\ LibBlkMapA.ab3_addr kS mod 8 = 0 /\ LayoutA.amem_rng (LibBlkMapA.ab3_addr kS) 96
         /\ AddrAUS.img_hi <= LibBlkMapA.ab3_addr kS
         /\ (pv + 112 <= LibBlkMapA.ab3_addr kS \/ LibBlkMapA.ab3_addr kS + 96 <= pv)
         /\ shz0 psegsAUS m (LibBlkMapA.ab3_addr kS) 96
         /\ match InflateState.is_window_blk s with
            | Some iW => exists kW, L iW = Some kW /\ W = LibBlkMapA.ab3_addr kW /\ iW <> InflateState.is_self_blk s
            | None => W = 0
            end
         /\ 0 <= opq < 2 ^ 64
         /\ rw_cells psegsAUS m (pv + 56)
              (A_iendStmtS.aie_strm (LibBlkMapA.ab3_addr kS) AddrAUS.f_zcalloc AddrAUS.f_zcfree opq)
         /\ rw_cells psegsAUS m (LibBlkMapA.ab3_addr kS) [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]
         /\ rw_cells psegsAUS m (LibBlkMapA.ab3_addr kS + 88) [C8 (Z_to_bv 64 W)]
         /\ A_iendStmtS.IE_HEAD <= mode <= A_iendStmtS.IE_SYNC.
   
  Hypothesis H_IE_ROWS : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; A_iendStmtS.A_IE_RA_W] (ABase.al_U L) /\ In [ABase.AFREE_PC; A_iendStmtS.A_IE_RA_S] (ABase.al_U L).

   
   
   
   
  #[local] Ltac gzs_swr FW :=
    unfold GzCallAU.gz_swr_okA; eapply Forall_impl; [| exact FW];
    let l := fresh "l" in let h := fresh "h" in let H := fresh "H" in
    intros [l h] H; cbn [fst snd] in *;
    destruct H as [H | [[H _] | H]]; [left; exact H | right; left; exact H | right; right; exact H].

  Lemma gzc_sys_postA : forall (D T : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d d' : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)) (s' : SysState.sysS) (e' : Z),
    @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (GzCallInstSAU.gzc_AHEAPA AI) GzCallInstSAU.gzc_sched_repA
      GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA
      GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS
      D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch W m m' -> wmono psegsAUS m m' ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                      \/ ((exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
                              /\ LibBlkMapA.ab3_addr k <= fst iv
                              /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                          /\ (forall a, fst iv <= a < snd iv -> X a))
                      \/ (fst iv < snd iv /\ forall a, fst iv <= a < snd iv -> GzCallInstSAU.gzc_sys_fpA a)
                      \/ (GzCallInstSAU.gzc_errno_addrA tp <= fst iv /\ snd iv <= GzCallInstSAU.gzc_errno_addrA tp + 4)) W ->
    mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    GzCallInstSAU.gzc_sys_cellsA m' s' -> rw_cells psegsAUS m' (GzCallInstSAU.gzc_errno_addrA tp) [C4 (Z_to_bv 64 e')] ->
    DslZlibS.zt_sys (DState.d_t d') = s' -> DslZlibS.zt_errno (DState.d_t d') = e' ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_blocks d' = DState.d_blocks d ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    @GzCallAU.gz_call_postA rc psegsAUS (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
      GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
      GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
      D sp tp L RNG LB LBL FK X lo m st d' m' LBL fc B RNG.
  Proof using free_shadow gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA gzc_aci_errnoA gzc_glob_keepH.
    intros D T L RNG m m' st d d' LB LBL FK ra sp tp fc lo B X W s' e' Hpre MU WM FW MI' ST' SC' EC' ES EE EA EB ES32 ECF.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
    destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (LA : ATOP <= lo) by (unfold GzCallAU.GZA_PAGE in P9; lia).
    assert (HBD : forall b0, In b0 (GzCallAU.gz_blocksA LB LBL FK) -> ABase.ab_addr b0 + ABase.ab_size b0 <= ATOP)
      by (intros b0 Hb0; exact (proj2 (proj2 (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ _ P1 Hb0)))).
    split; [| split; [exact Y4 | split; [rewrite EB; exact P3 | rewrite EB, EA; exact Y11]]].
    split; [apply AFpZone.fpk_refl|].
    split; [exact MI'|].
    split; [exact ST'|].
    split; [eapply GzCallInstSAU.gzc_rauxv_swrA; try eassumption; gzs_swr FW|].
    split; [eapply GzCallInstSAU.gzc_aheap_swrA; try eassumption; gzs_swr FW|].
    split; [rewrite EB; exact P2|].
    split.
    { eapply GzCallInstSAU.gzc_apres_wrA; [exact LA | exact HBD | exact MU | exact WM |].
      eapply Forall_impl; [| exact FW]. intros [l h] H. cbn [fst snd] in *.
      destruct H as [H | [[_ H] | [[_ H] | H]]].
      - left. exact H.
      - right. intros a Ha. left. exact (H a Ha).
      - right. intros a Ha. right. unfold GzCallAU.gz_xsysA. left. exact (H a Ha).
      - right. intros a Ha. right. unfold GzCallAU.gz_xsysA. right. left. cbv beta in *. lia. }
    split; [rewrite ES; exact SC'|].
    split; [rewrite EE; exact EC'|].
    split.
    { eapply GzCallInstSAU.gzc_sched_tA; [| exact ES32 | exact EA | exact ECF].
      eapply GzCallInstSAU.gzc_sched_swrA; try eassumption; gzs_swr FW. }
    split; [intros k Hk; left; exact Hk|].
    split; [eapply GzCallInstSAU.gzc_rt_swrA; try eassumption; gzs_swr FW|].
    split; [eapply GzCallInstSAU.gzc_glob_swrA; try eassumption; gzs_swr FW|].
    eapply GzCallInstSAU.gzc_stksh_swrA; try eassumption; gzs_swr FW.
  Qed.

   
   
   
  Theorem gzclose_r_instAU :
    @GzCloseFullSAU.gzclose_r_spec_sAU_stmt rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
      GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
      GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
      GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS RESV
      gz_defrep gz_infrep gz_rhinv GZCLOSE_DEPTH_SA gzc_LOCPA.
  Proof using free_shadow gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA gzc_aci_errnoA gzc_glob_keepH
    gzc_locp_imgA gzc_locpin_xsysA
    gzc_aci_locale1A gzc_aci_locale2A HD FIK RHINV_BUFSA H_ROWS H_ROWE H_CELLS H_IE_ROWS.
    pose proof (@GzIEndZcBrAU.gz_iend_zc_brA rc AI RESV atraces_okS aresv_okS free_shadow gz_infrep gzc_aci_rauxvA gzc_aci_schedA
                  gzc_aci_sysA gzc_aci_errnoA gzc_glob_keepH H_CELLS H_IE_ROWS) as HIEND.
    pose proof (@GzFreeInstAU.gz_free_spec_instA rc AI RESV atraces_okS aresv_okS gzc_aci_rauxvA gzc_aci_schedA
                  gzc_aci_sysA gzc_aci_errnoA gzc_glob_keepH) as HFREE.
    assert (HGERR : @GzCloseCallee2SAU.gz_error_null_spec_zSAU_stmt rc (GzCallInstSAU.gzc_AHEAPA AI)
                      (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA
                      GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
                      GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
                      GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS
                      RESV (80 + ABase.AFREE_STACK)).
    { eapply (@GzErrNullAU.gz_error_null_spec_zSAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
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
                ltac:(unfold ABase.AFREE_STACK; lia)
                ltac:(eapply GzCallInstSAU.gzc_aheap_posA; eassumption)). }
    exact (@DriverCloseReadAU.gzclose_r_walkAU rc AI (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA
             GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA
             GzCallInstSAU.gzc_glob_shzA atraces_okS aresv_okS RESV gz_defrep gz_infrep gz_rhinv GZCLOSE_DEPTH_SA gzc_LOCPA
             ABase.AFREE_STACK (64 + ABase.AFREE_STACK) (80 + ABase.AFREE_STACK)
             HFREE HIEND HGERR F_tramp_sys_close.tramp_sys_closeSAU_spec
             ltac:(pose proof HD as HD0; unfold ABase.AFREE_STACK in HD0 |- *; split; [lia | split; [reflexivity | lia]])
             ltac:(pose proof HD as HD0; unfold ABase.AFREE_STACK in HD0 |- *; split; [lia | split; [reflexivity | lia]])
             ltac:(pose proof HD as HD0; unfold ABase.AFREE_STACK in HD0 |- *; split; [lia | split; [reflexivity | lia]])
             ltac:(pose proof HD as HD0; unfold ABase.AFREE_STACK in HD0; lia)
             H_ROWS RHINV_BUFSA
             ltac:(eapply GzCallInstSAU.gzc_pre_frameA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aheap_below_lawA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aheap_fp_lawA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_rt_shbase_lawA; eassumption)
             FIK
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
             ltac:(eapply GzCallInstSAU.gzc_locpin_apresA; eassumption)
             gzc_locpin_xsysA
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
             ltac:(eapply GzCallInstSAU.gzc_aheap_off_localeA; eassumption)
             ltac:(eapply GzCallInstSAU.gzc_aheap_blk_eqA; eassumption)
             gzc_sys_postA
             (fun a Ha => Ha)).
  Qed.
End GzCloseRInstAU.
