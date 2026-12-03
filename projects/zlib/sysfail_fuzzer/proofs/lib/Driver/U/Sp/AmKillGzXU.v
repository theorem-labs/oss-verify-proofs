(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP StdioFiles SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS SchedRepSU GzCloseSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseHinvP GzInHeapS ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres AmKillGzXU_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunNoWf GzCloseM GzCloseRunS GzCloseRunQ ZliftBremsS GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section AmKillGzXU.
  Context {rc : runConstT}.

  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.

  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
      srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a -> m' (wa a) = m (wa a)) ->
      srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.

  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> DslZlibS.zt_win t' = DslZlibS.zt_win t ->
      DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t -> DslZlibS.zt_heads t' = DslZlibS.zt_heads t ->
      DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t -> trep m t' LA HA.
  Hypothesis tfp_t : forall t t' LA HA a, DslZlibS.zt_win t' = DslZlibS.zt_win t -> DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
      DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.

  Hypothesis GZCLOSE : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCloseSU.gzclose_spec_sU_stmt rc DUSImg.psegsUS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzclose
    RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.SchedRepSU.sched_fpSU rauxv_ok RATP prelro_cells0
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.

  Hypothesis GZ_COMP_L_NW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_comp_run_L_stmt_nowf.
  Hypothesis GZ_COMP_BUFS_NW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_comp_run_bufs_stmt_nowf.
  Hypothesis GZ_ZERO_FINE_NW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_zero_run_fine_stmt_nowf.


  Lemma am_kill_gzxU : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      forall LA HA, kill_stmtPSU (librepPat srep_def srep_inf trep tfp LA HA) hpP SU_GZCLOSE
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S kill_frame_gz
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free g) pv F i d.
  Proof using rc srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp srep_def_map srep_inf_map
    trep_t tfp_t GZCLOSE GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW.
    intros F d i g pv SLOT LA0 HA. unfold kill_stmtPSU.
    intros s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL.
    intros AOK MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc. try (intros HLOC HTCK).
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.

    destruct (AmKillGzXU_lib.minvsk_nl_hclr (librepPat srep_def srep_inf trep tfp LA0 HA) hpP F i pv d s m c LA LBL MK DI)
      as [NL LR].
    destruct LR as (ELA & LX). subst LA0.
    pose proof NL as (V & REL & WF & CH & SC & HPf & BRK & AEF & SO & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB
                      & MEMI & ST & AUX & GZB).

    set (ni := N.to_nat i).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_ps16 LX) as P16.
    pose proof SLOT as SLOTn. rewrite nthN_nth in SLOTn. fold ni in SLOTn.
    assert (Hni : (ni < 16)%nat).
    { destruct (Nat.lt_ge_cases ni 16) as [L|G]; [exact L|].
      rewrite nth_overflow in SLOTn by (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_h16 LX); lia).
      discriminate SLOTn. }
    assert (PSI : nth ni (set_nthN i (pws c) pv) 0 = pv)
      by (rewrite set_nthN_set_nth; apply nth_set_nth_same; rewrite length_set_nthN in P16; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_slot_rep LX ni Hni) as SR. rewrite PSI in SR.
    unfold slot_rep in SR. rewrite SLOTn in SR. destruct SR as (_ & HPV & GI & GST).
    assert (PV : 0 < pv < 2^64) by exact HPV.
    assert (NDID : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DI)).
    assert (NDG : List.NoDup (GzStateS.gz_blks g)).
    { pose proof (Permutation_NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_perm LX) NDID) as NDS.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in NDS.
      pose proof (AmKillGzXU_lib.nodup_flat_map_inK (fun e => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e))
                    (d_h d) _ NDS (nth_In (d_h d) h_empty ltac:(rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_h16 LX); exact Hni)))
        as X. cbv beta in X. rewrite SLOTn in X. exact X. }
    assert (OKG : GzCloseRunS.gzclose_ok g) by exact (AmKillGzXU_lib.GZ_HINV_CLOSEOK_CU m _ _ g GI NDG).
    assert (NDK : List.NoDup (map blk_id LBL)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPf) as N0. rewrite !map_app in N0.
      exact (AmKillGzXU_lib.nodup_app_rK _ _ (AmKillGzXU_lib.nodup_app_rK _ _ N0)). }

    assert (DB2 : d_blocks (hclr i d) = d_blocks d) by (destruct d; reflexivity).
    assert (DA2 : d_alloc_n (hclr i d) = d_alloc_n d) by (destruct d; reflexivity).
    assert (DT2 : d_t (hclr i d) = d_t d) by (destruct d; reflexivity).
    assert (DH2 : d_h (hclr i d) = set_nthN i (d_h d) h_empty) by (destruct d; reflexivity).
    assert (DI2 : dinv (hclr i d)) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_clear_slot d i DI).
    pose proof (vw_alloc_n _ (di_wf _ DI)) as WA. try unfold zu64 in WA.

    destruct (GzCloseRunQ.gzclose_run_nowf_s32 GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW g OKG (ZHooksS.gs0 (hclr i d)) eq_refl)
      as (ra0 & gh & MR & GS32 & GCFG & EVOK & GTK & NTK & RQ & PK & KEPT).

    subst a0 tp.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz.
    eapply implMD_bind.
    { eapply ZliftSExitP.implMD_tallP.
      - eapply GZCLOSE with (LB := ac_lb F ++ LA) (LBL := LBL) (p := pv) (lo := ac_lo F) (B := ac_ab F).
        + unfold wz. apply unsigned_lit. lia.
        + split; [lia|].
          pose proof GI as (RIa & _).
          destruct RIa as (pa_ & ma_ & ia_ & oa_ & nx_ & st0_ & jk_ & hw_ & ef_ & rs_ & fn_ & nI_ & no_ & ao_ & pad1_ & pad2_ & zr1_ & zr2_
                           & (kq & Kq & Aq & Sq) & _).
          destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ kq HPf
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Kq)))
            as (_ & Al16 & _).
          lia.
        + unfold GzCloseS.gzclose_pre. split; [| split].
          * pose proof (AmKillGzXU_lib.minv_gz_call_pre_kill hpP F (hclr i d) s m c LA LBL (bv_unsigned sp)
                          GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S ra fc AOK NL
                          ltac:(rewrite DB2; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_lbl_rel LX)) DI2
                          ltac:(rewrite DA2; exact HTCK)
                          ltac:(unfold GzCloseS.GZCLOSE_STACK_S; lia) ltac:(lia) ltac:(lia) SP16
                          ltac:(unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX; lia) Hra Hfc HLOC) as GP.
            first [rewrite Z_to_bv_bv_unsigned in GP | rewrite bv_of_unsigned in GP]. exact GP.
          * unfold GzCloseS.gzc_L. try rewrite DB2. exact GI.
          * unfold GzCloseS.gzc_L. try rewrite DB2.
            exact (GzInHeapS.gz_in_heap_slotS d [] LBL i g SLOT NDID (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_perm LX)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_lbl_rel LX) NDK).
      - exact (ZliftSExitP.zliftS_exit _ ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g) (hclr i d) ra0 gh s MR). }
    intros r0 d3 st3 ms3 (POST & EA & (ps & PSL & D3E) & SO3).
    cbn [fst snd] in EA, D3E, SO3.



    assert (TKS : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k).
    { clear. induction k as [|k IH]; intros t T0 TB; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks]; [lia|].
      rewrite IH by lia. rewrite ZliftBremsS.m32_small by lia. lia. }
    assert (TK3 : d_alloc_n d3 = d_alloc_n (hclr i d) + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh))).
    { rewrite D3E. change (d_alloc_n (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh (hclr i d))) with (ZHooksS.gs_tick gh).
      rewrite GTK. change (ZHooksS.gs_tick (ZHooksS.gs0 (hclr i d))) with (d_alloc_n (hclr i d)).
      apply TKS; rewrite DA2; unfold GzCloseM.GZCLOSE_TICKS_S in *; lia. }
    assert (AB3 : 0 <= d_alloc_n d3 < 2^31) by (rewrite TK3, DA2; unfold GzCloseM.GZCLOSE_TICKS_S in *; lia).
    assert (D3B : d_blocks d3 = LibBlkMap.brems (GzStateS.gz_blks g) (d_blocks (hclr i d))).
    { rewrite D3E.
      change (d_blocks (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh (hclr i d)))
        with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.rapply (rev (ZHooksS.gs_log gh)) ps (d_blocks (hclr i d))).
      apply (ZliftBremsS.rapply_brems_kept0_log (GzStateS.gz_blks g) (d_blocks (hclr i d)) (d_alloc_n (hclr i d))
               (ZHooksS.gs_log gh) ps NDG).
      - intros b Hb. rewrite DB2.
        apply (Permutation_in _ (Permutation_sym (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_perm LX))).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks. apply in_flat_map.
        exists (nth ni (d_h d) h_empty).
        split; [apply nth_In; rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_h16 LX); exact Hni| cbv beta; rewrite SLOTn; exact Hb].
      - rewrite DB2. exact NDID.
      - intros x Hx. rewrite DB2 in Hx. rewrite DA2. apply in_map_iff in Hx. destruct Hx as (y & <- & Hy).
        exact (proj1 (Forall_forall _ _) (proj1 (di_ids _ DI)) y Hy).
      - rewrite DA2. lia.
      - exact EVOK.
      - exact PSL.
      - rewrite DA2. unfold GzCloseM.GZCLOSE_TICKS_S in *. lia.
      - exact (proj1 KEPT). }
    assert (ZX : GzArmCallSU.zlift_exitU (hclr i d) d3) by (rewrite D3E; unfold GzArmCallSU.zlift_exitU; reflexivity).

    unfold GzCloseS.gzclose_post_s in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m3 & LBL3
                      & EMS & GCP & KEEP3).
    pose proof GCP as GCP0.
    assert (XIN : forall a, (GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap (hclr i d) LBL) pv g a
                             \/ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap (hclr i d) LBL) [GzStateS.gz_self g] a) ->
                            in_block LBL a).
    { intros a [[Ha|(b & k0 & Hb & Hne & Hk & Hr)]|(b & k0 & Hb & Hk & Hr)].
      - pose proof GI as (RI & _).
        destruct RI as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & nI & no & ao & pad1 & pad2 & zr1 & zr2
                        & (k0 & Kk & Ak & Sk) & _).
        exists k0. split; [exact (LibBlkMap.bmap_In _ _ _ _ Kk)|]. lia.
      - exists k0. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr].
      - exists k0. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
    assert (SPR2 : ac_lo F <= bv_unsigned sp <= ac_sp F)
      by (pose proof SPR as SPR'; unfold GzCloseS.GZCLOSE_STACK_S in SPR'; lia).
    assert (ESP : Z_to_bv 64 (bv_unsigned sp) = sp) by (first [apply Z_to_bv_bv_unsigned | apply bv_of_unsigned]).
    rewrite <- ESP in GCP.
    destruct (AmKillGzXU_lib.minv_of_gz_call_post_kill (librepPat srep_def srep_inf trep tfp LA HA) hpP F (hclr i d) d3 s st3 m m3 c LA LBL LBL3 _ (bv_unsigned sp) fc' AOK
                SPR2 NL GCP XIN ZX AB3 SO3) as (NL3 & PR3 & MAG3 & MAGB3 & FRM3 & NDB3 & IDS3).

    destruct GCP0 as ((MEMIp & STKp & AUXp & HPp & LBRp & RPp & SYSCp & ERRp & SCHEDp & KLp) & XPp & NDp & IDSp).
    assert (NDK3 : List.NoDup (map blk_id LBL3)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPp) as N0. rewrite map_app in N0.
      exact (AmKillGzXU_lib.nodup_app_rK _ _ N0). }
    assert (LBL3E : LBL3 = LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL).
    { rewrite D3B, DB2 in LBRp.
      apply AmKillGzXU_lib.lbl_after_closeK;
        [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_lbl_rel LX)| exact NDID| exact NDK| exact LBRp| exact NDK3|].
      intros kq Hkq. destruct (KEEP3 kq Hkq) as [Hq|(bq & Hbq & Hmq)]; [left; exact Hq|].
      right. exists bq. split; [exact Hbq|].
      first [exact Hmq | (unfold GzCloseS.gzc_L in Hmq; rewrite DB2 in Hmq; exact Hmq)]. }

    assert (DH3 : d_h d3 = d_h (hclr i d)) by (rewrite D3E; reflexivity).
    assert (DT3 : d_t d3 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t (hclr i d)) (ZHooksS.gs_sys gh)) (ZHooksS.gs_errno gh))
      by (rewrite D3E; reflexivity).
    assert (ZI3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d3).
    { apply (AmKillGzXU_lib.ztinv_clearK d d3 i (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh));
        [(eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_ztinv; exact LX)| rewrite DH3; exact DH2| rewrite DT3, DT2; reflexivity|].
      intros ER0. refine (GzWrErrno.gzclose_m_errno ZHooksD.G0 g (ZHooksS.gs0 (hclr i d)) ra0 gh _ MR).
      change (ZHooksS.gs_errno (ZHooksS.gs0 (hclr i d))) with (DslZlibS.zt_errno (d_t (hclr i d))).
      rewrite DT2. exact ER0. }

    assert (HSR : hs_rel hpP (d_h (hclr i d)) (mv_h c)).
    { pose proof REL as R'. unfold vm_rel in R'.
      repeat match type of R' with
             | hs_rel _ _ _ /\ _ => exact (proj1 R')
             | _ /\ _ => apply proj2 in R'
             end. }
    assert (WZ : nth ni (pws c) 0 = 0).
    { assert (LHn : (ni < length (d_h (hclr i d)))%nat)
        by (rewrite DH2, length_set_nthN, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_h16 LX); exact Hni).
      pose proof (hs_rel_nth hpP _ _ ni h_empty (0, 0, 0) HSR LHn) as HR.
      rewrite DH2 in HR. rewrite set_nthN_set_nth in HR. fold ni in HR.
      rewrite nth_set_nth_same in HR by (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_h16 LX); exact Hni).
      rewrite AmKillGzXU_lib.pws_nthK. destruct (nth ni (mv_h c) (0, 0, 0)) as [[k pk] nk]. cbn in HR |- *.
      destruct HR as (_ & HP0 & _). exact HP0. }
    assert (EPS : set_nth ni (set_nthN i (pws c) pv) 0 = pws c).
    { rewrite set_nthN_set_nth. fold ni. rewrite AmKillGzXU_lib.set_nth_set_nthK. rewrite <- WZ. apply AmKillGzXU_lib.set_nth_nthK. }
    assert (K : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepPx srep_def srep_inf trep tfp m
                  (sd_blocks (hclr (N.of_nat ni) d) (LibBlkMap.brems (GzStateS.gz_blks g) (d_blocks d)))
                  (set_nth ni (set_nthN i (pws c) pv) 0) LA (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL) HA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lu_kill;
        first [exact srep_def_map | exact srep_inf_map | exact LX | exact Hni | exact NDID
              | (rewrite SLOTn; apply Permutation_refl)]. }
    rewrite EPS in K. replace (N.of_nat ni) with i in K by (unfold ni; rewrite N2Nat.id; reflexivity).
    assert (K' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepPx srep_def srep_inf trep tfp m d3 (pws c) LA
                   (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL) HA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lrx_t;
        first [exact trep_t | exact tfp_t | exact K | exact ZI3
              | (rewrite DH3; reflexivity)
              | (rewrite D3B, DB2; reflexivity)
              | (rewrite DT3; reflexivity)
              | (rewrite DT3, DT2; destruct (d_t d); reflexivity) ]. }
    assert (XG : forall a, (GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap (hclr i d) LBL) pv g a
                            \/ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap (hclr i d) LBL) [GzStateS.gz_self g] a) ->
                 exists b k, In b (GzStateS.gz_blks g) /\ LibBlkMap.bmap (d_blocks d) LBL b = Some k
                             /\ blk_addr k <= a < blk_addr k + blk_size k).
    { assert (SI : In (GzStateS.gz_self g) (GzStateS.gz_blks g)) by (unfold GzStateS.gz_blks; cbn [app]; left; reflexivity).
      intros a [[Ha|(b & k0 & Hb & Hne & Hk & Hr)]|(b & k0 & Hb & Hk & Hr)].
      - pose proof GI as (RI & _).
        destruct RI as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & nI & no & ao & pad1 & pad2 & zr1 & zr2
                        & (k0 & Kk & Ak & Sk) & _).
        exists (GzStateS.gz_self g), k0. split; [exact SI|]. split; [exact Kk|]. lia.
      - exists b, k0. split; [exact Hb|]. split; [exact Hk| exact Hr].
      - exists b, k0. split; [destruct Hb as [<-|[]]; exact SI|]. split; [exact Hk| exact Hr]. }
    assert (LR3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepPx srep_def srep_inf trep tfp m3 d3 (pws c) LA
                    (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL) HA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lrx_frame_fine;
        [first [exact trep_frame | exact srep_def_frame | exact srep_inf_frame]..| exact K' |].
      intros a Ha.
      assert (Hs : in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL) a \/ in_block (lib_arena LA) a
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lib_fp_sub; first [exact trep_fp | exact K' | exact Ha]. }
      eapply (AmKillGzXU_lib.drop_frameK (ac_lb F ++ LA) LA LBL (d_blocks d) (GzStateS.gz_blks g) _ s m m3 _);
        [rewrite <- app_assoc; exact HPf| intros b Hb; apply in_or_app; right; exact Hb
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_lbl_rel LX)| exact NDID| exact RPp| exact XG| exact Hs]. }

    assert (MC3 : MemInvSUc (librepPat srep_def srep_inf trep tfp LA HA) hpP F d3 st3 m3 c).
    { apply MemInvSUc_NL. exists LA, LBL3. split; [exact NL3|]. split; [reflexivity|]. rewrite LBL3E. exact LR3. }

    assert (DINV3 : dinv d3).
    { pose proof DI2 as [DW DL DAR DH0 DBY DID]. constructor.
      - exact (proj1 (proj2 (proj2 NL3))).
      - rewrite D3E. exact DL.
      - rewrite D3E. exact DAR.
      - rewrite DH3. exact DH0.
      - rewrite DH3. exact DBY.
      - exact IDS3. }
    assert (KF3 : kill_frame_gz (hclr i d) d3).
    { constructor.
      - rewrite D3E. unfold ZLiftSFacts.zapplyS. destruct (hclr i d); reflexivity.
      - intros x Hx. rewrite D3B in Hx. exact (AmKillGzXU_lib.in_bremsK _ _ _ Hx).
      - rewrite TK3. unfold GZCLOSE_TICKS_S, GzCloseM.GZCLOSE_TICKS_S in *. lia. }

    cbn [snd]. apply implMD_ret. apply evt_done. unfold kill_postPSU. cbn [snd].
    exists t0', t1', t2', (Z_to_bv 64 r0), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m3.
    split; [exact EMS|]. split; [exact FRM3|]. split; [exact MC3|]. split; [exact PR3|].
    split.
    { intros a (b & Hb & Hab) NV.
      destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HPf ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
        as (Rb1 & Rb2 & Rb3 & Rb4 & _).
      exact (proj1 (MAGB3 a ltac:(lia) (ex_intro _ b (conj (in_or_app _ _ _ (or_intror Hb)) Hab)))). }
    split.
    { intros a Ha. exact (proj1 (MAG3 a ltac:(lia) (proj1 Ha))). }
    split; [exact DINV3|]. split; [exact KF3|].
    intros a Ha HIB WV. exact (proj2 (MAGB3 a Ha HIB) WV).
  Qed.
End AmKillGzXU.
