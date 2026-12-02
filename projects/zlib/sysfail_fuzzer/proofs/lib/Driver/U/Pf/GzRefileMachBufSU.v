(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS LibBlkMap.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzStateP ZliftSRefileP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require SchedRepSU GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf GzRefileMachSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Section GzRefileMachBufU.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  #[local] Abbreviation GZPOST := (GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                                    GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU
                                    GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU).

  Definition refile_mach_buf_stmtU : Prop :=
    forall (F : actxSU) (d d' : DS) (s s' : PState) (m m' : mem) (c : vmc) (LA LBL LBL' : list block) (sp : Z) (fc' : bv 32)
           (i : N) (g g' : GzStateS.gzst) (n nw : Z),
      suactx_ok F -> ac_lo F <= sp <= GzArmCallSU.gzarm_spU F ->
      MemInvSUcNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
      GZPOST (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL
        (fun a => GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) (nthN i (pws c) 0) g a \/ GzReadP.in_buf SU_SC_IO nw a)
        (ac_lo F) m s' d' m' LBL' fc' (ac_ab F) ->
      0 <= nw <= 32769 ->
      (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      GzStateP.blk_is (LibBlkMap.bmap (d_blocks d) LBL) (GzStateS.gz_self g) (nthN i (pws c) 0) 248 ->
      Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) -> List.NoDup (map fst (d_blocks d)) ->
      LibBlkMap.lbl_rel (d_blocks d) LBL ->
      ZliftSRefileP.gz_refile_facts d d' i g g' n ->
       
      (forall a, in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL) a \/ in_block (lib_arena LA) a \/
                 (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a))
       
      /\ (forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d') LBL') (nthN i (pws c) 0) g' a ->
            ~ in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
            /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)).

  Lemma refile_mach_bufU : refile_mach_buf_stmtU.
  Proof using rc hp.
    unfold refile_mach_buf_stmtU.
    intros F d d' s s' m m' c LA LBL LBL' sp fc' i g g' n nw AOK SPR MI POST NW SL HPG BIS PERM ND LR RF.
    unfold GzReadP.in_buf in POST.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SOF & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZB).
    destruct POST as ((MEMI' & STK' & AUX' & HP' & LBR' & RP & SYSC' & ERR' & SCHED' & KL) & XP & ND' & IDS').
    destruct RF as (Fl & nb & INC & DB & DH & PRM & NDB & FRESH).
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
    unfold GzArmCallSU.gzarm_spU, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *.
    rewrite (unsigned_lit sp) in RP by lia.
    pose proof (GzArmCallSUf.rpres_magree _ _ _ _ _ RP) as AG. clear RP.
    set (p := nthN i (pws c) 0) in *.
    set (X0 := GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g) in *.
    destruct BIS as (k0 & K0 & A0 & S0).
     
    assert (SCR : AddrUS.seg2_lo <= SU_SC_IO /\ SU_SC_IO + 32769 <= AddrUS.img_hi /\ AddrUS.img_hi <= ATOP).
    { unfold SU_SC_IO. pose proof (@ATOP_lo rc) as AL'. unfold ATOP_MIN in AL'. cbn in AL' |- *. lia. }
     
    assert (BR : forall b, In b ((ac_lb F ++ LA) ++ LBL) -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof; [exact HP|]. rewrite <- app_assoc in Hb. exact Hb. }
    assert (BR' : forall b, In b ((ac_lb F ++ LA) ++ LBL') -> rblock_range (blk_addr b) (blk_size b))
      by (intros b Hb; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof; [exact HP'| exact Hb]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH. rewrite app_assoc in NDH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP') as NDH'.
    assert (NDL : List.NoDup (map blk_id LBL)) by (rewrite map_app in NDH; exact (NoDup_app_remove_l _ _ NDH)).
    assert (NDL' : List.NoDup (map blk_id LBL')) by (rewrite map_app in NDH'; exact (NoDup_app_remove_l _ _ NDH')).
    assert (DJ : forall k1 k2 a, In k1 ((ac_lb F ++ LA) ++ LBL) -> In k2 ((ac_lb F ++ LA) ++ LBL) -> blk_id k1 <> blk_id k2 ->
                 blk_addr k1 <= a < blk_addr k1 + blk_size k1 -> blk_addr k2 <= a < blk_addr k2 + blk_size k2 -> False).
    { intros k1 k2 a I1 I2 NE R1 R2. rewrite <- app_assoc in I1, I2.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP I1 I2 NE); lia. }
    assert (DJ' : forall k1 k2 a, In k1 ((ac_lb F ++ LA) ++ LBL') -> In k2 ((ac_lb F ++ LA) ++ LBL') -> blk_id k1 <> blk_id k2 ->
                  blk_addr k1 <= a < blk_addr k1 + blk_size k1 -> blk_addr k2 <= a < blk_addr k2 + blk_size k2 -> False).
    { intros k1 k2 a I1 I2 NE R1 R2. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP' I1 I2 NE); lia. }
    assert (INL : forall k, In k LBL -> In k ((ac_lb F ++ LA) ++ LBL)) by (intros k Hk; apply in_or_app; right; exact Hk).
    assert (INL' : forall k, In k LBL' -> In k ((ac_lb F ++ LA) ++ LBL')) by (intros k Hk; apply in_or_app; right; exact Hk).
    assert (INA : forall k, In k (lib_arena LA) -> In k (ac_lb F ++ LA))
      by (intros k Hk; apply in_or_app; right; exact (GzRefileMachSU.in_lib_arena _ _ Hk)).
     
    assert (SELF : In (GzStateS.gz_self g) (GzStateS.gz_blks g))
      by (unfold GzStateS.gz_blks; apply in_or_app; left; left; reflexivity).
    assert (XG : forall a, X0 a -> exists x kg, In x (GzStateS.gz_blks g) /\ LibBlkMap.bmap (d_blocks d) LBL x = Some kg
                                      /\ blk_addr kg <= a < blk_addr kg + blk_size kg).
    { intros a Xa. unfold X0, GzStateP.gzfp in Xa. destruct Xa as [Ha|(b & kb & Hb & _ & Lb & Hr)].
      - exists (GzStateS.gz_self g), k0. split; [exact SELF|]. split; [exact K0| lia].
      - exists b, kb. split; [exact Hb|]. split; [exact Lb| exact Hr]. }
     
    assert (HW : forall k a, In k ((ac_lb F ++ LA) ++ LBL) -> blk_addr k <= a < blk_addr k + blk_size k ->
                 ~ (SU_SC_IO <= a < SU_SC_IO + nw)).
    { intros k a Ik Ra Wa. destruct (BR k Ik) as (_ & _ & _ & _ & R5). clear - SCR NW R5 Ra Wa. lia. }
     
    assert (APART : forall x k a, ~ In x (GzStateS.gz_blks g) -> LibBlkMap.bmap (d_blocks d) LBL x = Some k ->
                     blk_addr k <= a < blk_addr k + blk_size k -> ~ (X0 a \/ (SU_SC_IO <= a < SU_SC_IO + nw))).
    { intros x k a Hx Hk Hr [Xa|Wa].
      - destruct (XG a Xa) as (y & kg & Hy & Hkg & Hrg).
        assert (NE : blk_id k <> blk_id kg)
          by (eapply GzRefileMachSU.bmap_ids_apart; [exact ND| exact NDL| exact Hk| exact Hkg| intros ->; exact (Hx Hy)]).
        exact (DJ k kg a (INL _ (LibBlkMap.bmap_In _ _ _ _ Hk)) (INL _ (LibBlkMap.bmap_In _ _ _ _ Hkg)) NE Hr Hrg).
      - exact (HW k a (INL _ (LibBlkMap.bmap_In _ _ _ _ Hk)) Hr Wa). }
     
    assert (APARTA : forall k a, In k (lib_arena LA) -> blk_addr k <= a < blk_addr k + blk_size k ->
                      ~ (X0 a \/ (SU_SC_IO <= a < SU_SC_IO + nw))).
    { intros k a Hk Hr [Xa|Wa].
      - destruct (XG a Xa) as (y & kg & Hy & Hkg & Hrg).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Hkg) as KgL.
        assert (NE : blk_id k <> blk_id kg) by exact (GzArmCallSUf.nodup_app_ids _ _ _ _ NDH (INA _ Hk) KgL).
        exact (DJ k kg a (in_or_app _ _ _ (or_introl (INA _ Hk))) (INL _ KgL) NE Hr Hrg).
      - exact (HW k a (in_or_app _ _ _ (or_introl (INA _ Hk))) Hr Wa). }
     
    assert (XS : forall a, GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a ->
                 (AddrUS.img_lo <= a < AddrUS.img_hi) /\ plib_wSU a).
    { intros a HX. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU,
        PAEF_BLOCK, PAEF_EXT in HX.
      rewrite (unsigned_lit RATP) in HX by (unfold RATP; lia).
      unfold plib_wSU, PLIB_W_LO, PLIB_W_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, RATP in *. lia. }
     
    assert (K2 : forall k a, In k ((ac_lb F ++ LA) ++ LBL) -> blk_addr k <= a < blk_addr k + blk_size k ->
              ~ (X0 a \/ (SU_SC_IO <= a < SU_SC_IO + nw)) ->
              rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
              /\ ~ ((X0 a \/ (SU_SC_IO <= a < SU_SC_IO + nw))
                    \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a)).
    { intros k a Ik Ra NX. split; [right; right; exists k; split; [exact Ik| exact Ra]|].
      intros [Xa|Sa]; [exact (NX Xa)|]. destruct (BR k Ik) as (_ & _ & _ & _ & R5).
      destruct (XS a Sa) as [[S1 S2] _]. lia. }
    assert (XR : forall a, X0 a -> a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a)).
    { intros a Xa. destruct (XG a Xa) as (y & kg & _ & Hkg & Hrg).
      destruct (BR kg (INL _ (LibBlkMap.bmap_In _ _ _ _ Hkg))) as (_ & _ & _ & R4 & R5). lia. }
    assert (K3 : forall a, AddrUS.seg2_lo <= a < AddrUS.img_hi -> ~ ralloc_static a ->
              ~ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a ->
              ~ (SU_SC_IO <= a < SU_SC_IO + nw) ->
              rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
              /\ ~ ((X0 a \/ (SU_SC_IO <= a < SU_SC_IO + nw))
                    \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a)).
    { intros a H1 H2 H3 H4. split; [right; left; split; [exact H1| exact H2]|].
      intros [[Xa|Wa]|Sa]; [destruct (XR a Xa) as [_ [X2|X2]]; lia| exact (H4 Wa)| exact (H3 Sa)]. }
     
    assert (STI : forall a, PDSL_STATICS <= a < PDSL_STATICS + 88 -> AddrUS.img_lo <= a < AddrUS.img_hi)
      by (intros a Ha; unfold PDSL_STATICS in Ha; lia).
    assert (STW : forall a, PDSL_STATICS <= a < PDSL_STATICS + 88 -> ~ (SU_SC_IO <= a < SU_SC_IO + nw))
      by (intros a Ha; unfold PDSL_STATICS, SU_SC_IO in *; lia).
    split.
    -  
      intros a Ha.
      assert (RA : 0 <= a < 2^64 /\ rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
                   /\ ~ ((X0 a \/ (SU_SC_IO <= a < SU_SC_IO + nw))
                         \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (Z_to_bv 64 RATP) a)).
      { destruct Ha as [(k & Hk & Hr)|[(k & Hk & Hr)|Hs]].
        - destruct (GzRefileMachSU.lrems_bmap _ _ _ _ LR ND Hk) as (x & Hx & Hm).
          pose proof (INL _ (LibBlkMap.bmap_In _ _ _ _ Hm)) as Ik.
          destruct (BR k Ik) as (R1 & _ & R3 & R4 & _). split; [lia|].
          exact (K2 k a Ik Hr (APART x k a Hx Hm Hr)).
        - pose proof (in_or_app _ _ _ (or_introl (INA _ Hk)) : In k ((ac_lb F ++ LA) ++ LBL)) as Ik.
          destruct (BR k Ik) as (R1 & _ & R3 & R4 & _). split; [lia|].
          exact (K2 k a Ik Hr (APARTA k a Hk Hr)).
        - pose proof (STW a Hs) as HsW.
          split; [unfold PDSL_STATICS in Hs; lia|]. unfold PDSL_STATICS in Hs. cbn in Hs.
          apply K3;
            [ first [ lia | fail 100 "K3-RANGE" ]
            | first [ (unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia) | fail 100 "K3-RALLOC" ]
            | first [ (unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU,
                         PAEF_BLOCK, PAEF_EXT; rewrite (unsigned_lit RATP) by (unfold RATP; lia); unfold RATP; lia)
                    | fail 100 "K3-XSYS" ]
            | exact HsW ]. }
      destruct RA as (RA0 & RA1 & RA2). exact (proj1 (AG a RA0 (conj RA1 RA2))).
    -  
      intros a Ha.
       
      assert (HLEN : (N.to_nat i < length (d_h d))%nat) by (rewrite (vw_h_len _ WF); lia).
      assert (BX : forall b x, In b (GzStateS.gz_blks g') -> In x (map fst (d_blocks d)) -> ~ In x (GzStateS.gz_blks g) ->
                   b <> x).
      { intros b x Hb Hx Hn E. subst b.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_set_nthN (d_h d) i
                      {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |} HLEN) as P.
        rewrite HPG in P.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some (ZO_gz g))) with (GzStateS.gz_blks g) in P.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |}))
          with (GzStateS.gz_blks g') in P.
        set (H6 := set_nthN i (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |}) in *.
        pose proof (proj1 (Permutation_count_occ N.eq_dec _ _) P x) as C.
        pose proof (count_occ_app N.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks H6) (GzStateS.gz_blks g) x) as A1.
        pose proof (count_occ_app N.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) (GzStateS.gz_blks g') x) as A2.
        assert (C1 : (count_occ N.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) x > 0)%nat)
          by (apply count_occ_In; exact (Permutation_in _ PERM Hx)).
        assert (C2 : (count_occ N.eq_dec (GzStateS.gz_blks g') x > 0)%nat) by (apply count_occ_In; exact Hb).
        assert (C3 : (count_occ N.eq_dec (GzStateS.gz_blks g) x = 0)%nat) by (apply count_occ_not_In; exact Hn).
        unfold ZliftSRefileP.gz_refile_h in PRM. fold H6 in PRM.
        pose proof (Permutation_NoDup PRM NDB) as NDS.
        pose proof (proj1 (NoDup_count_occ N.eq_dec _) NDS x) as C4. lia. }
       
      assert (NOTSTAT : forall k, In k ((ac_lb F ++ LA) ++ LBL') -> blk_addr k <= a < blk_addr k + blk_size k ->
                        ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
      { intros k Ik Hr Hs. destruct (BR' k Ik) as (_ & _ & _ & _ & R5). pose proof (STI a Hs). lia. }
      unfold GzStateP.gzfp in Ha. destruct Ha as [Ha|(b & kb & Hb & _ & Lb & Hr)].
      +  
        assert (R0 : blk_addr k0 <= a < blk_addr k0 + blk_size k0) by lia.
        pose proof (INL _ (LibBlkMap.bmap_In _ _ _ _ K0)) as I0.
        split; [| split].
        * intros (k & Hk & Hrk). destruct (GzRefileMachSU.lrems_bmap _ _ _ _ LR ND Hk) as (x & Hx & Hm).
          assert (NE : blk_id k <> blk_id k0)
            by (eapply GzRefileMachSU.bmap_ids_apart; [exact ND| exact NDL| exact Hm| exact K0| intros ->; exact (Hx SELF)]).
          exact (DJ k k0 a (INL _ (LibBlkMap.bmap_In _ _ _ _ Hm)) I0 NE Hrk R0).
        * intros (k & Hk & Hrk).
          assert (NE : blk_id k <> blk_id k0)
            by exact (GzArmCallSUf.nodup_app_ids _ _ _ _ NDH (INA _ Hk) (LibBlkMap.bmap_In _ _ _ _ K0)).
          exact (DJ k k0 a (in_or_app _ _ _ (or_introl (INA _ Hk))) I0 NE Hrk R0).
        * intros Hs. destruct (BR k0 I0) as (_ & _ & _ & _ & R5). pose proof (STI a Hs). lia.
      +  
        pose proof (INL' _ (LibBlkMap.bmap_In _ _ _ _ Lb)) as Ib.
        split; [| split].
        * intros (k & Hk & Hrk). destruct (GzRefileMachSU.lrems_bmap _ _ _ _ LR ND Hk) as (x & Hx & Hm).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Hm) as KinL.
           
          assert (KL' : In k LBL').
          { destruct (KL k KinL) as [K|K]; [exact K|]. exfalso. exact (APART x k a Hx Hm Hrk (K a Hrk)). }
           
          assert (XIN : In x (map fst (d_blocks d))) by exact (GzRefileMachSU.bmap_some_in _ _ _ _ Hm).
          assert (XF : ~ In x Fl) by (intros H; exact (Hx (INC x H))).
          assert (XR' : In x (map fst (LibBlkMap.brems Fl (d_blocks d)))) by exact (GzRefileMachSU.brems_keep_in _ _ _ XIN XF).
          assert (XNB : ~ In x (map fst nb)).
          { intros H. rewrite DB, map_app in NDB. exact (ZliftSRefileP.rf_nodup_app_disj _ _ x NDB H XR'). }
          assert (LK : ZHooksD.blk_lookup x (d_blocks d') = ZHooksD.blk_lookup x (d_blocks d)).
          { rewrite DB, (ZliftSRefileP.rf_lookup_app_notin x nb _ XNB). apply GzRefileMachSU.lookup_brems. exact XF. }
          assert (Hm' : LibBlkMap.bmap (d_blocks d') LBL' x = Some k)
            by exact (GzCallConcU.gzc_bmap_keepU _ _ _ _ x k LR LBR' NDL' Hm LK KL').
          assert (NE : blk_id kb <> blk_id k).
          { eapply GzRefileMachSU.bmap_ids_apart; [exact NDB| exact NDL'| exact Lb| exact Hm'|]. exact (BX b x Hb XIN Hx). }
          exact (DJ' kb k a Ib (INL' _ KL') NE Hr Hrk).
        * intros (k & Hk & Hrk).
          assert (NE : blk_id k <> blk_id kb)
            by exact (GzArmCallSUf.nodup_app_ids _ _ _ _ NDH' (INA _ Hk) (LibBlkMap.bmap_In _ _ _ _ Lb)).
          exact (DJ' k kb a (in_or_app _ _ _ (or_introl (INA _ Hk))) Ib NE Hrk Hr).
        * exact (NOTSTAT kb Ib Hr).
  Qed.
End GzRefileMachBufU.
