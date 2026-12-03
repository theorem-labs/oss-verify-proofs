(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA LibBlkMapKeepA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzCloseCalleeSA GzFreeStepSA GzFreeRouteKitA
  GzFreeListSA ZliftSKitA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Lemma gzf_lookup_remove_neA : forall (x b : N) (bl : list (N * (aptrA * Z))),
  x <> b -> ZHooksD.blk_lookup x (ZHooksD.blk_remove b bl) = ZHooksD.blk_lookup x bl.
Proof.
  intros x b bl NE. induction bl as [| [i e] bl IH]; cbn [ZHooksD.blk_remove]; [reflexivity|].
  destruct (N.eqb_spec i b) as [Eib | Nib].
  - subst i. cbn [ZHooksD.blk_lookup].
    destruct (N.eqb_spec b x) as [Ebx | _]; [exfalso; exact (NE (eq_sym Ebx)) | reflexivity].
  - cbn [ZHooksD.blk_lookup]. destruct (N.eqb_spec i x); [reflexivity | exact IH].
Qed.

Section GzFreeInstA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.

   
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

  Variable depth : Z.
  Hypothesis fits : ABase.AFREE_STACK <= depth.
  Theorem free_at_depth :
    @GzCloseCalleeSA.free_spec_zSA_stmt rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
      GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS RESV
      depth.
  Proof using fits gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA gzc_aci_errnoA gzc_aci_strerrA gzc_aheap_tp16A gzc_glob_keepH.
    unfold GzCloseCalleeSA.free_spec_zSA_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L RNG m st d
      LB LBL FK b k lo B IDS BK A0 S0L ROW RA4 RAN CP.
    destruct k as [[pm ka] kn].
    pose proof CP as CPx. unfold GzCloseCalleeSA.cpreA in CPx.
    destruct CPx as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                     (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
    destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
    pose proof P15 as P15x. destruct P15x as (FS0 & _ & FI0 & _).
    unfold GzCallA.GZA_PAGE in P9.
    cbn [LibBlkMapA.ab3_addr fst snd] in A0.
    assert (A0' : a0 = Z_to_bv 64 ka) by (rewrite <- A0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0. clear A0.
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ BK) as IK.
    assert (INB : In (GzCallA.to_ablockS (pm, ka, kn)) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IK).
     
    apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
                    (fun hk => ZHooksS.gh_free hk b) d tt
                    (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                       (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]) st _ _
                    eq_refl)).
    cbn [ZHooksS.gs_log rev app].
    eapply (GzFreeStepSA.gz_free_stepA AI RESV L RNG ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 ka) a1 a2 a3 a4 a5 a6 a7 s2 s3
              s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d (GzCallA.gz_blocksA LB LBL FK) b pm kn ka kn lo []).
    - exact (LibBlkMapKeepA.bmapA_lookup _ _ _ _ P2 BK).
    - exact P1.
    - exact INB.
    - exact P10.
    - exact ST0.
    - clear - P9. lia.
    - clear - LD fits. lia.
    - exact Y1.
    - reflexivity.
    - exact Y12.
    - exact S0L.
    - exact ROW.
    - exact FS0.
    - exact RA4.
    - exact RAN.
    - exact Y2.
    - intros st' RNG' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' FPK SOE MI' ST' HPR HA'.
      cbn [ZHooksD.replayD].
      match goal with |- ImplA.implMDA ?R _ ?s ?Q0 ?ms0 =>
        change (ExecF.evtF psegsAS R
                  (Q0 (tt, ZliftSKitP.zexit
                             (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                                (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
                             (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) s R) ms0)
      end.
      rewrite GzFreeRouteKitA.zexit_blocksA.
      apply ExecF.evtF_done.
       
      pose proof (GzFreeListSA.lb_remove_lremS (DState.d_blocks d) LBL b (pm, ka, kn) LB FK P2 BK
                    ltac:(eapply AMalloc_iface.AI_hb_ids; exact P1)) as ELB.
      cbn [fst] in ELB. rewrite ELB in HA'.
       
      hnf.
      exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m',
        (LibBlkMapA.lremA b (DState.d_blocks d) LBL).
      split; [reflexivity|].
      split.
      + exact (GzFreeRouteKitA.gz_free_callpostA AI (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
                 GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
                 GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
                 GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS
                 ltac:(eapply GzCallInstSA.gzc_sys_pre_lawA; eassumption)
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
                 ltac:(eapply GzCallInstSA.gzc_rauxv_keepA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_sched_keepA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_sys_keepA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_errno_keepA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_rt_heapA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_glob_keepA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_stksh_keepA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_apres_transA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_apres_monoA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_apres_dropA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_apres_of_presA; eassumption)
                 ltac:(eapply GzCallInstSA.gzc_sched_blocksA; eassumption)
                 depth 0 0 L RNG RNG' m m m' m' st st' d LB LBL FK ra sp tp fc lo B
                 (GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) [b]) [] [] b pm ka kn
                 ltac:(unfold ABase.AFREE_STACK in fits; lia) CP BK
                 ltac:(intros a Ha; unfold GzStateBlkA.gz_blks_fpA; exists b, (pm, ka, kn);
                       split; [left; reflexivity | split; [exact BK | exact Ha]])
                 ltac:(apply Frame.munch_refl) ltac:(apply Frame.wmono_refl)
                 ltac:(unfold GzCallA.gz_wr_okA; apply Forall_nil) (Forall_nil _) P1 FPK
                 ltac:(rewrite Z.sub_0_r; exact HPR) HA' ltac:(apply Frame.munch_refl) ltac:(apply Frame.wmono_refl)
                 ltac:(unfold GzCallA.gz_wr_okA; apply Forall_nil) (Forall_nil _) MI' ST').
      + split; [| exact I].
         
        assert (EBk : forall (dd : DSA) X, DState.d_blocks (DState.sd_blocks dd X) = X)
          by (intros dd X; destruct dd; reflexivity).
        split; [rewrite EBk; reflexivity|].
        split.
        { intros x. rewrite EBk. cbn [existsb]. rewrite Bool.orb_false_r.
          destruct (N.eqb_spec x b) as [-> | NE].
          - exact (GzFreeRouteKitA.blk_lookup_remove_noneA b _ P3).
          - exact (gzf_lookup_remove_neA x b _ NE). }
        split.
        * intros k Hk NB.
          assert (PK : In k ((pm, ka, kn) :: LibBlkMapA.lremA b (DState.d_blocks d) LBL)).
          { eapply Permutation_in;
              [apply Permutation_sym; exact (LibBlkMapA.lremA_perm b (DState.d_blocks d) LBL (pm, ka, kn) P2 BK)
              | exact Hk]. }
          destruct PK as [E | PK]; [| exact PK].
          exfalso. apply (NB b (or_introl eq_refl)). rewrite BK, E; reflexivity.
        * intros x k NX Lk. rewrite EBk.
          rewrite (LibBlkMapA.bmapA_rem b (DState.d_blocks d) LBL x P3
                     ltac:(intros E; apply NX; left; symmetry; exact E) P2).
          exact Lk.
  Qed.
End GzFreeInstA.
