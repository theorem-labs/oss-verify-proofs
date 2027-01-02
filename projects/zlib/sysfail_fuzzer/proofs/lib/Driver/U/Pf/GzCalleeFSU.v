(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD VmRep KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap LibBlkMapKeep GzMallocCalleeS
  GzCloseCalleeS GzCalleeFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP ZliftSKitP ZliftReplayZA ZliftReplayZF SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE RF_mallocE RF_freeE RDriver_facts TrampMallocSiteSU GzCallConcU DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocKit_B.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzMallocCalleeSU GzFreeCalleeSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.

Section CalleeFU.
  Context {rc : runConstT}.

  Theorem malloc_spec_zSUF :
    @GzCalleeFS.malloc_spec_zS_stmtF rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      AddrUS.f_tramp_malloc RMalloc_iface.RMALLOC_STACK.
  Proof using Type.
    unfold GzCalleeFS.malloc_spec_zS_stmtF.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL n
           lo B HA0 HN PRE.
    destruct PRE as (Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (IMH : AddrUS.img_hi <= ATOP) by (eapply Z.le_trans; [| exact AL]; apply Z.leb_le; vm_compute; reflexivity).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2^64) in RSP.
     
    pose proof HSCH as HSCH'. unfold GzCallConcU.gzc_sched_repU, SchedRepSU.sched_repSU, VmRep.aef_cells in HSCH'.
    destruct HSCH' as (SC1 & SC2 & SC3 & (rest & RL & SC4)).
    assert (TS : TrampMallocSiteSU.tm_schedU m (DState.d_sched32 d) (DState.d_alloc_n d)
                   (DslState.sched_ext (DState.d_cfg d))).
    { unfold TrampMallocSiteSU.tm_schedU.
      split; [exact SC1|]. split; [exact SC2|]. split; [exact SC3|]. split; [exists rest; exact SC4|].
      split; [lia|]. split; [lia|]. exact (sched_ext_okU _ HCFG). }
    pose proof (malloc_runU ZHooksD.G0 d n) as RUN.
    destruct (DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d)) eqn:AB.
    -  
      apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                      (fun hk => ZHooksS.gh_malloc hk n) d None _ st _ _ RUN)).
      cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
      refine (TrampMallocSiteSU.tramp_malloc_deny_siteU ra sp gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4
                a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (DState.d_sched32 d) (DState.d_alloc_n d)
                (DslState.sched_ext (DState.d_cfg d)) lo (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) _ _ _ [] _ d st _
                TS AB HSTK _ _ eq_refl HERR HMI _).
      + unfold RMalloc_iface.RMALLOC_STACK in HLOD. lia.
      + clear - HATL IMH. lia.
      + intros m' y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU WM MI' ST' NC' ERR'.
        cbn [ZHooksD.replayD].
        apply ZcLift.implMD_modify_l. apply implM_ret. apply evt_done.
        split; [| reflexivity].
        set (W := TrampMallocSiteSU.tm_windowU sp (Z_to_bv 64 RMallocRep.RATP)) in *.
        pose proof (magree_of_munch psegsUS W m m' MU WM) as AG.
        unfold RMalloc_iface.RMALLOC_STACK in HLOD.
         
        assert (HR1 : RMalloc_iface.RHEAP st (LB ++ LBL) m').
        { apply (RMalloc_ifaceP.RHEAP_frame_proof st (LB ++ LBL) m m' W HR0 MU WM).
          unfold W, TrampMallocSiteSU.tm_windowU. constructor; [left; cbn [fst snd]; clear - HLOD HATL; lia|].
          constructor.
          - right; left. cbn [fst snd]. unfold DUSImg.PAEF_BLOCK.
            unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
          - constructor; [| constructor].
            right; left. cbn [fst snd].
            unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP.
            unfold RMallocRep.RATP. rewrite unsigned_lit by lia. lia. }
        assert (AUX1 : RMallocTree.rauxv_ok m' B).
        { apply (RMallocTree.rauxv_ok_frame m m' B W HAUX MU WM).
          unfold W, TrampMallocSiteSU.tm_windowU. constructor; [cbn [fst snd]; split; [clear - HSPB; lia| right; unfold DUSImg.RAUXV_CELL; lia]|].
          constructor; [cbn [fst snd]; unfold DUSImg.PAEF_BLOCK, DUSImg.RAUXV_CELL; split; lia|].
          constructor; [| constructor].
          cbn [fst snd]. unfold RMallocRep.RATP, DUSImg.RAUXV_CELL. rewrite unsigned_lit by lia. split; lia. }
        exists y0, y1, y2, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, F, fc, m', LBL, 0.
        split; [reflexivity|].
        split.
        { unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
          refine (conj (conj MI' (conj ST' (conj AUX1 (conj HR1 (conj HL0 (conj _ (conj _ (conj _ (conj _ _)))))))))
                       (conj (conj HFRM HBRK) (conj HND _))).
          -  
            unfold GzCallConcU.gzc_rpresU, USpPres.rpres. intros a Ha Hcl Hx. apply AG; [exact Ha|].
            assert (NX : ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU (Z_to_bv 64 RMallocRep.RATP) a)
              by (intros HX; apply Hx; right; exact HX).
            unfold GzCallP.gz_xsys, GzCallConcU.gzc_sched_fpU, SchedRepSU.sched_fpSU in NX.
            unfold W, TrampMallocSiteSU.tm_windowU. cbn [outside fst snd].
            split; [| split; [| split; [| exact I]]].
            + destruct Hcl as [Hc|[(Hc1 & _)|(k & Hk & Hr)]]; [clear - Hc; lia| clear - Hc1 IMH HATL HLOD; lia|].
              pose proof (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HR0 Hk) as (_ & _ & KB).
              clear - Hr KB HATL HLOD. lia.
            + intros HIN. apply NX. right. right. left. clear - HIN. lia.
            + intros HIN. apply NX. right. left. exact HIN.
          -  
            eapply SysCellsP.sys_cells_magree; [exact AG| | exact HSYS]. intros a Ha.
            unfold W, TrampMallocSiteSU.tm_windowU. cbn [outside fst snd].
            split; [unfold PLAN_TAB, SYS_END in Ha; clear - Ha IMH AL HATL HLOD; lia|].
            split; [unfold PLAN_TAB, SYS_END, DUSImg.PAEF_BLOCK in *; clear - Ha; lia|].
            split; [clear - Ha HSEP3; lia| exact I].
          -  
            exact ERR'.
          -  
            unfold GzCallConcU.gzc_sched_repU, SchedRepSU.sched_repSU, VmRep.aef_cells.
            split; [eapply rw_cells_transport; [exact SC1| exact MU| exact WM|]|].
            { unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from cells_size csize Nat.add fst snd].
              unfold errno_addr, DUSImg.PAEF_BLOCK, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
              rewrite unsigned_lit by lia. lit_normU.
              clear - HSEP3 HLOD HATL IMH AL; lia. }
            split; [exact NC'|].
            split; [eapply rw_cells_transport; [exact SC3| exact MU| exact WM|]|].
            { unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from cells_size csize Nat.add fst snd].
              unfold errno_addr, DUSImg.PAEF_BLOCK, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
              rewrite unsigned_lit by lia. lit_normU.
              clear - HSEP3 HLOD HATL IMH AL; lia. }
            exists rest. split; [exact RL|].
            eapply rw_cells_transport; [exact SC4| exact MU| exact WM|].
            unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from fst snd].
            unfold errno_addr, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
            rewrite unsigned_lit by lia. lit_normU.
            clear - HSEP3 HLOD HATL IMH AL; lia.
          -  
            intros k Hk. left. exact Hk.
          -  
            unfold GzCallP.gz_ids_ok in *. destruct HIDS as [HID1 HID2]. split; [| exact HID2].
            rewrite Forall_forall in *. intros x Hx. pose proof (HID1 x Hx) as Hlt. cbn.
            rewrite m32_smallU by lia. lia. }
        split; [reflexivity|]. split; [reflexivity|]. reflexivity.
    -  
      apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                      (fun hk => ZHooksS.gh_malloc hk n) d _ _ st _ _ RUN)).
      cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
      refine (TrampMallocSiteSU.tramp_malloc_grant_siteU RF_mallocE.rmalloc_spec_e ra sp gp (Z_to_bv 64 RMallocRep.RATP)
                t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                (DState.d_sched32 d) (DState.d_alloc_n d) (DslState.sched_ext (DState.d_cfg d)) n lo B
                (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) st (LB ++ LBL) _ _ _ (Z.to_N (DState.d_alloc_n d)) [] _ d _
                TS AB HR0 HAUX HSPB HSTK HATL HLOD _ eq_refl HERR HMI _ HN _).
      + clear - HATL IMH. lia.
      + rewrite <- HA0. symmetry. apply Z_to_bv_bv_unsigned.
      + intros m1 p s' ms' MU WM NC1 HPOST.
        cbn [ZHooksD.replayD].
        apply ZcLift.implMD_modify_l. apply implM_ret. apply evt_done.
        destruct HPOST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & errv'
                           & Ems & MI3 & ST3 & ERR3 & AUX3 & PRES & FA & SO & RES & ERRE & BRK').
        destruct RES as (A & junk & EA0 & RR & RH3 & CB3 & _).
        subst ms' ua0.
        split; [| reflexivity].
        set (W := TrampMallocSiteSU.tm_windowU sp (Z_to_bv 64 RMallocRep.RATP)) in *.
        pose proof (magree_of_munch psegsUS W m m1 MU WM) as AG.
        assert (AG2 : magree psegsUS (RMalloc_iface.rclient_addr (LB ++ LBL) (bv_unsigned sp)) m1 m3) by exact PRES.
        unfold RMalloc_iface.RMALLOC_STACK in HLOD.
         
        assert (ERRV : errv' = Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))).
        { destruct ERRE as [E|[HU _]]; [exact E| exfalso; exact (HBRK HU)]. }
        subst errv'.
        destruct HIDS as [HID1 HID2].
        pose proof (ids_ok_consU (DState.d_blocks d) (DState.d_alloc_n d) (p, n) HAN0 ltac:(lia) HID1 HID2) as IDS.
        exists u0, u1, u2, ua1, ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, F, fc, m3, ((p, A, n) :: LBL), A.
        split; [reflexivity|].
        split.
        { unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
          refine (conj (conj MI3 (conj ST3 (conj AUX3 (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))
                       (conj (conj HFRM (BRK' HBRK)) (conj _ _))).
          -  
            eapply RMalloc_iface.RHEAP_perm; [exact RH3| apply Permutation_middle].
          -  
            change (LibBlkMap.lbl_rel ((Z.to_N (DState.d_alloc_n d), (p, n)) :: DState.d_blocks d) ((p, A, n) :: LBL)).
            split; [reflexivity|]. split; [reflexivity| exact HL0].
          -  
            unfold GzCallConcU.gzc_rpresU, USpPres.rpres. intros a Ha Hcl Hx.
            destruct (AG2 a Ha Hcl) as [E2 V2].
            assert (OW : outside W a).
            { assert (NX : ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU (Z_to_bv 64 RMallocRep.RATP) a)
                by (intros HX; apply Hx; right; exact HX).
              unfold GzCallP.gz_xsys, GzCallConcU.gzc_sched_fpU, SchedRepSU.sched_fpSU in NX.
              unfold W, TrampMallocSiteSU.tm_windowU. cbn [outside fst snd].
              split; [| split; [| split; [| exact I]]].
              + destruct Hcl as [Hc|[(Hc1 & _)|(k & Hk & Hr)]]; [clear - Hc; lia| clear - Hc1 IMH HATL HLOD; lia|].
                pose proof (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HR0 Hk) as (_ & _ & KB).
                clear - Hr KB HATL HLOD. lia.
              + intros HIN. apply NX. right. right. left. clear - HIN. lia.
              + intros HIN. apply NX. right. left. exact HIN. }
            destruct (AG a Ha OW) as [E1 V1]. split; [congruence| auto].
          -  
            eapply SysCellsP.sys_cells_magree; [exact AG2| |].
            { intros a Ha. right. left. unfold PLAN_TAB, SYS_END in Ha. split; [clear - Ha; lia|].
              unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO,
                RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. clear - Ha; lia. }
            eapply SysCellsP.sys_cells_magree; [exact AG| | exact HSYS]. intros a Ha.
            unfold W, TrampMallocSiteSU.tm_windowU. cbn [outside fst snd].
            split; [unfold PLAN_TAB, SYS_END in Ha; clear - Ha IMH AL HATL HLOD; lia|].
            split; [unfold PLAN_TAB, SYS_END, DUSImg.PAEF_BLOCK in *; clear - Ha; lia|].
            split; [clear - Ha HSEP3; lia| exact I].
          -  
            exact ERR3.
          -  
            eapply SchedRepSU.sched_repSU_magree; [exact AG2| |].
            { intros a Ha. right. left. unfold SchedRepSU.sched_fpSU, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in Ha.
              split; [clear - Ha; lia|].
              unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO,
                RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. clear - Ha; lia. }
            unfold SchedRepSU.sched_repSU, VmRep.aef_cells.
            split; [eapply rw_cells_transport; [exact SC1| exact MU| exact WM|]|].
            { unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from cells_size csize Nat.add fst snd].
              unfold errno_addr, DUSImg.PAEF_BLOCK, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
              rewrite unsigned_lit by lia. lit_normU.
              clear - HSEP3 HLOD HATL IMH AL; lia. }
            split; [exact NC1|].
            split; [eapply rw_cells_transport; [exact SC3| exact MU| exact WM|]|].
            { unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from cells_size csize Nat.add fst snd].
              unfold errno_addr, DUSImg.PAEF_BLOCK, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
              rewrite unsigned_lit by lia. lit_normU.
              clear - HSEP3 HLOD HATL IMH AL; lia. }
            exists rest. split; [exact RL|].
            eapply rw_cells_transport; [exact SC4| exact MU| exact WM|].
            unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from fst snd].
            unfold errno_addr, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
            rewrite unsigned_lit by lia. lit_normU.
            clear - HSEP3 HLOD HATL IMH AL; lia.
          -  
            intros k Hk. left. right. exact Hk.
          -  
            exact (proj2 IDS).
          - exact IDS. }
         
        split; [reflexivity|].
        exists (p, A, n), junk.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact CB3.
  Qed.

  Theorem free_spec_zSUF :
    @GzCalleeFS.free_spec_zS_stmtF rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      RMalloc_iface.RFREE_SYM RMalloc_iface.RFREE_STACK.
  Proof using Type.
    unfold GzCalleeFS.free_spec_zS_stmtF.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL b k
           lo B IL BM A0 PRE.
    destruct PRE as (Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
    pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ HL0 BM) as Hlk.
    apply (free_implMU d st _ _ b (blk_id k) (blk_size k) Hlk).
    pose proof (LibBlkMap.bmap_In _ _ _ _ BM) as HkL.
    assert (HkR : RMalloc_iface.rblock_range (blk_addr k) (blk_size k))
      by (apply (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k HR0); apply in_or_app; right; exact HkL).
    unfold RMalloc_iface.rblock_range in HkR.
    destruct k as [[pid A] n]. cbn [blk_id blk_addr blk_size fst snd] in *.
    pose proof (@ATOP_lo rc) as AL.
     
    eapply implM_mono.
    { apply (RF_freeE.rfree_spec_e ra sp gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st (LB ++ LBL) pid A n lo B
               (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))).
      - exact HR0.
      - apply in_or_app. right. exact HkL.
      - exact HAUX.
      - exact HSPB.
      - exact HSTK.
      - exact HATL.
      - unfold RMalloc_iface.RFREE_STACK in *. lia.
      - exact HERR.
      - exact HMI.
      - reflexivity.
      - rewrite <- A0. symmetry. apply Z_to_bv_bv_unsigned. }
    intros [] s1' ms1 [HPOST HBRK'].
    destruct HPOST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & Ems
                       & MI3 & ST3 & ERR3 & AUX3 & PRES & FA & SO & RH3).
    subst ms1. apply evt_done.
    split; [| reflexivity].
    assert (AG : magree psegsUS (RMalloc_iface.rclient_addr (lb_remove pid (LB ++ LBL)) (bv_unsigned sp)) m m3)
      by exact PRES.
    unfold GzCloseCalleeS.callee_post. cbv beta iota.
    exists u0, u1, u2, ua0, ua1, ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, F, fc, m3,
           (LibBlkMap.lrem b (DState.d_blocks d) LBL).
    split; [reflexivity|].
    destruct (ZliftSKitP.zexit_fields
                (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
                   (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
                (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) as (D1 & D2 & D3 & D4 & D5 & D6 & _).
    assert (EBL : DState.d_blocks (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))
                  = ZHooksD.blk_remove b (DState.d_blocks d)) by reflexivity.
    rewrite EBL in D4. fold (free_dexitU d b) in D1, D2, D3, D4, D5, D6.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR0) as NDI0.
    pose proof NDI0 as NDI. rewrite map_app in NDI.
    assert (NDL : List.NoDup (map blk_id LBL)) by exact (NoDup_app_remove_l _ _ NDI).
    split.
    {  
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      assert (NIB : ~ In pid (map blk_id LB)).
      { intros Hin. assert (Hpl : In pid (map blk_id LBL)) by (change pid with (blk_id (pid, A, n)); apply in_map; exact HkL).
        clear - NDI Hin Hpl. induction LB as [|k' LB IH]; [destruct Hin|]. cbn [map app] in NDI, Hin.
        apply NoDup_cons_iff in NDI. destruct NDI as [NI ND'].
        destruct Hin as [E|Hin]; [apply NI; rewrite E; apply in_or_app; right; exact Hpl| exact (IH ND' Hin)]. }
      assert (ELB : LB ++ LibBlkMap.lrem b (DState.d_blocks d) LBL = lb_remove pid (LB ++ LBL)).
      { rewrite (lrem_lb_removeU b _ LBL (pid, A, n) HL0 NDL BM). cbn [blk_id fst].
        symmetry. exact (lb_remove_app_lU pid LB LBL NIB). }
      refine (conj _ (conj (conj HFRM (HBRK' HBRK)) (conj _ _))).
      - split; [exact MI3|]. split; [exact ST3|]. split; [exact AUX3|].
        split; [rewrite ELB; exact RH3|].
        split; [rewrite D4; exact (LibBlkMap.lbl_rel_rem b _ LBL HL0)|].
        split.
        {  
          unfold USpPres.rpres. intros a Ha Hcl Hx. apply AG; [exact Ha|].
          destruct Hcl as [Hc1|[Hc1|(kb & Hkb & Hr)]]; [left; exact Hc1| right; left; exact Hc1|].
          right. right. exists kb. split; [|exact Hr]. apply In_lb_remove_keepU; [exact Hkb|].
          intros E. apply Hx. left. exists b, (pid, A, n). split; [left; reflexivity|]. split; [exact BM|].
          assert (Ek : kb = (pid, A, n))
            by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kb (pid, A, n) NDI0 Hkb
                         ltac:(apply in_or_app; right; exact HkL)); exact E).
          subst kb. cbn [blk_addr blk_size fst snd] in Hr |- *. exact Hr. }
        split.
        {  
          rewrite D1. cbn [ZHooksS.gs_sys ZHooksS.gs_with ZHooksS.gs0].
          eapply SysCellsP.sys_cells_magree; [exact AG| | exact HSYS]. intros a Ha. right. left.
          unfold PLAN_TAB, SYS_END in Ha. split; [clear - Ha; lia|].
          unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD,
            RMallocRep.RGOT_SSP. clear - Ha; lia. }
        split.
        {  
          rewrite D2. cbn [ZHooksS.gs_errno ZHooksS.gs_with ZHooksS.gs0]. exact ERR3. }
        split.
        {  
          assert (SCH3 : SchedRepSU.sched_repSU m3 d).
          { eapply SchedRepSU.sched_repSU_magree; [exact AG| | exact HSCH]. intros a Ha. right. left.
            unfold SchedRepSU.sched_fpSU, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in Ha. split; [clear - Ha; lia|].
            unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD,
              RMallocRep.RGOT_SSP. clear - Ha; lia. }
          eapply GzCallConcU.gzc_sched_dstateU; [exact SCH3| rewrite D5; reflexivity| rewrite D3; reflexivity|
                                                rewrite D6; reflexivity]. }
         
        intros k' Hk'.
        pose proof (Permutation_in _ (Permutation_sym (LibBlkMap.lrem_perm b _ LBL _ HL0 BM)) Hk') as Hk''.
        destruct Hk'' as [E|Hk'']; [right| left; exact Hk''].
        subst k'. cbn [blk_addr blk_size fst snd]. intros a Ha.
        exists b, (pid, A, n). split; [left; reflexivity|]. split; [exact BM|]. exact Ha.
      - rewrite D4. rewrite <- LibBlkMap.brem_remove. apply LibBlkMap.NoDup_brem. exact HND.
      - unfold GzCallP.gz_ids_ok in *. destruct HIDS as [HID1 HID2]. rewrite D4. split.
        + rewrite D3. cbn [ZHooksS.gs_tick ZHooksS.gs_with ZHooksS.gs0]. rewrite Forall_forall in *. intros x Hx.
          apply HID1. exact (blk_remove_inclU b _ x Hx).
        + rewrite <- LibBlkMap.brem_remove. apply LibBlkMap.NoDup_brem. exact HID2. }
    split; [| exact I].
     
    unfold GzCloseCalleeS.freed_post.
    split; [exact (free_dexit_eqU d b)|].
    split; [intros x; rewrite D4; exact (lookup_blk_removeU b x _ HND)|].
    split.
    { intros k0 Hk0 Hn.
      destruct (Permutation_in _ (Permutation_sym (LibBlkMap.lrem_perm b _ LBL _ HL0 BM)) Hk0) as [E|H]; [| exact H].
      exfalso. apply (Hn b ltac:(left; reflexivity)). rewrite BM. f_equal. exact E. }
    intros x k0 Hx Hm. rewrite D4.
    rewrite (LibBlkMap.bmap_rem b (DState.d_blocks d) LBL x HND ltac:(intros E; apply Hx; left; symmetry; exact E) HL0).
    exact Hm.
  Qed.
End CalleeFU.
