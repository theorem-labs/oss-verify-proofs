(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsGen ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS GzHinvMsgP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts GzRunS ZHooksS GzqS GzqM GzqLeaf GzqRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzRepsCFrame GzHandleSU GzHinvMsgSU GzClearerrSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf GzRefileMachSU HStoreKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A56_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A56_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A56.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma mf_zexit_h56 : forall (d d' : DS) hs, ZliftSExitP.zexit_shape d d' -> d_alloc_n d' = d_alloc_n d ->
  d_pc d <= d_fe d -> mf 0 d (sd_h d' hs).
Proof.
  intros d d' hs ZX A P. unfold ZliftSExitP.zexit_shape in ZX. rewrite ZX. destruct d.
  constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma cells_size_C4_56 : forall w, Z.of_nat (cells_size [C4 w]) = 4.
Proof. intros w. reflexivity. Qed.

 
Lemma gz_runU_emep56 : forall n e msg eo pa g,
  GzBoundS.gz_runU n g -> GzBoundS.gz_runU n (GzHinvMsgP.gz_emep e msg eo pa g).
Proof. intros n e msg eo pa g H. destruct g. exact H. Qed.

Section Arm56SU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis Z56S : zstepS 56%N = ArmsGzqS.op_gz_clearerr raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK56S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 56%N.
  Hypothesis BKK56S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 56%N.
   
  Hypothesis GZCLR : @GzClearerrSU.gzclearerr_stmtSU rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                       GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                       GzCallConcU.gzc_prelro0U LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Hypothesis GZHM : GzHinvMsgSU.GZ_HINV_ERRMSG DUSImg.psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                      GzRepsC.gz_whinvC.

  Theorem clr_SU_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 56%N.
  Proof using GZCLR GZHM HGET0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE TW Z56S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((56 =? 27)%N) with false. change ((28 <=? 56)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))) | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z56S. unfold ArmsGzqS.op_gz_clearerr, ArmsGzqS.gzq_handle.
    rewrite <- SU56_ENTRY_arm.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (SPA : ATOP <= SPD) by (unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia).
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; lia).
    assert (SPDB : 0 <= SPD /\ SPD + 352 <= 2^64)
      by (clear - ALO ARS ATR AB47 AL; unfold SPD, ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in *; lia).
     
    apply PA_fr_lib.implM_prefix'. apply su56_s0. apply evt_done.
    apply ZcLift.implMD_assoc_l.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ SPD);
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia) | reflexivity
              | (match goal with |- ?G => idtac "SU56_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even SU56_RET_HGET) by (unfold SU56_RET_HGET; cbn; lia).
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    pose proof MC as (LA0 & LBL0 & _ & _ & WF0 & _).
    pose proof (vw_cur _ WF0) as CUR0.
    assert (MF2 : mf 0 d d2) by (apply HStoreKitSU.mf_sd_pc37U; destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia).
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (OB2 : d_out_bytes d2 = d_out_bytes d) by (unfold d2; destruct d; reflexivity).
    assert (PC2 : d_pc d2 <= d_fe d2) by (unfold d2; destruct d; cbn in *; destruct (Z.ltb_spec d_pc d_fe); lia).
    assert (SV2 : rw_cells psegsUS m2 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (SU_A37_proof.cells_size_map_C8L sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2|].
      rewrite CS. cbn [disjoint_from]. unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF. lia. }
    assert (LOC2 : rw_cells psegsUS m2 SPD [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2|].
      cbn [cells_size csize disjoint_from]. unfold SPD, SU_V_OFF, SU_DS_FRAME. lia. }
    assert (PRA2 : presSU F (winArmSU F) m m2) by (eapply SU_A37_proof.presSU_monoG; [exact PR2| intros q X; left; exact X]).
    destruct w as [[slot e]|].
    -  
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
      set (pv := nthN slot (pws c) 0) in *.
      destruct (proj1 (MemInvSUc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & BRK2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                         & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
      destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      assert (EN : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
      assert (EIN : In e (d_h d2)).
      { rewrite <- EN. rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF2). lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
      pose proof (KG slot g SL HPG2) as (HREP & HHI & HIH).
      change (pws c2) with (pws c) in HREP, HHI, HIH. fold pv in HREP, HHI, HIH.
       
      cbv iota. rewrite HPG. rewrite bindD_retD. cbv iota zeta.
      assert (DI2 : dinv d2) by (unfold d2; destruct d; destruct DI; constructor; cbn in *; assumption).
       
      pose proof (HStoreKitSU.gzrep_cells37U GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2 _ pv g HREP)
        as (CM & CS & CW & CE & (ma0 & CMSG) & BIS & PP0 & P248 & GRG & GMODE).
      destruct BIS as (k0 & Hk0 & HA0 & Hn0).
      assert (K0L : In k0 LBL2) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
      assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
      assert (PTR : GzHandleSU.gz_ptrU pv).
      { split; [lia|]. rewrite <- HA0. Z.div_mod_to_equations. lia. }
      assert (PVA : pv + 248 <= ATOP) by lia.
      assert (LOC2X : GzLocaleP.LOCALE_OK psegsUS m2 (Z_to_bv 64 RATP)).
      { assert (EXK2 : ExitKitUS.exit_kitSU m2).
        { eapply ExitKitUS.exit_kitSU_munch; [exact MU2| exact WM2| | exact EXK].
          intros a Ha. destruct (ExitKitUS.exit_kit_cells_imgSU a Ha) as (H1 & _).
          cbn [outside]. pose proof (@ATOP_range rc) as AR.
          unfold SPD, SU_V_OFF, SU_DS_FRAME, ATOP_MIN, ATOP_MAX in *. split; [lia| split; [lia| exact I]]. }
        exact (proj2 (proj2 EXK2)). }
       
      apply PA_fr_lib.implM_prefix'.
      eapply (su56_s1 _ pv m2 FR fc); [exact A0R| intros PZ; exfalso; lia|]. intros PNZ.
      apply evt_done.
       
      assert (RMT : d_alloc_n d2 + GzClearerrSU.GZCLEARERR_TICKS_SU < 2^31).
      { unfold GzClearerrSU.GZCLEARERR_TICKS_SU. destruct ROOM as (_ & RM1 & _). unfold ARM_TICKS_MAX in RM1.
        change (d_alloc_n d2) with (d_alloc_n d). lia. }
      assert (RAE : bv_unsigned (Z_to_bv 64 SU56_RET_CLR) mod 2 = 0) by (unfold SU56_RET_CLR; vm_compute; reflexivity).
       
      assert (RMS0 : 0 <= GzClearerrSU.GZCLEARERR_STACK_SU) by (clear; unfold GzClearerrSU.GZCLEARERR_STACK_SU; lia).
      assert (RMS1 : ac_lo F + GzClearerrSU.GZCLEARERR_STACK_SU <= ac_sp F - SU_DS_FRAME)
        by (clear - ARS; unfold GzClearerrSU.GZCLEARERR_STACK_SU, ARM_STACK_SU, SU_DS_FRAME in *; lia).
      assert (RMS2 : SPD <= GzArmCallSU.gzarm_spU F) by (unfold GzArmCallSU.gzarm_spU, SPD; apply Z.le_refl).
      assert (RMS3 : 0 <= GzClearerrSU.GZCLEARERR_TICKS_SU <= ARM_TICKS_MAX)
        by (clear; unfold GzClearerrSU.GZCLEARERR_TICKS_SU, ARM_TICKS_MAX; lia).
      pose proof (GzArmCallSU.minv_gz_call_pre_roomU librep hp F d2 st m2 c2 LA2 LBL2 SPD
                    GzClearerrSU.GZCLEARERR_STACK_SU GzClearerrSU.GZCLEARERR_TICKS_SU (Z_to_bv 64 SU56_RET_CLR) fc
                    AOK NL2 LR2 LR_BLKS DI2 RMT) as PRE0.
      pose proof (LR_BLKS m2 _ (pws c2) LA2 LBL2 LR2) as (PB2 & LBR2).
      assert (ND2 : List.NoDup (map fst (d_blocks d2))) by (pose proof (di_ids _ DI2) as [_ X]; exact X).
      assert (NB2 : List.NoDup (map blk_id LBL2)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as NDA. rewrite !map_app in NDA.
        exact (HStoreKitSU.nodup_app_r37U _ _ (HStoreKitSU.nodup_app_r37U _ _ NDA)). }
      pose proof (GzInHeapS.gz_in_heap_slotS d2 [] LBL2 slot g HPG2 ND2 PB2 LBR2 NB2) as GIH.
      cbn [app] in GIH.
      assert (MSGOK : GzStateS.gz_err g = Z_MEM_ERROR -> GzStateS.gz_msg g = GzStateS.GzNoMsg).
      { intros EM. destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          _ & _ & _ & _ & _ & _ & _ & (_ & _ & MOK & _) & _).
        unfold GzStateP.msg_ok in MOK. destruct (GzStateS.gz_msg g) as [|b s]; [reflexivity|].
        destruct MOK as (NE & _). contradiction (NE EM). }
      pose proof (GzqRun.gzclearerr_run_nowf ZHooksD.G0 g _ MSGOK (Permutation_refl _)) as RUN.
      destruct (RUN (ZHooksS.gs0 d2)) as (ga1 & gs1 & es1 & RR1 & LG1 & SC1 & CF1 & EV1 & TK1 & NT1 & RQ1 & PK1 & REL1).
      eapply implMD_bind.
      { eapply (ZliftSRefileP.zliftS_refile_nowf raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzqM.gzclearerr_hm hk g) (fun g1 => g1) (GzqRun.gzclearerr_rel g) 0 0 d2 slot g st).
        - exact RUN.
        - intros a kept [P _]. exact P.
        - exact HPG2.
        - exact PB2.
        - exact ND2.
        - pose proof (di_ids _ DI2) as [X _]. first [exact X | (unfold ids_ok in X; exact X)].
        - pose proof (vw_alloc_n _ WF2). lia.
        - destruct ROOM as (_ & RMx & _). unfold ARM_TICKS_MAX in RMx. change (d_alloc_n d2) with (d_alloc_n d). lia.
        - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsUS _ ZHooksD.G0 _ d2 ga1 gs1 st); [exact RR1|].
          change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzqM.gzclearerr_hm hk g) d2)
            with (GzqLeaf.gzclearerr_z g d2).
          unfold SU_GQ_CLR.
          eapply GZCLR; [ rewrite unsigned_lit; [reflexivity| lia] | exact PTR | exact HREP | exact GIH | ].
          apply PRE0; first [ exact SPD16 | exact RAE | exact FRM | exact LOC2X | exact RMS0 | exact RMS1 | exact RMS2
                            | exact RMS3 ]. }
      cbv beta. intros g1 d3 st3 ms3 ((POST & ER1 & ZX & TK & SO & EZ3) & RF).
      unfold GzClearerrSU.gzclearerr_postSU in POST.
      destruct POST as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & u14 & m3 & LBL3 & -> &
                        GPOST & GREP3 & GIH3 & LK3 & KB3 & KO3 & KM3).
      cbn [fst snd] in ER1, ZX, TK, SO, EZ3. subst ga1.
      destruct REL1 as (PB1 & G1E).
      assert (TKE : d_alloc_n d3 = d_alloc_n d2).
      { pose proof (vw_alloc_n _ WF2) as WA2'. pose proof ROOM as (_ & RMy & _). unfold ARM_TICKS_MAX in RMy.
        change (d_alloc_n d) with (d_alloc_n d2) in RMy.
        rewrite TK, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        assert (NZ : GzRunS.gz_ntick es1 = 0%nat) by lia.
        rewrite NZ. reflexivity. }
      assert (TKR : 0 <= d_alloc_n d3 < 2^31).
      { rewrite TKE. destruct ROOM as (_ & RM1 & _). unfold ARM_TICKS_MAX in RM1. change (d_alloc_n d2) with (d_alloc_n d).
        pose proof (vw_alloc_n _ WF2) as WA2. change (d_alloc_n d2) with (d_alloc_n d) in WA2. lia. }
      assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d2) LBL2) pv g a -> in_block LBL2 a).
      { intros a [Ha|(b & k & _ & _ & Hk & Hr)].
        - exists k0. split; [exact K0L| clear - Ha HA0 Hn0; lia].
        - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
      assert (ZXU : GzArmCallSU.zlift_exitU d2 d3) by exact ZX.
      pose proof (GzArmCallSUf.minv_of_gz_call_postU hp F d2 d3 st st3 m2 m3 c2 LA2 LBL2 LBL3 _ SPD _
                    AOK ltac:(unfold GzArmCallSU.gzarm_spU, SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia) NL2 GPOST XIN ZXU TKR SO)
        as (NL3 & PRA3 & MAG3 & FC3 & ND3 & IDS3).
       
      unfold ZArmsGen.hstore.
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
      set (d4 := sd_h d3 (set_nthN slot (d_h d3) HE4)).
      cbn [fst snd] in RF.
      pose proof RF as (Fr & nb & INC & DB & DH3 & PERM3 & ND3' & NBF).
      pose proof GPOST as (DP3 & XP3 & NDB3 & IDB3).
      pose proof DP3 as (MI3 & STK3 & RAUX3 & RH3 & LBR3 & RP3 & SYS3 & ERR3 & SCH3 & KL3).
      assert (NB3 : List.NoDup (map blk_id LBL3)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH3) as NDA. rewrite !map_app in NDA.
        exact (HStoreKitSU.nodup_app_r37U _ _ NDA). }
      destruct (ZliftSRefileP.refile_lbl d2 d3 Fr nb LBL2 LBL3 DB LBR2 LBR3 ND2 NDB3 NB3 LK3) as (NL & ELBL & LRNL).
      assert (SELF2 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d2) LBL2) (GzStateS.gz_self g) pv 248).
      { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          SB & _). exact SB. }
      destruct (GzRefileMachSU.refile_machU hp F d2 d3 st st3 m2 m3 c2 LA2 LBL2 LBL3 SPD fc slot g g1 0
                  AOK ltac:(unfold GzArmCallSU.gzarm_spU, SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia) NL2 GPOST SL HPG2 SELF2 PB2 ND2
                  LBR2 RF) as (M2 & M3).
      assert (GV : GzqS.gz_valid g = true).
      { unfold GzqS.gz_valid. destruct GMODE as [E|E]; rewrite E; reflexivity. }
      assert (G1F : g1 = GzHinvMsgP.gz_emep Z_OK GzStateS.GzNoMsg
                           (if GzStateS.gz_mode g =? GzStateS.GZ_READ then 0 else GzStateS.gz_eof g)
                           (if GzStateS.gz_mode g =? GzStateS.GZ_READ then 0 else GzStateS.gz_past g) g).
      { rewrite G1E, <- GzHinvMsgP.gz_clearerr_emep. unfold GzqS.gz_clearerr_m. rewrite GV.
        unfold GzqS.gz_clearerr_eof. cbn [GzStateS.gz_error_m]. reflexivity. }
      assert (HINV4 : GzStateP.gz_handle_inv psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC
                        m3 (LibBlkMap.bmap (d_blocks d4) LBL3) pv g1).
      { change (d_blocks d4) with (d_blocks d3).
        rewrite G1F. rewrite G1F in GREP3, KM3, KO3.
        apply (GZHM m2 m3 (LibBlkMap.bmap (d_blocks d2) LBL2) (LibBlkMap.bmap (d_blocks d3) LBL3) pv g);
          [exact (conj HREP (conj HHI HIH)) | left; reflexivity | | intros _; reflexivity | intros RD; rewrite RD; left; reflexivity
          | exact KM3 | exact KB3 | exact KO3 | exact GREP3].
        intros RD. rewrite RD. cbn. split; left; reflexivity. }
      pose proof (f_equal d_t ZX) as DT3. pose proof (f_equal d_arena ZX) as DA3. pose proof (f_equal d_h ZX) as DHX.
      pose proof (f_equal d_steps ZX) as DS3.
      cbn in DT3, DA3, DHX, DS3.
      assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by (rewrite G1F; destruct g; reflexivity).
       
      assert (ZT4 : ZtInvU.ztinv d4).
      {  
        assert (ER3 : GzRdErrno.erange (DslZlibS.zt_errno (d_t d3))).
        { rewrite EZ3. refine (GzWrErrno.gzclearerr_hm_errno ZHooksD.G0 g (ZHooksS.gs0 d2) _ gs1 _ RR1).
          pose proof (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E2). exact E2. }
        apply (SU_A37_proof.ztinv_refileU d2 d4 slot HE4 (DslZlibS.zt_sys (d_t d3)) (DslZlibS.zt_errno (d_t d3))
                 (LR_ZTINV _ _ _ _ _ LR2)).
        - unfold d4. cbn [d_t sd_h]. exact DT3.
        - unfold d4. cbn [d_h sd_h]. rewrite DHX. reflexivity.
        - intros z ds H. discriminate H.
        - intros z st0 H. discriminate H.
        - intros g0 Hp. unfold HE4 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
          rewrite GM1.
          pose proof (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
          destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [exact M | exact N]).
        - exact ER3. }
       
      assert (LR4 : librep m3 d4 (pws c2) LA2 LBL3).
      { refine (LR_REFILE_GZ m2 m3 d2 d4 (pws c2) LA2 LBL2 LBL3 slot g g1 (DslZlibS.zt_sys (d_t d3)) (DslZlibS.zt_errno (d_t d3))
                  Fr nb NL LR2 SL HPG2 _ _ _ INC DB ELBL LRNL ND2 NDB3 _ ZT4 HINV4 M2 M3).
        - unfold d4. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
        - unfold d4. cbn [d_t sd_h]. exact DT3.
        - unfold d4. cbn [d_arena sd_h]. exact DA3.
        - unfold d4. cbn [d_h d_blocks sd_h]. rewrite DHX.
          unfold ZliftSRefileP.gz_refile_h in PERM3. rewrite EN in PERM3. exact PERM3. }
       
      pose proof NL3 as (V3 & REL3 & WF3 & _).
      assert (EIN3 : In e (d_h d3)) by (rewrite DHX; exact EIN).
      assert (HSR3 : hs_rel hp (d_h d3) (mv_h c2)) by (clear - REL3; unfold vm_rel in REL3; tauto).
      set (HS4 := set_nthN slot (d_h d3) HE4).
      assert (HSR4 : hs_rel hp HS4 (mv_h c2)).
      { unfold HS4. rewrite set_nthN_set_nth. apply (HStoreKitSU.hs_rel_set_nth37U hp _ _ _ HE4 h_empty HSR3).
        intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE4. cbn in HR |- *.
        destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
      assert (WF4 : vm_wf (sd_h d3 HS4)).
      { apply HStoreKitSU.vm_wf_sd_h37U; [exact WF3 | unfold HS4; rewrite length_set_nthN; exact (vw_h_len _ WF3) |].
        unfold HS4. rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact (vw_h _ WF3) |].
        pose proof (proj1 (Forall_forall _ _) (vw_h _ WF3) e EIN3) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
        cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
      assert (GZB4 : forall i g0, (i < 16)%N -> h_p (nthN i HS4 h_empty) = Some (ZO_gz g0) -> GzBoundS.gz_runU (d_steps d3) g0).
      { pose proof NL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GZB3).
         
        lazymatch type of GZB3 with _ /\ _ => destruct GZB3 as [GZB3 ASTRm] | _ => idtac end.
        intros i g0 Hi Hg. unfold HS4 in Hg. rewrite nthN_nth, set_nthN_set_nth in Hg.
        destruct (N.eq_dec i slot) as [->|NEi].
        - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF3); clear - SL; lia).
          cbn in Hg. injection Hg as <-. rewrite G1F. apply gz_runU_emep56.
          apply (GZB3 slot g SL). rewrite DHX. exact HPG2.
        - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
          rewrite <- nthN_nth in Hg. exact (GZB3 i g0 Hi Hg). }
      pose proof (HStoreKitSU.minvnl_hstore37U hp F d3 HS4 st3 m3 m3 c2 LA2 LBL3 _ [] AOK NL3 (munch_refl [] m3)
                    (wmono_refl psegsUS m3) MI3 (Forall_nil _) (HStoreKitSU.vm_rel_sd_h37U _ _ _ _ _ _ REL3 HSR4) WF4 GZB4) as NL4.
      change (sd_h d3 HS4) with d4 in NL4.
      assert (MC4 : MemInvSUc librep hp F d4 st3 m3 c2)
        by (apply (proj2 (MemInvSUc_NL librep hp F d4 st3 m3 c2)); exists LA2, LBL3; split; [exact NL4 | exact LR4]).
       
      rewrite (ret_pc_even SU56_RET_CLR) by (unfold SU56_RET_CLR; cbn; lia).
      pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 _ pv g1 GREP3 ltac:(lia)) as GC3.
      pose proof (GzqRepCellsP.gzrep_bounds psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 _ pv g1 GREP3) as (_ & _ & GR3).
      destruct (SU_A37_proof.gzrep_gzerror_cells psegsUS _ _ m3 _ pv g1 GREP3 ltac:(lia)) as (msg & GE).
      assert (LOC3 : rw_cells psegsUS m3 SPD [CB 248 loc]).
      { apply (GzRepsCFrame.rw_cells_agree_pw m2 m3 _ _ LOC2). intros a Ha. cbn [cells_size csize] in Ha.
        apply (MAG3 a); clear - Ha SPDB; lia. }
      destruct (SU_A37_proof.locals_C4 psegsUS m3 _ loc LOC3) as (lx & ly & lw & Llx & Lly & SPL3).
      assert (EC3 : rw_cells psegsUS m3 (SPD + 128) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 1 1 SPL3) as X. cbn in X. exact X. }
      apply PA_fr_lib.implM_prefix'.
      eapply (su56_s2 _ SPD lw m3 FR fc); [exact EC3| exact MI3|].
      intros m4 CQ4 MU4 WM4 MI4.
      assert (TRH4 : forall A cs, rw_cells psegsUS m3 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsUS m4 A cs).
      { intros A cs RC HA1. eapply (rw_cells_transport psegsUS); [exact RC| exact MU4| exact WM4|].
        cbn [disjoint_from]. split; [clear - HA1 SPA; lia| exact I]. }
      assert (VALID1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true).
      { rewrite GM1. unfold GzqLeaf.gz_mode_ok. destruct GMODE as [-> | ->]; [reflexivity| apply orb_true_r]. }
      destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
      unfold SU_GQ_ERR.
      eapply (InspectUbsan.error _ pv (SPD + 128) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) msg m4 FR fc).
      { exact MI4. }
      { right. split; [| exact PTR].
        split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
        split; [apply TRH4; [exact GE6| cbn; lia]|].
        split; [apply TRH4; [exact GE7| cbn; lia]|].
        apply TRH4; [exact GE8| cbn; lia]. }
      { right. split; [lia|]. split; [unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        split; [unfold SPD, SU_DS_FRAME in *; clear - A16; lia|].
        split; [exists (Z_to_bv 64 0); exact CQ4| right; lia]. }
      { intros y11' y12' y13' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite VALID1 in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
        rewrite (proj2 (Z.eqb_neq (SPD + 128) 0)) in NS by lia. cbn in NS. discriminate NS. }
      intros m5 y11' y12' y13' STO CQ5 MU5 WM5 MI5.
      rewrite (ret_pc_even SU56_RET_ERR) by (unfold SU56_RET_ERR; cbn; lia).
       
      assert (ER1' : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; lia).
      eapply (su56_s3 _ _ SPD (GzStateS.gz_err g1) m5 FR fc); [exact ER1'| exact CQ5|].
      assert (TRH5 : forall A cs, rw_cells psegsUS m3 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsUS m5 A cs).
      { intros A cs RC HA1. eapply (rw_cells_transport psegsUS); [apply TRH4; [exact RC| exact HA1]| exact MU5| exact WM5|].
        cbn [disjoint_from]. split; [clear - HA1 SPA; lia| exact I]. }
      unfold GzqLeaf.gzeof_cells in GC3. destruct GC3 as (GC1 & GC2 & GC4 & GC5 & GC6 & GC7).
      unfold SU_GQ_EOF.
      eapply (InspectUbsan.eof _ pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) m5 FR fc);
        [exact MI5| right; split; [| exact PTR]; split; [exact GC1|]; split; [exact GC2|]; split; [exact GC4|]; split; [exact GC5|];
                    split; [apply TRH5; [exact GC6| cbn; lia]| apply TRH5; [exact GC7| cbn; lia]]|].
      intros z11 z12.
      set (vf := GzqS.gzeof_m g1).
      assert (EVF : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) = vf).
      { unfold GzqLeaf.gzeof_val, vf, GzqS.gzeof_m. rewrite (proj2 (Z.eqb_neq pv 0)) by lia. reflexivity. }
      assert (VFR : -2^31 <= vf < 2^31).
      { unfold vf, GzqS.gzeof_m. unfold GzStateS.gz_ranges, GzStateS.gz_s32 in GR3.
        destruct (GzStateS.gz_mode g1 =? GzStateS.GZ_READ); lia. }
      rewrite EVF.
      rewrite (ret_pc_even SU56_RET_EOF) by (unfold SU56_RET_EOF; cbn; lia).
       
      eapply (su56_s4 _ (Z_to_bv 64 vf) m5 FR fc).
      apply evt_done.
      assert (GV1 : GzqS.gz_valid g1 = true) by (unfold GzqS.gz_valid in *; rewrite GM1; exact GV).
      assert (ERRN : GzqS.gz_errnum g1 = GzStateS.gz_err g1) by (unfold GzqS.gz_errnum; rewrite GV1; reflexivity).
      rewrite ERRN.
      match goal with |- context [?a ++ sdecZ (GzStateS.gz_err g1) ++ ?b ++ sdecZ vf ++ ?c] =>
        change (a ++ sdecZ (GzStateS.gz_err g1) ++ b ++ sdecZ vf ++ c) with (SU_A56_note.clr56_line (GzStateS.gz_err g1) vf) end.
      pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
      cbn in OBX, PCX, FEX.
      assert (OB4 : d_out_bytes d4 = d_out_bytes d).
      { unfold d4; cbn [d_out_bytes sd_h]; rewrite OBX; exact OB2. }
      assert (PC4 : d_pc d4 <= d_fe d4).
      { unfold d4; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; exact PC2. }
       
      replace (SPD + 128 + 4) with (SPD + 132) in MU5 by lia.
      assert (MU35 : munch [(SPD + 128, SPD + 132)] m3 m5) by (eapply munch_trans; [exact MU4 | exact MU5]).
      assert (WM35 : wmono psegsUS m3 m5) by (eapply wmono_trans; [exact WM4 | exact WM5]).
      pose proof NL4 as (V4 & _ & _ & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST4 & _).
      assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsUS m3 (ac_lo F) (SPD + 128) (ac_sp F) ST4
                    ltac:(clear - ARS SPDB; unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
        destruct (stk_split psegsUS m3 (SPD + 128) (SPD + 132) (ac_sp F) SB7
                    ltac:(clear; unfold SPD, SU_DS_FRAME; lia)) as [_ SC7].
        pose proof (stk_of_rw_cells psegsUS m5 _ _ CQ5) as SM7. rewrite cells_size_C4_56 in SM7.
        replace (SPD + 128 + 4) with (SPD + 132) in SM7 by lia.
        eapply (stk_merge psegsUS m5 (ac_lo F) (SPD + 128) (ac_sp F));
          [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU35 | exact WM35 | cbn [disjoint_from]; clear; lia]
          | eapply (stk_merge psegsUS m5 _ (SPD + 132) (ac_sp F));
              [ exact SM7
              | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU35 | exact WM35 | cbn [disjoint_from]; clear; lia]
              | clear; unfold SPD, SU_DS_FRAME; lia ]
          | clear - ARS SPDB; unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
      assert (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c2).
      { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V4 | exact MU35 | exact WM35 |].
        rewrite vcells_size. cbn [disjoint_from]. unfold SPD, SU_V_OFF, SU_DS_FRAME; lia. }
      pose proof (HStoreKitSU.vm_rel_sd_h37U _ _ _ _ _ _ REL3 HSR4) as REL4. change (sd_h d3 HS4) with d4 in REL4, WF4.
      assert (MC5 : MemInvSUc librep hp F d4 st3 m5 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 st3 m3 m5 [(SPD + 128, SPD + 132)] c2 c2);
          first [ exact AOK | exact MC4 | exact MU35 | exact WM35 | exact MI5 | exact ST5 | exact V5 | exact REL4
                | exact WF4 | reflexivity | apply Z.le_refl
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold SPD, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
                | (match goal with |- ?G => idtac "MC5_LEFT" G end; fail 1) ]. }
       
      assert (LX5 : rw_cells psegsUS m5 SPD [CB 128 lx]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 0 1 SPL3) as X. cbn in X. rewrite ?Z.add_0_r in X.
        eapply (rw_cells_transport psegsUS); [exact X| exact MU35| exact WM35| cbn [cells_size csize disjoint_from]; lia]. }
      assert (LY5 : rw_cells psegsUS m5 (SPD + 132) [CB 116 ly]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 2 1 SPL3) as X. cbn in X.
        eapply (rw_cells_transport psegsUS); [exact X| exact MU35| exact WM35| cbn [cells_size csize disjoint_from]; lia]. }
      set (loc5 := lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly).
      assert (LOC5 : rw_cells psegsUS m5 SPD [CB 248 loc5]).
      { apply SU_A37_proof.locals_merge; [exact Llx| exact Lly|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m5 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 ly])).
        split; [exact LX5|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m5 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 ly])).
        split.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + 128) by (cbn; lia) end. exact CQ5.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + 132) by (cbn; lia) end. exact LY5. }
      assert (SV3 : rw_cells psegsUS m3 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { apply (GzRepsCFrame.rw_cells_agree_pw m2 m3 _ _ SV2). intros a Ha.
        pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSa. rewrite LSV in CSa.
        apply (MAG3 a); clear - Ha CSa SPDB; unfold SU_DS_SAVES_OFF in *; lia. }
      assert (SV5 : rw_cells psegsUS m5 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV. rewrite LSV in CSV.
        eapply (rw_cells_transport psegsUS); [exact SV3| exact MU35| exact WM35| rewrite CSV; cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia]. }
      assert (FR5 : rw_cells psegsUS m5 SPD ([CB 248 loc5] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m5 _ _ _)). split; [exact LOC5|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (SPD + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
        exact SV5. }
      assert (OB5 : d_out_bytes d4 + 239 < 2^63).
      { rewrite OB4. destruct ROOM as (_ & _ & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. lia. }
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d4 st3 m5 c2
                  SU_A56_note.ZF_gz_clearerr56
                  (SU_A56_note.clr56_line (GzStateS.gz_err g1) vf)
                  (SU_A56_note.clr56_args (GzStateS.gz_err g1) vf)
                  SU_FMT_GZ_CLEARERR [] ([CB 248 loc5] ++ map C8 sv));
          [ exact AOK
          | exact MC5
          | exact FR5
          | pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize];
            clear - CSV; unfold SPD, SU_DS_FRAME in *; lia
          | exact SPD16
          | apply Z.le_refl
          | clear - ARS; unfold SPD, SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; clear - SPDB; lia
          | exact SU_A56_note.clr56_fmt_static
          | apply SU_A56_note.clr56_args_static; assumption
          | apply SU_A56_note.clr56_renders_args; assumption
          | apply SU_A56_note.clr56_fp_calls_args
          | apply SU_A56_note.clr56_line_len
          | apply SU_A56_note.clr56_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; clear; unfold SPD, SU_V_OFF, SU_DS_FRAME; lia
          | exact OB5
          | exact FRM ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MC6 & FRM6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6, MC6. subst d6.
      apply implMD_ret.
      rewrite (ret_pc_even SU56_RET_NOTE) by (unfold SU56_RET_NOTE; cbn; lia).
      apply su56_s5. apply evt_done.
      pose proof (SU_A56_note.clr56_line_len (GzStateS.gz_err g1) vf) as LL.
       
      assert (MF4 : mf 0 d d4).
      { change 0 with (0 + 0). eapply mf_trans; [exact MF2| apply mf_zexit_h56; [exact ZX| exact TKE| exact PC2]| lia| lia]. }
      assert (MF6 : mf (0 + 1) d (PA_model.vnote_d true (SU_A56_note.clr56_line (GzStateS.gz_err g1) vf) d4)).
      { eapply mf_trans; [exact MF4| apply PA_model.vnote_d_mf; [lia| exact PC4]| lia| lia]. }
       
      assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
      { intros b a Hb Hr. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & R4 & _). fold SPD. clear - R4 Hr SPA. lia. }
      assert (GT : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME)
        by (fold SPD; clear - SPA AL; unfold GLOBALS_TOP in *; lia).
      assert (PR35 : presSU F (winArmSU F) m3 m5).
      { eapply SU_A37_proof.presSU_of_munchG; [exact KB| exact GT| exact MU35| exact WM35|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq. fold SPD.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; fold SPD; clear - Hq; lia| clear - Hq; lia]. }
      assert (PRA6 : presSU F (winArmSU F) m m6).
      { eapply PA_fr_lib.presSU_trans; [exact PRA2|]. eapply PA_fr_lib.presSU_trans; [exact PRA3|].
        eapply PA_fr_lib.presSU_trans; [exact PR35|].
        eapply SU_A37_proof.presSU_monoG; [exact PR56| intros q X; left; exact X]. }
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM6) as [LO6 SV6].
      match type of SV6 with rw_cells _ _ ?A _ =>
        replace A with (SPD + SU_DS_SAVES_OFF) in SV6 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
      unfold arm_postSU.
      do 31 eexists. split; [reflexivity|].
      split; [exact FC6|]. split; [unfold DSL_OK; lia|].
      split; [eexists; exact MC6|].
      split; [exact SV6|]. split; [exact LO6|]. split; [exact PRA6|].
      eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      cbv iota. rewrite bindD_retD. cbv iota.
      apply PA_fr_lib.implM_prefix'.
      eapply (su56_s1 _ 0 m2 FR fc); [lia| |intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done. apply implMD_ret. apply evt_done.
      unfold arm_postSU.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem SU_A56_proof : SU_A56.SU_A56_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK56S BKK56S GZCLR GZHM HGET0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE TW Z56S.
    unfold SU_A56.SU_A56_stmt. eapply arm_stmtSUxB_of0; [exact clr_SU_core | exact BK56S | exact BKK56S].
  Qed.
End Arm56SU.
