(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DriverD DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP.Sp Require PSpMD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU note_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_V SU_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V4_SUB14_walk SU_V4_SUB14_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S06_VOP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma rw_cells_pickSU : forall m A pre c post,
  rw_cells psegsUS m A (pre ++ c :: post) -> rw_cells psegsUS m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m A pre c post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [W1 [W2 W3]].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes] in Hb.
  apply bytes_at_app in Hb. destruct Hb as [_ Hb]. apply bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite (cells_bytes_length _ W1) in Hb.
  rewrite cells_size_app in Hw. cbn [cells_size] in Hw.
  apply rw_cells_of_parts.
  - cbn. split; [exact W2| exact I].
  - cbn [cells_bytes]. rewrite app_nil_r. exact Hb.
  - eapply wr_at_sub; [exact Hw| lia| cbn [cells_size]; lia].
Qed.

 
Lemma sprivSU_fmt_shortSU {rc : runConstT} : forall F s sv m, sprivSU F s sv m -> rw_cells psegsUS m (ac_sp F + 176) [C8 (Z_to_bv 64 SU_FMT_SHORT)].
Proof.
  intros F s sv m (_ & B & _). unfold SUCONSTS in B.
  destruct (cell_at_split (const_cellsSU (ac_sp F) (ac_k F) (ps_af s)) 112 (C8 (Z_to_bv 64 SU_FMT_SHORT)) (C8 (Z_to_bv 64 SU_FMT_SHORT))
              ltac:(reflexivity)) as (pre & post & E & S & _).
  rewrite E in B. apply rw_cells_pickSU in B. rewrite S in B. unfold SU_BAND_OFF in B.
  change (Z.of_nat 112) with 112 in B. replace (ac_sp F + 64 + 112) with (ac_sp F + 176) in B by lia. exact B.
Qed.
 
Lemma sprivSU_fmt_allocsSU {rc : runConstT} : forall F s sv m, sprivSU F s sv m -> rw_cells psegsUS m (ac_sp F + 96) [C8 (Z_to_bv 64 SU_FMT_ALLOCS)].
Proof.
  intros F s sv m (_ & B & _). unfold SUCONSTS in B.
  destruct (cell_at_split (const_cellsSU (ac_sp F) (ac_k F) (ps_af s)) 32 (C8 (Z_to_bv 64 SU_FMT_ALLOCS)) (C8 (Z_to_bv 64 SU_FMT_ALLOCS))
              ltac:(reflexivity)) as (pre & post & E & S & _).
  rewrite E in B. apply rw_cells_pickSU in B. rewrite S in B. unfold SU_BAND_OFF in B.
  change (Z.of_nat 32) with 32 in B. replace (ac_sp F + 64 + 32) with (ac_sp F + 96) in B by lia. exact B.
Qed.

Section SegVOPSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvSU librep hp).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis TW : towrite_stmt.
   
  Hypothesis note_sitePSU : note_sitePSU_stmt.
   
  Hypothesis HCHK : forall sub, 1 <= sub <= 7 -> V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp sub.
  Hypothesis HSNAP : V_snap_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.

  #[local] Abbreviation NOTE := (note_sitePSU librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_midSU librep hp).
  #[local] Abbreviation FIN := (chk_finishSU librep hp LR_FRAME LR_VM).

  

  Lemma minv_vcellSU : forall F K (d d' : DS) st m m' s sv c c' W,
    spctx_okSU F K -> sprivSU F s sv m -> dconstSU K d -> MemInvSUc librep hp F d st m c ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_sp F + SU_V_OFF) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' ->
    MINV F d' st m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m'.
  Proof using LR_FRAME LR_VM.
    intros F K d d' st m m' s sv c c' W SP SPR DC MC V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST MU WM WB MI'.
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *.
    assert (ST' : stk psegsUS m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB| lia]. }
    assert (WBF : wbelow W (ac_lo F) (ac_sp F + 1184)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    assert (WB' : wbelow W (ac_lo F) (ac_sp F + 432 + 648)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    split; [| split].
    - exists c'. exact (minvc_step librep hp LR_FRAME LR_VM F d d' st m m' W c c' AOK MC MU WM WB' MI' ST' V' REL' WF'
                          EAR EHV EA EH ET EB EP EC ES EN (Z.eq_le_incl _ _ (eq_sym EST))).
    - eapply sprivSU_frame; [exact SPR| exact MU| exact WM| |].
      + eapply wbelow_disjoint; [exact WB| unfold SU_V_OFF; lia].
      + eapply wbelow_disjoint; [exact WB| unfold SU_SAVES_OFF, SU_TR_FRAME; lia].
    - eapply (presSU_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold SU_TR_FRAME; exact WBF].
  Qed.

  Lemma frag_VOP_proofSU : frag_VOP_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using HCHK HSNAP LR_FRAME LR_VM TW note_sitePSU.
    unfold frag_VOP_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI ROOM FRM.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL.
    pose proof (vw_out_bytes _ WF) as ROB. pose proof (vw_alloc_n _ WF) as RAN. pose proof (vw_alloc_base _ WF) as RAB.
    pose proof (sprivSU_fmt_shortSU F s sv m SPR) as FSH.
    pose proof (rd_ok_entrySU hp F d m c S4 S5 S6 S3 B1 B5 B6 B3 B2 ltac:(unfold SU_V_OFF in V; exact V) REL WF WFC MEMI PAY ST) as RD.
    pose proof RD as (_ & _ & _ & PB & PRE & _).
    unfold vroom in ROOM. destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    unfold lregsSU, slregsSU, KLink.wz, SU_V_OFF, SU_TR_FRAME in *.
     
    unfold dsl_vopD. apply implMD_pure_bind. cbn [fst snd].
    apply implM_prefix'.
    eapply (tr_VHSU _ (ac_sp F) rep c m FR fc); [lia| unfold SU_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact FSH| rewrite E18; lia| rewrite E19; lia| |].
    -  
      intros m' EQ V' MU' WM' MI'. apply evt_done.
      rewrite E5, E3 in EQ. replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with true by (symmetry; apply N.eqb_eq; lia).
      unfold chk_enter, chk_fail. apply implMD_modify_bind. apply implMD_modify_bind.
      set (d2 := sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + 1)) (d_n_fail (sd_n_chk d (d_n_chk d + 1)) + 1)) true).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (fail_vmc (chk_vmc c))).
      { subst d2. pose proof REL as RL. unfold vm_rel, fail_vmc, chk_vmc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (WF2 : vm_wf d2) by (subst d2; destruct WF; constructor; dvcbn; try assumption; try lia).
      destruct (minv_vcellSU F K d d2 st m m' s sv c (fail_vmc (chk_vmc c)) _ SP SPR DC MC V' REL2 WF2 eq_refl eq_refl
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl MU' WM'
                  ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) MI') as (MINV2 & SPR2 & PR2).
      assert (DC2 : dconstSU K d2) by (subst d2; unfold dconstSU in *; dvcbn; exact DC).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbn; lia).
      eapply PSpMD.implM_post_evt.
      { eapply (NOTE F K d2 st m' s sv FMT_expect_short _ [] SU_FMT_SHORT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2 | note_sideSU line_expect_short .. | exact OB2 | exact FRM ]. }
      cbv beta. intros [[] d3] st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
      cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x298))) by (cbn; lia).
      eapply (tr_J_stubSU _ (addr! (AddrUS.f_target_run + 0x298))); [cbn; tauto|]. apply evt_done.
      do 22 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
      eapply presSU_trans; [exact PR2| exact PR3].
    -  
      intros NE. apply evt_done.
      rewrite E5, E3 in NE.
      replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
       
      apply implMD_pure_bind. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). cbn [fst snd].
      set (sub := znth (d_prog d) (d_pc d)).
      assert (SUBB : zbyte_at (to_bytes (d_prog d)) (mv_pc c) = sub) by (subst sub; rewrite E3; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
      pose proof (znth_range (d_prog d) (d_pc d) (vw_prog _ WF)) as SUBR. fold sub in SUBR.
      set (d1 := sd_pc d (d_pc d + 1)).
      assert (DI1 : dinv d1) by (subst d1; destruct DI as [W L A H0 HB HID]; constructor; [destruct W; constructor; dvcbn; try assumption; lia| exact L| exact A| exact H0| exact HB| exact HID]).
      assert (DC1 : dconstSU K d1) by (subst d1; unfold dconstSU in *; dvcbn; exact DC).
      assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (mv_pc c + 1))).
      { subst d1. pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (RELC : vm_rel hp (ac_pay F) (ac_cfg F) (vchk_d d) (chk_vmc (set_pc c (mv_pc c + 1)))).
      { pose proof REL as RL. unfold vm_rel, vchk_d, chk_vmc, set_pc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (DIC : dinv (vchk_d d)) by (unfold vchk_d; destruct DI as [W L A H0 HB HID]; constructor; [destruct W; constructor; dvcbn; try assumption; lia| exact L| exact A| exact H0| exact HB| exact HID]).
      assert (DCC : dconstSU K (vchk_d d)) by (unfold vchk_d, dconstSU in *; dvcbn; exact DC).
       
      assert (MINV_of : forall m' c' d', (d' = d1 /\ c' = set_pc c (mv_pc c + 1)) \/ (d' = vchk_d d /\ c' = chk_vmc (set_pc c (mv_pc c + 1))) ->
                VAT psegsUS m' (ac_sp F + 432) c' -> munch [(ac_sp F + 432 + 16, ac_sp F + 432 + 24); (ac_sp F + 552, ac_sp F + 560)] m m' -> wmono psegsUS m m' ->
                mem_inv psegsUS m' -> MINV F d' st m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m').
      { intros m' c' d' CASE V' MU' WM' MI'.
        destruct CASE as [[-> ->]|[-> ->]].
        - exact (minv_vcellSU F K d d1 st m m' s sv c (set_pc c (mv_pc c + 1)) _ SP SPR DC MC V' REL1 (di_wf _ DI1) eq_refl eq_refl
                   eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl MU' WM'
                   ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) MI').
        - exact (minv_vcellSU F K d (vchk_d d) st m m' s sv c (chk_vmc (set_pc c (mv_pc c + 1))) _ SP SPR DC MC V' RELC (di_wf _ DIC) eq_refl eq_refl
                   eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl MU' WM'
                   ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) MI'). }
      apply implM_prefix'.
      eapply (tr_VDSU _ (ac_sp F) rep c (to_bytes (d_prog d)) m FR fc); [lia| unfold SU_TR_FRAME; lia| exact V| exact MEMI| exact PB| exact PRE
        | rewrite E3, E5; lia| rewrite E18; lia| | | |].
      +  
        intros m' y13 S8 V' PB' MU' WM' MI'. rewrite SUBB in S8. rewrite S8. cbn [Z.eqb Pos.eqb DSL_VOP_SNAP DSL_VOP_ALLOCS].
        destruct (MINV_of m' _ _ (or_introl (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. apply implMD_getD. apply implM_prefix'.
        pose proof MINV1 as (c1 & MC1). pose proof MC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AEF1 & _).
        pose proof AEF1 as (_ & AEFN & _). subst d1. dvcbn_in AEFN. set (d1 := sd_pc d (d_pc d + 1)) in *.
        pose proof (sprivSU_fmt_allocsSU F s sv m' SPR1) as FAL.
        eapply (tr_V8SU _ (ac_sp F) rep (d_alloc_n d) (set_pc c (mv_pc c + 1)) (Z_to_bv 64 (d_sched32 d)) m' FR fc);
          [lia| unfold SU_TR_FRAME; lia| exact V'| | exact MI'| exact FAL| exact AEFN| lia|].
        { destruct WFC; split; cbn; try assumption. unfold zu64 in *. lia. }
        intros y12 HY. apply evt_done.
        assert (ATR : alloc_this_repeat d1 = (d_alloc_n d - mv_alloc_base c) mod 2^32).
        { unfold alloc_this_repeat. subst d1. dvcbn. rewrite E21. rewrite DslBytes.m32_mod. reflexivity. }
        pose proof (m32_range (d_alloc_n d1 - d_alloc_base d1)) as ATRR. change (m32 (d_alloc_n d1 - d_alloc_base d1)) with (alloc_this_repeat d1) in ATRR.
        assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (subst d1; dvcbn; lia).
        pose proof (udecZ_lengthU (alloc_this_repeat d1)) as LN1.
        cbn [set_pc mv_alloc_base] in HY.
        eapply PSpMD.implM_post_evt.
        { eapply (NOTE F K d1 st m' s sv FMT_allocs _ [PA_u (alloc_this_repeat d1)] SU_FMT_ALLOCS []);
            [ exact SP | exact MINV1 | exact SPR1 | exact DC1
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [split; [lia| rewrite HY, <- ATR; reflexivity]| exact I]
            | apply line_allocs; lia
            | vm_compute; reflexivity
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB1 | exact FRM ]. }
        cbv beta. intros [[] d3] st3 ms3 PO.
        destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
        cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x44c))) by (cbn; lia).
        eapply (tr_J_stubSU _ (addr! (AddrUS.f_target_run + 0x44c))); [cbn; tauto|]. apply evt_done.
        do 22 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
        eapply presSU_trans; [exact PR1| exact PR3].
      +  
        intros m' y13 S0 V' PB' MU' WM' MI'. rewrite SUBB in S0. rewrite S0. cbn [Z.eqb DSL_VOP_SNAP].
        destruct (MINV_of m' _ _ (or_introl (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done.
        eapply implMD_mono.
        { eapply (HSNAP F K d1 st m' s sv rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SP MINV1 SPR1 SINV DC1 DI1); [| exact FRM].
          subst d1. unfold aroom. dvcbn. lia. }
        intros [[] d3] st3 ms3 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13' & y14 & y15 & y16 & y17 & y20 & y25 & y27 & y28 & y29 & y30 & y31 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3).
        do 22 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. eapply presSU_trans; [exact PR1| exact PR3].
      +  
        intros m' y10 y11 y13 GE9 V' PB' MU' WM' MI'. rewrite SUBB in GE9 |- *.
        replace (sub =? DSL_VOP_SNAP) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_SNAP; lia).
        replace (sub =? DSL_VOP_ALLOCS) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_ALLOCS; lia).
        destruct (MINV_of m' _ _ (or_intror (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. unfold chk_enter. apply implMD_modify_bind.
        change (sd_n_chk d1 (d_n_chk d1 + 1)) with (vchk_d d).
        eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv rep m' r st' ms' /\ dconstSU K (snd r))).
        *  
          unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
          unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC.
          do 7 (replace (sub =? _) with false by (symmetry; apply Z.eqb_neq; lia)).
          apply implM_prefix'.
          eapply (tr_VUSU _ (ac_sp F) rep).
          assert (OB1 : d_out_bytes (vchk_d d) + 239 < 2^63) by (unfold vchk_d; dvcbn; lia).
          pose proof (udecZ_lengthU sub) as LN1.
          apply evt_done.
          eapply implMD_bind.
          { eapply (NOTE F K (vchk_d d) st m' s sv FMT_expect_unknown _ [PA_u sub] SU_FMT_UNKNOWN []);
              [ exact SP | exact MINV1 | exact SPR1 | exact DCC
              | vm_compute; reflexivity
              | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]| exact I]
              | apply line_expect_unknown; lia
              | vm_compute; reflexivity
              | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
              | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
              | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB1 | exact FRM ]. }
          close_midSU SU_FAIL_TAIL ED3.
          apply evt_done.
          split; [| rewrite ED3; apply dconstSU_vnote_d; exact DCC].
          do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
          split; [eassumption|]. cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. unfold vchk_d. dvcbn. lia.
        *  
          intros ok d3 st3 ms3 [H3 DC3].
          eapply implMD_mono; [exact (FIN F K s sv rep m' ok d3 st3 ms3 SP DC3 H3)|].
          intros r st4 ms4 (y1 & y5 & y6 & y7 & y10' & y11' & y12 & y13' & y14 & y15 & y16 & y17 & y20 & y25 & y27 & y28 & y29 & y30 & y31 & FR4 & fc4 & m4 & -> & FRM4 & MI4 & SPR4 & PR4).
          do 22 eexists. split; [reflexivity|]. split; [exact FRM4|]. split; [exact MI4|]. split; [exact SPR4|]. eapply presSU_trans; [exact PR1| exact PR4].
      +  
        intros m' y10 y11 y12 y13 RANGE V' PB' MU' WM' MI'. rewrite SUBB in RANGE.
        replace (sub =? DSL_VOP_SNAP) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_SNAP; lia).
        replace (sub =? DSL_VOP_ALLOCS) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_ALLOCS; lia).
        destruct (MINV_of m' _ _ (or_intror (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. unfold chk_enter. apply implMD_modify_bind.
        change (sd_n_chk d1 (d_n_chk d1 + 1)) with (vchk_d d).
        rewrite SUBB.
        eapply implMD_mono.
        { eapply (HCHK sub RANGE F K (vchk_d d) st m' s sv rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SP MINV1 SPR1 SINV DCC DIC);
            [ unfold vchk_d, aroom; dvcbn; lia
            | exact FRM
            | unfold vchk_d; dvcbn; lia
            | unfold vchk_d; dvcbn; subst sub; f_equal; lia ]. }
        intros [[] d3] st3 ms3 (y1 & y5 & y6 & y7 & y10' & y11' & z12 & y13' & y14 & z15 & z16 & y17 & y20 & y25 & y27 & y28 & y29 & y30 & y31 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3).
        do 22 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. eapply presSU_trans; [exact PR1| exact PR3].
  Qed.

   
  Theorem SU_S06_VOP_proof : frag_VOP_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using HCHK HSNAP LR_FRAME LR_VM TW note_sitePSU. exact frag_VOP_proofSU. Qed.
End SegVOPSU.
