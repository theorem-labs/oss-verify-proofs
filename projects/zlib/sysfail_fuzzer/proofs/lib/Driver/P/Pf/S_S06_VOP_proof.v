(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_vop_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS note_sitePS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_tr_V S_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V4_SUB14_walk S_V4_SUB14_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S06_VOP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma rw_cells_pickS : forall m A pre c post,
  rw_cells psegsS m A (pre ++ c :: post) -> rw_cells psegsS m (A + Z.of_nat (cells_size pre)) [c].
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

 
Lemma sprivS_fmt_shortS {rc : runConstT} : forall F s sv m, sprivS F s sv m -> rw_cells psegsS m (ac_sp F + 224) [C8 (Z_to_bv 64 S_FMT_SHORT)].
Proof.
  intros F s sv m (_ & B & _). unfold SCONSTS in B.
  destruct (cell_at_split (const_cellsS (ac_k F) (ps_af s) (ps_rep s)) 152 (C8 (Z_to_bv 64 S_FMT_SHORT)) (C8 (Z_to_bv 64 S_FMT_SHORT))
              ltac:(reflexivity)) as (pre & post & E & S & _).
  rewrite E in B. apply rw_cells_pickS in B. rewrite S in B. unfold S_BAND_OFF in B.
  change (Z.of_nat 152) with 152 in B. replace (ac_sp F + 72 + 152) with (ac_sp F + 224) in B by lia. exact B.
Qed.

Section SegVOPS.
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
  #[local] Abbreviation MINV := (MemInvS librep hp).

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis TW : towrite_stmt.
   
  Hypothesis note_sitePS : note_sitePS_stmt.
   
  Hypothesis HCHK : forall sub, 1 <= sub <= 7 -> V_check_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp sub.
  Hypothesis HSNAP : V_snap_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.

  #[local] Abbreviation NOTE := (note_sitePS librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_midS librep hp).
  #[local] Abbreviation FIN := (chk_finishS librep hp LR_FRAME LR_VM).

  

  Lemma minv_vcellS : forall F K (d d' : DS) st m m' s sv c c' W,
    spctx_okS F K -> sprivS F s sv m -> dconstS K d -> MemInvSc librep hp F d st m c ->
    VAT psegsS m' (ac_sp F + S_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->    
    munch W m m' -> wmono psegsS m m' -> wbelow W (ac_sp F + S_V_OFF) (ac_sp F + S_V_OFF + 648) -> mem_inv psegsS m' ->
    MINV F d' st m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m'.
  Proof using LR_FRAME LR_VM.
    intros F K d d' st m m' s sv c c' W SP SPR DC MC V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST MU WM WB MI'.
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof (minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME, S_V_OFF in *.
    assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB| lia]. }
    assert (WBF : wbelow W (ac_lo F) (ac_sp F + 1232)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    assert (WB' : wbelow W (ac_lo F) (ac_sp F + 480 + 648)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    split; [| split].
    - exists c'. exact (minvc_step librep hp LR_FRAME LR_VM F d d' st m m' W c c' AOK MC MU WM WB' MI' ST' V' REL' WF'
                          EAR EHV EA EH ET EB EP EC ES EN ltac:(first [exact EST | (rewrite EST; apply Z.le_refl)])).
    - eapply sprivS_frame; [exact SPR| exact MU| exact WM| |].
      + eapply wbelow_disjoint; [exact WB| unfold S_V_OFF; lia].
      + eapply wbelow_disjoint; [exact WB| unfold S_SAVES_OFF, S_TR_FRAME; lia].
    - eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold S_TR_FRAME; exact WBF].
  Qed.

  Lemma frag_VOP_proofS : frag_VOP_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using HCHK HSNAP LR_FRAME LR_VM TW note_sitePS.
    unfold frag_VOP_stmtS. intros F K d st m s sv x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI ROOM FRM.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof (minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL.
    pose proof (vw_out_bytes _ WF) as ROB. pose proof (vw_alloc_n _ WF) as RAN. pose proof (vw_alloc_base _ WF) as RAB.
    pose proof (sprivS_fmt_shortS F s sv m SPR) as FSH.
    unfold vroom in ROOM. destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    assert (PB : u8ro psegsS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    unfold lregsS, slregs, KLink.wz, S_V_OFF, S_TR_FRAME in *.
     
    unfold dsl_vopD. apply implMD_pure_bind. cbn [fst snd].
    apply implM_prefix.
    eapply (tr_VHS _ (ac_sp F) c m FR fc); [lia| unfold S_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact FSH| rewrite E18; lia| rewrite E19; lia| |].
    -  
      intros m' EQ V' MU' WM' MI'. apply evt_done.
      rewrite E5, E3 in EQ. replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with true by (symmetry; apply N.eqb_eq; lia).
      unfold chk_enter, chk_fail. apply implMD_modify_bind. apply implMD_modify_bind.
      set (d2 := sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + 1)) (d_n_fail (sd_n_chk d (d_n_chk d + 1)) + 1)) true).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (fail_vmc (chk_vmc c))).
      { subst d2. pose proof REL as RL. unfold vm_rel, fail_vmc, chk_vmc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (WF2 : vm_wf d2) by (subst d2; destruct WF; constructor; dvcbn; try assumption; try lia).
      destruct (minv_vcellS F K d d2 st m m' s sv c (fail_vmc (chk_vmc c)) _ SP SPR DC MC V' REL2 WF2 eq_refl eq_refl
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl MU' WM'
                  ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) MI') as (MINV2 & SPR2 & PR2).
      assert (DC2 : dconstS K d2) by (subst d2; unfold dconstS in *; dvcbn; exact DC).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbn; lia).
      eapply implM_post_evt.
      { eapply (NOTE F K d2 st m' s sv FMT_expect_short _ [] S_FMT_SHORT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2 | note_sideS line_expect_short .. | exact OB2 | exact FRM ]. }
      cbv beta. intros [[] d3] st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
      cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0x3f0))) by (cbn; lia).
      eapply (tr_J_stubS _ (addr! (AddrPS.f_target_run + 0x3f0))); [cbn; tauto|]. apply evt_done.
      do 23 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
      eapply presS_trans; [exact PR2| exact PR3].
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
      assert (DC1 : dconstS K d1) by (subst d1; unfold dconstS in *; dvcbn; exact DC).
      assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (mv_pc c + 1))).
      { subst d1. pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (RELC : vm_rel hp (ac_pay F) (ac_cfg F) (vchk_d d) (chk_vmc (set_pc c (mv_pc c + 1)))).
      { pose proof REL as RL. unfold vm_rel, vchk_d, chk_vmc, set_pc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (DIC : dinv (vchk_d d)) by (unfold vchk_d; destruct DI as [W L A H0 HB HID]; constructor; [destruct W; constructor; dvcbn; try assumption; lia| exact L| exact A| exact H0| exact HB| exact HID]).
      assert (DCC : dconstS K (vchk_d d)) by (unfold vchk_d, dconstS in *; dvcbn; exact DC).
       
      assert (MINV_of : forall m' c' d', (d' = d1 /\ c' = set_pc c (mv_pc c + 1)) \/ (d' = vchk_d d /\ c' = chk_vmc (set_pc c (mv_pc c + 1))) ->
                VAT psegsS m' (ac_sp F + 480) c' -> munch [(ac_sp F + 496, ac_sp F + 504); (ac_sp F + 600, ac_sp F + 608)] m m' -> wmono psegsS m m' ->
                mem_inv psegsS m' -> MINV F d' st m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m').
      { intros m' c' d' CASE V' MU' WM' MI'.
        destruct CASE as [[-> ->]|[-> ->]].
        - exact (minv_vcellS F K d d1 st m m' s sv c (set_pc c (mv_pc c + 1)) _ SP SPR DC MC V' REL1 (di_wf _ DI1) eq_refl eq_refl
                   eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl MU' WM'
                   ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) MI').
        - exact (minv_vcellS F K d (vchk_d d) st m m' s sv c (chk_vmc (set_pc c (mv_pc c + 1))) _ SP SPR DC MC V' RELC (di_wf _ DIC) eq_refl eq_refl
                   eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl MU' WM'
                   ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) MI'). }
      apply implM_prefix.
      eapply (tr_VDS _ (ac_sp F) c (to_bytes (d_prog d)) m FR fc); [lia| unfold S_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact PB
        | rewrite to_bytes_length, E2; reflexivity| rewrite E1, E2; unfold zlength in *; lia| rewrite E3, E5; lia| rewrite E5, E2; lia| rewrite E18; lia| | | |].
      +  
        intros m' S8 V' MU' WM' MI'. rewrite SUBB in S8. rewrite S8. cbn [Z.eqb Pos.eqb DSL_VOP_SNAP DSL_VOP_ALLOCS].
        destruct (MINV_of m' _ _ (or_introl (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. apply implM_getD. apply implM_prefix.
        pose proof MINV1 as (c1 & MC1). pose proof MC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AEF1 & _).
        pose proof AEF1 as (_ & AEFN & _). subst d1. dvcbn_in AEFN. set (d1 := sd_pc d (d_pc d + 1)) in *.
        eapply (tr_V8S _ (ac_sp F) (d_alloc_n d) (set_pc c (mv_pc c + 1)) (Z_to_bv 64 (d_sched32 d)) m' FR fc);
          [lia| unfold S_TR_FRAME; lia| exact V'| | exact MI'| exact AEFN| lia|].
        { destruct WFC; split; cbn; try assumption. unfold zu64 in *. lia. }
        intros y12 HY. apply evt_done.
        assert (ATR : alloc_this_repeat d1 = (d_alloc_n d - mv_alloc_base c) mod 2^32).
        { unfold alloc_this_repeat. subst d1. dvcbn. rewrite E21. rewrite DslBytes.m32_mod. reflexivity. }
        pose proof (m32_range (d_alloc_n d1 - d_alloc_base d1)) as ATRR. change (m32 (d_alloc_n d1 - d_alloc_base d1)) with (alloc_this_repeat d1) in ATRR.
        assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (subst d1; dvcbn; lia).
        pose proof (udecZ_length (alloc_this_repeat d1)) as LN1.
        cbn [set_pc mv_alloc_base] in HY.
        eapply implM_post_evt.
        { eapply (NOTE F K d1 st m' s sv FMT_allocs _ [PA_u (alloc_this_repeat d1)] S_FMT_ALLOCS []);
            [ exact SP | exact MINV1 | exact SPR1 | exact DC1
            | vm_compute; reflexivity
            | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [split; [lia| rewrite HY, <- ATR; reflexivity]| exact I]
            | apply line_allocs; lia
            | vm_compute; reflexivity
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB1 | exact FRM ]. }
        cbv beta. intros [[] d3] st3 ms3 PO.
        destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
        cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrPS.f_target_run + 0x5b8))) by (cbn; lia).
        eapply (tr_J_stubS _ (addr! (AddrPS.f_target_run + 0x5b8))); [cbn; tauto|]. apply evt_done.
        do 23 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
        eapply presS_trans; [exact PR1| exact PR3].
      +  
        intros m' S0 V' MU' WM' MI'. rewrite SUBB in S0. rewrite S0. cbn [Z.eqb DSL_VOP_SNAP].
        destruct (MINV_of m' _ _ (or_introl (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done.
        eapply implMD_mono.
        { eapply (HSNAP F K d1 st m' s sv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SP MINV1 SPR1 SINV DC1 DI1); [| exact FRM].
          subst d1. unfold aroom. dvcbn. lia. }
        intros [[] d3] st3 ms3 (y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y25 & y26 & y28 & y29 & y30 & y31 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3).
        do 23 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. eapply presS_trans; [exact PR1| exact PR3].
      +  
        intros m' y16 GE9 V' MU' WM' MI'. rewrite SUBB in GE9 |- *.
        replace (sub =? DSL_VOP_SNAP) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_SNAP; lia).
        replace (sub =? DSL_VOP_ALLOCS) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_ALLOCS; lia).
        destruct (MINV_of m' _ _ (or_intror (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. unfold chk_enter. apply implMD_modify_bind.
        change (sd_n_chk d1 (d_n_chk d1 + 1)) with (vchk_d d).
        eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m' r st' ms' /\ dconstS K (snd r))).
        *  
          unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
          unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC.
          do 7 (replace (sub =? _) with false by (symmetry; apply Z.eqb_neq; lia)).
          apply implM_prefix.
          eapply (tr_VUS _ (ac_sp F)).
          assert (OB1 : d_out_bytes (vchk_d d) + 239 < 2^63) by (unfold vchk_d; dvcbn; lia).
          pose proof (udecZ_length sub) as LN1.
          apply evt_done.
          eapply implMD_bind.
          { eapply (NOTE F K (vchk_d d) st m' s sv FMT_expect_unknown _ [PA_u sub] S_FMT_UNKNOWN []);
              [ exact SP | exact MINV1 | exact SPR1 | exact DCC
              | vm_compute; reflexivity
              | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]| exact I]
              | apply line_expect_unknown; lia
              | vm_compute; reflexivity
              | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
              | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
              | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB1 | exact FRM ]. }
          unfold S_T_FAIL. close_midS (addr! (AddrPS.f_target_run + 0xbc8)) ED3.
          apply evt_done.
          split; [| rewrite ED3; apply dconstS_vnote_d; exact DCC].
          do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
          split; [eassumption|]. cbn [fst snd]. rewrite ED3, vnote_d_n_failS. unfold vchk_d. dvcbn. lia.
        *  
          intros ok d3 st3 ms3 [H3 DC3].
          eapply implMD_mono; [exact (FIN F K s sv m' ok d3 st3 ms3 SP DC3 H3)|].
          intros r st4 ms4 (y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16' & y17 & y20 & y25 & y26 & y28 & y29 & y30 & y31 & FR4 & fc4 & m4 & -> & FRM4 & MI4 & SPR4 & PR4).
          do 23 eexists. split; [reflexivity|]. split; [exact FRM4|]. split; [exact MI4|]. split; [exact SPR4|]. eapply presS_trans; [exact PR1| exact PR4].
      +  
        intros m' y12 y15 y16' RANGE V' MU' WM' MI'. rewrite SUBB in RANGE.
        replace (sub =? DSL_VOP_SNAP) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_SNAP; lia).
        replace (sub =? DSL_VOP_ALLOCS) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_ALLOCS; lia).
        destruct (MINV_of m' _ _ (or_intror (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. unfold chk_enter. apply implMD_modify_bind.
        change (sd_n_chk d1 (d_n_chk d1 + 1)) with (vchk_d d).
        rewrite SUBB.
        eapply implMD_mono.
        { eapply (HCHK sub RANGE F K (vchk_d d) st m' s sv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SP MINV1 SPR1 SINV DCC DIC);
            [ unfold vchk_d, aroom; dvcbn; lia
            | exact FRM
            | unfold vchk_d; dvcbn; lia
            | unfold vchk_d; dvcbn; subst sub; f_equal; lia
            | rewrite E1; reflexivity
            | rewrite E5; reflexivity
            | unfold vchk_d; dvcbn; rewrite E3; reflexivity
            | unfold vchk_d; dvcbn; rewrite E3; unfold KLink.wz; f_equal; lia ]. }
        intros [[] d3] st3 ms3 (y1 & y5 & y6 & y7 & y8 & y10 & y11 & z12 & y13 & y14 & z15 & z16 & y17 & y20 & y25 & y26 & y28 & y29 & y30 & y31 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3).
        do 23 eexists. split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. eapply presS_trans; [exact PR1| exact PR3].
  Qed.

   
  Theorem S_S06_VOP_proof : frag_VOP_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using HCHK HSNAP LR_FRAME LR_VM TW note_sitePS. exact frag_VOP_proofS. Qed.
End SegVOPS.
