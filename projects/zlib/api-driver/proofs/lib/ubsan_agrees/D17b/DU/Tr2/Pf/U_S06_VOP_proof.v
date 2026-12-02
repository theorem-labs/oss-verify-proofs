(*                          (api r2          UBSAN, pin                     , lps         ): PROOF of the fixed statement
   D17b/DU/Tr2/Seg/U_S06_VOP.frag_VOP_stmtP (entry target_run+0x2a0, exit target_run+0x29a4), in the form of the 11-15
   D17b/DP/Sp/P_fr_vop.v:148 frag_VOP_proof (             ,       ;                 section 2): the VM frame's head, fetch,
   dispatch, allocs, unknown and FAIL tail are walked here (walk lemmas D17b/DU/Tr2/Pf/U_S06_VOP_wH); the seven CHECK arms and
   the      are the Section Hypotheses HCHK / HSNAP (the U_V_stmts statements; rows U_V1_HEAD .. U_V6_SUB6).
   Section Hypotheses (11-15 source):
     AMP  : arm_machP ...           (11-15 D17b/DP/Sp/P_fr_vop.v:52)
     TW   : towrite_stmt            (P_fr_vop.v:53)
     HCHK : forall sub, 1 <= sub <= 7 -> V_check_stmt ... sub   (P_fr_vop.v:94)
     HSNAP: V_snap_stmt ...         (P_fr_vop.v:95)
     note_siteP_r2 : note_siteP_r2_stmt   (R3 site                                 ; 11-15 D17b/DP/Sp/P_fr_note.v:423)
   Built       modules used (   ): D17b/DU/Tr2/Sp/PA_fr_lib (minv_reframe, vm_rel_wf, presP_trans, ...) and
   D17b/DU/Tr2/Sp/P_fr_lib (spriv_band, spriv_frame, presP_of_munch, disjoint_from_sub:     switch,       ).
   D17b/DU/Tr2/Sp/PA_model (udecZ_length;              363bff19). Local small lemmas from the route file (11-15 names):
   dconst_vnote_d, vnote_d_n_fail (P_fr_vop.v:97,99, over vnote_d_r2). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles F_allocinj.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S06_VOP U_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_model P_fr_lib PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S06_VOP_wH.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).


(* 11-15 D17b/DP/Sp/P_fr_vop.v:97, 99, over the r2 note's D-state map vnote_d_r2 *)
Lemma dconst_vnote_d : forall K b l (d : DS), dconst K d -> dconst K (vnote_d_r2 b l d).
Proof. intros K b l d H. unfold vnote_d_r2. destruct (d_terse d); [| destruct (_ <? _)]; unfold dconst in *; dvcbn; exact H. Qed.
Lemma vnote_d_n_fail : forall b l (d : DS), d_n_fail (vnote_d_r2 b l d) = d_n_fail d.
Proof. intros b l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (_ <? _)]; dvcbn; reflexivity. Qed.


Section FrVop.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis TW : towrite_stmt.
  Hypothesis HCHK : forall sub, 1 <= sub <= 7 -> V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp sub.
  Hypothesis HSNAP : V_snap_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  Ltac reframe_sides :=
    lazymatch goal with
    | |- pactx_ok _ => assumption
    | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
    | |- wbelow _ _ _ => unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia
    | |- stk _ _ _ _ => eapply stk_transport_disjoint; [eassumption| eassumption| eassumption| cbn; lia]
    | |- PCONSTS_any _ _ => idtac
    | |- vm_rel _ _ _ _ _ => idtac
    | |- vm_wf _ => idtac
    | |- _ <= _ => unfold zlength in *; lia
    | |- _ => idtac
    end.

  Lemma frag_VOP_proof : frag_VOP_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold frag_VOP_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI ROOM FRM.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    pose proof SP as (_ & _ & _ & _ & _ & FB1 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL.
    pose proof (vw_out_bytes _ WF) as ROB. pose proof (vw_alloc_n _ WF) as RAN.
    unfold vroom in ROOM. destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    pose proof SPR as (_ & _ & _ & (PCC & PCA & PCB) & _).
    unfold lregsP, wz, P_TR_FRAME, ARM_STACK_P in *.
    assert (SPb : AddrU.img_hi <= ac_sp F) by (cbn; lia).
    (* the model's first step: avail *)
    unfold dsl_vopD. apply implMD_pure_bind. cbn [fst snd].
    apply implM_prefix.
    eapply (tr_VH _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_k F) (ps_rep s) c m FR fc); [exact SPb| unfold P_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact PCB
      | rewrite E18; lia| rewrite E19; lia| |].
    - (* V_short: the empty frame *)
      intros m' EQ V' MU' WM' MI' PCB'. apply evt_done.
      rewrite E5, E3 in EQ. replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with true by (symmetry; apply N.eqb_eq; lia).
      unfold chk_enter, chk_fail. apply implMD_modify_bind. apply implMD_modify_bind.
      set (d2 := sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + 1)) (d_n_fail (sd_n_chk d (d_n_chk d + 1)) + 1)) true).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (fail_vmc (chk_vmc c))).
      { subst d2. pose proof REL as RL. unfold vm_rel, fail_vmc, chk_vmc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (WF2 : vm_wf d2) by (subst d2; destruct WF; constructor; dvcbn; try assumption; try lia).
      assert (SPR2 : spriv F s sv m') by (eapply spriv_frame; [exact SPR| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia| unfold P_LOCALS_OFF, P_TR_FRAME; cbn; lia]).
      assert (MINV2 : MINV F d2 st m').
      { abstract (eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d2 st m m' _ c (fail_vmc (chk_vmc c)) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU'| exact WM'| exact MI'| exact V'| exact REL2| exact WF2];
          try (subst d2; dvcbn; reflexivity);
          reframe_sides;
          try (eapply spriv_band; exact SPR2)). }
      assert (DC2 : dconst K d2) by (subst d2; exact DC).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbn; lia).
      eapply implM_post_evt.
      { eapply (note_siteP_r2 librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) TW (dtD_limits TGT) eq_refl eq_refl
                  F K d2 st m' s sv FMT_expect_short _ [] P_FMT_SHORT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | abstract (vm_compute; reflexivity)
          | exact I
          | apply line_expect_short
          | abstract (vm_compute; reflexivity)
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      cbv beta. intros [[] d3] st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
      cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x2d4))) by (cbn; lia).
      eapply (tr_J_stub _ (addr! (AddrU.f_target_run + 0x2d4))); [cbn; tauto|]. apply evt_done.
      exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2d4))), t0, t1, t2, x8, x9, a0, a1, a2, a3, a4, a5, a6, a7, x18, x21, t3, t4, t5, t6, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
      eapply presP_trans; [| exact PR3].
      eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU'| exact WM'| unfold wbelow, P_TR_FRAME; repeat constructor; cbn; lia].
    - (* operands present: the fetch and the dispatch *)
      intros NE. apply evt_done.
      rewrite E5, E3 in NE.
      replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
      (* dsl_u8: pc < frame_end, the byte is read *)
      apply implMD_pure_bind. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). cbn [fst snd].
      set (sub := znth (d_prog d) (d_pc d)).
      assert (SUBB : zbyte_at (to_bytes (d_prog d)) (mv_pc c) = sub) by (subst sub; rewrite E3; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
      pose proof (znth_range (d_prog d) (d_pc d) (vw_prog _ WF)) as SUBR. fold sub in SUBR.
      set (d1 := sd_pc d (d_pc d + 1)).
      assert (DI1 : dinv d1) by (subst d1; destruct DI as [W L A H0 HB HID]; constructor; [destruct W; constructor; dvcbn; try assumption; lia| exact L| exact A| exact H0| exact HB| exact HID]).
      assert (DC1 : dconst K d1) by (subst d1; exact DC).
      assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (mv_pc c + 1))).
      { subst d1. pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (RELC : vm_rel hp (ac_pay F) (ac_cfg F) (vchk_d d) (chk_vmc (set_pc c (mv_pc c + 1)))).
      { pose proof REL as RL. unfold vm_rel, vchk_d, chk_vmc, set_pc in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (DIC : dinv (vchk_d d)) by (unfold vchk_d; destruct DI as [W L A H0 HB HID]; constructor; [destruct W; constructor; dvcbn; try assumption; lia| exact L| exact A| exact H0| exact HB| exact HID]).
      assert (DCC : dconst K (vchk_d d)) by exact DC.
      (* the MemInvP re-framings after the fetch (+ n_chk) stores *)
      assert (MINV_of : forall m' c' d', (d' = d1 /\ c' = set_pc c (mv_pc c + 1)) \/ (d' = vchk_d d /\ c' = chk_vmc (set_pc c (mv_pc c + 1))) ->
                VAT psegs m' (ac_sp F + P_V_OFF) c' -> munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + 624, ac_sp F + 632)] m m' ->
                wmono psegs m m' -> mem_inv psegs m' ->
                MINV F d' st m' /\ spriv F s sv m' /\ presP F (winF F) m m').
      { abstract (intros m' c' d' CASE V' MU' WM' MI';
        assert (SPR' : spriv F s sv m') by (eapply spriv_frame; [exact SPR| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]);
        split; [| split; [exact SPR'| eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU'| exact WM'| unfold wbelow, P_V_OFF, P_TR_FRAME; repeat constructor; cbn; lia]]];
        destruct CASE as [[-> ->]|[-> ->]];
        [ eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d1 st m m' _ c _ LA LBL errv);
            try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                      | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU'| exact WM'| exact MI'| exact V'| exact REL1| exact (di_wf _ DI1)];
          try (subst d1; dvcbn; reflexivity); unfold P_V_OFF in *; reframe_sides; try (eapply spriv_band; exact SPR')
        | eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d (vchk_d d) st m m' _ c _ LA LBL errv);
            try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                      | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU'| exact WM'| exact MI'| exact V'| exact RELC| exact (di_wf _ DIC)];
          try (unfold vchk_d; dvcbn; reflexivity); unfold P_V_OFF in *; reframe_sides; try (eapply spriv_band; exact SPR') ]). }
      assert (W1 : forall m', munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24)] m m' ->
                       munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + 624, ac_sp F + 632)] m m').
      { intros m' H. eapply munch_weaken; [| exact H]. intros x Hx. cbn in *. tauto. }
      assert (PB8 : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
      assert (PRE8 : u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d))).
      { unfold u8_pre, VSIZE, P_V_OFF. rewrite to_bytes_length. unfold zlength in *. rewrite E1, E2, E3, E5.
        split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [lia|]. left. lia. }
      apply implM_prefix.
      eapply (tr_VD _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c (to_bytes (d_prog d)) m FR fc); [exact SPb| unfold P_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact PB8
        | exact PRE8| rewrite E3, E5; lia| rewrite E18; lia| | | |].
      + (* V_allocs *)
        intros m' y1 y11 y13 S8 V' PB' MU' WM' MI'. rewrite SUBB in S8. rewrite S8. cbn [Z.eqb Pos.eqb DSL_VOP_SNAP DSL_VOP_ALLOCS].
        destruct (MINV_of m' _ _ (or_introl (conj eq_refl eq_refl)) V' (W1 _ MU') WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. apply implM_getD. apply implM_prefix.
        pose proof ALLOCINJ as (_ & AEFN & _).
        pose proof SPR1 as (_ & _ & _ & (PCC1 & PCA1 & PCB1) & _).
        eapply (tr_V8 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_k F) (ps_af s) (ps_rep s) (d_alloc_n d) (set_pc c (mv_pc c + 1))
                  (Z_to_bv 64 (d_sched32 d)) m' FR fc); [exact SPb| unfold P_TR_FRAME; lia| exact V'| | exact MI'| exact PCA1| | lia|].
        { destruct WFC; split; cbn; try assumption. unfold zu64 in *. lia. }
        { unfold PAEF_BLOCK in *. eapply rw_cells_transport; [exact AEFN| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia]. }
        intros y12 HY. apply evt_done.
        assert (ATR : alloc_this_repeat d1 = (d_alloc_n d - mv_alloc_base c) mod 2^32).
        { unfold alloc_this_repeat. subst d1. dvcbn. rewrite E21. rewrite DslBytes.m32_mod. reflexivity. }
        pose proof (m32_range (d_alloc_n d1 - d_alloc_base d1)) as ATRR. change (m32 (d_alloc_n d1 - d_alloc_base d1)) with (alloc_this_repeat d1) in ATRR.
        assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (subst d1; dvcbn; lia).
        pose proof (udecZ_length (alloc_this_repeat d1)) as LN1.
        eapply implM_post_evt.
        { eapply (note_siteP_r2 librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) TW (dtD_limits TGT) eq_refl eq_refl
                    F K d1 st m' s sv FMT_allocs _ [PA_u (alloc_this_repeat d1)] P_FMT_ALLOCS []);
            [ exact SP | exact MINV1 | exact SPR1 | exact DC1
            | abstract (vm_compute; reflexivity)
            | cbn [args_static_r2 arg_static_r2 app]; split; [split; [lia| rewrite HY, <- ATR; reflexivity]| exact I]
            | apply line_allocs; lia
            | abstract (vm_compute; reflexivity)
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB1 | exact FRM ]. }
        cbv beta. intros [[] d3] st3 ms3 PO.
        destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
        cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x4b4))) by (cbn; lia).
        eapply (tr_J_stub _ (addr! (AddrU.f_target_run + 0x4b4))); [cbn; tauto|]. apply evt_done.
        exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x4b4))), t0, t1, t2, x8, x9, a0, a1, a2, a3, a4, a5, a6, a7, x18, x21, t3, t4, t5, t6, FR3, fc3, m3.
        split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. eapply presP_trans; [exact PR1| exact PR3].
      + (* V_snap *)
        intros m' y1 y11 y13 S0 V' PB' MU' WM' MI'. rewrite SUBB in S0. rewrite S0. cbn [Z.eqb DSL_VOP_SNAP].
        destruct (MINV_of m' _ _ (or_introl (conj eq_refl eq_refl)) V' (W1 _ MU') WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done.
        eapply implMD_mono.
        { eapply (HSNAP F K d1 st m' s sv); try eassumption.
          subst d1. unfold aroom. dvcbn. lia. }
        intros [[] d3] st3 ms3 (z1 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z21 & z28 & z29 & z30 & z31 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3).
        exists z1, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z21, z28, z29, z30, z31, FR3, fc3, m3.
        split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. eapply presP_trans; [exact PR1| exact PR3].
      + (* V_unknown: sub >= 9 *)
        intros m' y1 y10 y11 y13 GE9 V' MU' WM' MI'. rewrite SUBB in GE9 |- *.
        replace (sub =? DSL_VOP_SNAP) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_SNAP; lia).
        replace (sub =? DSL_VOP_ALLOCS) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_ALLOCS; lia).
        destruct (MINV_of m' _ _ (or_intror (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. unfold chk_enter. apply implMD_modify_bind.
        change (sd_n_chk d1 (d_n_chk d1 + 1)) with (vchk_d d).
        eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => fst r = false /\
                  exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m'' : mem),
                    ms' = MS (mkR (Z_to_bv 64 P_T_FAIL) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18
                                  (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                                  (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 16) (Z_to_bv 64 1) t3 t4 t5 t6) FR' (Z_to_bv 64 P_T_FAIL) fc' None m'' (seg_rom psegs)
                    /\ frm0 fc' /\ MINV F (snd r) st' m'' /\ spriv F s sv m'' /\ presP F (winF F) m m''
                    /\ snd r = vnote_d_r2 false (firstn 239 (DslBytes.s "expect unknown sub="%string ++ udecZ sub ++ DslBytes.s " FAIL"%string ++ [10])) (vchk_d d))).
        * (* vop_checkD sub: every test fails, the unknown line, ret false *)
          unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
          unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC.
          do 7 (replace (sub =? _) with false by (symmetry; apply Z.eqb_neq; lia)).
          apply implM_prefix.
          eapply (tr_VU _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F))).
          assert (OB1 : d_out_bytes (vchk_d d) + 239 < 2^63) by (unfold vchk_d; dvcbn; lia).
          pose proof (udecZ_length sub) as LN1.
          apply evt_done.
          eapply implMD_bind.
          { eapply (note_siteP_r2 librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) TW (dtD_limits TGT) eq_refl eq_refl
                      F K (vchk_d d) st m' s sv FMT_expect_unknown _ [PA_u sub] P_FMT_UNKNOWN []);
              [ exact SP | exact MINV1 | exact SPR1 | exact DCC
              | abstract (vm_compute; reflexivity)
              | cbn [args_static_r2 arg_static_r2 app]; split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]| exact I]
              | apply line_expect_unknown; lia
              | abstract (vm_compute; reflexivity)
              | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
              | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
              | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB1 | exact FRM ]. }
          cbv beta. intros [] d3 st3 ms3 PO.
          destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
          cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even P_T_FAIL) by (unfold P_T_FAIL; cbn; lia).
          apply implMD_ret. apply evt_done.
          split; [reflexivity|]. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR3, fc3, m3.
          split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [eapply presP_trans; [exact PR1| exact PR3]| exact ED3].
        * (* chk_fail *)
          intros ok d3 st3 ms3 (Hok & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
          cbn [fst snd] in Hok, ED3, MI3. subst ok. unfold chk_fail, modify. apply implMD_modify.
          destruct MI3 as (c3 & LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SC3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
          assert (DC3 : dconst K d3) by (rewrite ED3; apply dconst_vnote_d; exact DCC).
          pose proof DC3 as (DP3 & DCF3 & _).
          assert (WFC3 : vmc_wf c3).
          { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3); unfold zlength in *; rewrite ?DP3, ?DCF3, ?DP, ?DCF in *; try lia.
            all: try (eapply (arena_head_range st3); [exact CH3| exact HP3| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
            all: exact (proj1 (VAT_lengths _ _ _ V3)). }
          pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E19' & _).
          assert (NF3 : d_n_fail d3 = d_n_fail d) by (rewrite ED3, vnote_d_n_fail; unfold vchk_d; dvcbn; reflexivity).
          eapply (tr_Tfail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c3 m3 FR3 fc3); [exact SPb| unfold P_TR_FRAME; lia| exact V3| exact WFC3| exact MEMI3| rewrite E19', NF3; lia|].
          intros m4 V4 MU4 WM4 MI4. apply evt_done.
          assert (SPR4 : spriv F s sv m4) by (eapply spriv_frame; [exact SPR3| exact MU4| exact WM4| unfold P_V_OFF; cbn; lia| unfold P_LOCALS_OFF, P_TR_FRAME; cbn; lia]).
          exists (Z_to_bv 64 P_T_FAIL), t0, t1, t2, x8, x9, (Z_to_bv 64 (mv_n_fail c3 + 1)), a1, a2, a3, a4, a5, a6, a7, x18, x21, t3, t4, t5, t6, FR3, fc3, m4.
          split; [reflexivity|]. split; [exact FRM3|].
          split.
          { abstract (eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d3 _ st3 m3 m4 _ c3 (fail_vmc c3) LA3 LBL3 errv3);
              try first [exact V3| exact REL3| exact WF3| exact CH3| exact SC3| exact HP3| exact LR3| exact AEF3| exact SO3| exact PAY3| exact CFG3| exact IB13| exact IB23| exact IB33
                        | exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK| exact MU4| exact WM4| exact MI4| exact V4];
            try (dvcbn; reflexivity);
            try (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| unfold P_V_OFF; cbn; lia]);
            unfold P_V_OFF in *; try reframe_sides;
            try (eapply spriv_band; exact SPR4);
            [ (cbn [snd]; pose proof REL3 as RL; unfold vm_rel, fail_vmc in RL |- *; dvcbn_in RL; dvcbn;
               repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity; try congruence)
            | (cbn [snd]; destruct WF3; constructor; dvcbn; try assumption; try lia) ]). }
          split; [exact SPR4|]. eapply presP_trans; [exact PR3|].
          eapply (presP_of_munch F st3 (LA3 ++ LBL3)); [exact HP3| lia| exact MU4| exact WM4| unfold wbelow, P_TR_FRAME; repeat constructor; cbn; lia].
      + (* the seven CHECK arms *)
        intros m' y1 y10 y11 y13 RANGE V' MU' WM' MI'. rewrite SUBB in RANGE |- *.
        replace (sub =? DSL_VOP_SNAP) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_SNAP; lia).
        replace (sub =? DSL_VOP_ALLOCS) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_ALLOCS; lia).
        destruct (MINV_of m' _ _ (or_intror (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. unfold chk_enter. apply implMD_modify_bind.
        change (sd_n_chk d1 (d_n_chk d1 + 1)) with (vchk_d d).
        eapply implMD_mono.
        { eapply (HCHK sub RANGE F K (vchk_d d) st m' s sv); try eassumption.
          - unfold vchk_d, aroom. dvcbn. lia.
          - unfold vchk_d. dvcbn. lia.
          - unfold vchk_d. dvcbn. subst sub. f_equal. lia. }
        intros [[] d3] st3 ms3 (z1 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z21 & z28 & z29 & z30 & z31 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3).
        exists z1, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z21, z28, z29, z30, z31, FR3, fc3, m3.
        split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. eapply presP_trans; [exact PR1| exact PR3].
  Qed.
End FrVop.
(* the closed theorem frag_VOP_proof : forall zstepD .. hp, arm_machP .. -> towrite_stmt -> (forall sub, 1 <= sub <= 7 ->
   V_check_stmt .. sub) -> V_snap_stmt .. -> note_siteP_r2_stmt -> frag_VOP_stmtP ..; its Print Assumptions is in
   Chk_U_S06_VOP.v (the 13 PrimInt63 / PrimString / PrimArray names) *)
