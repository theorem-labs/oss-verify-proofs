(*                         PROOF of the target_run segment P_S06_VOP (api r2          PLAIN, pin            , lps         ):
   frag_VOP_stmtP of D17b/DP/Tr2/Seg/P_S06_VOP.v (fixed statement, not edited): a whole VM frame, entry target_run+0x3c8
   (raw = 255), exit target_run+0x3b30 (join).
   Port of the 11-15 proof                                                                  (frag_VOP_proof; text from the
   plain-tactic w2 source of the same, l.97-375), proved, as there, from the VM sub-segments as Section hypotheses
   (HCHK : V_check_stmt 1..7 = rows P_V2..P_V6, HSNAP : V_snap_stmt = row P_V1; statements D17b/DP/Tr2/Seg/P_V_stmts.v).
   The head walk is           's r2 D17b/DP/Tr2/Pf/P_tr_V.v (tr_VH target_run+0x3c8, tr_VD target_run+0x4a8, tr_V8
   target_run+0x5c4, tr_VU target_run+0x1eec, tr_Tfail target_run+0x3414, the join stubs target_run+0x3fc / +0x5e0 and the
   fail stub target_run+0x33c4).
   r2 changes: V at SPF+520 (11-15: +536), frame 1328 (11-15: 1344), the r2 loop register file (no x26 binder), the
   short-frame string read off band word 20 (SPF+240, spriv's PCONSTS: lemma spriv_fmt_short), the format strings at their
   r2 labels P_FMT_SHORT / P_FMT_ALLOCS / P_FMT_UNKNOWN (11-15: the A_FMT_* of its image), the note sites' return addresses
   target_run+0x3fc, +0x5e0, +0x33c4, the dsl_vnote call through the R3 site note_siteP_r2 (                             ,
               ,         ; the 11-15 lemma P_fr_note.note_siteP), V_snap_stmt with no register premise (P_V_stmts header).
   Premises (        R1,    ,    , R3;                 section 2): AMP, TW, note_siteP_r2, HCHK, HSNAP.
   Shared helpers imported, not re-proved: D17b/DP/Tr2/Pf/P_Vchk_lib (             ,           minv_machine, l0_pre,
   dconst_vnote_d, vnote_d_n_fail, udecZ_length, reframe_sides).      the re-framings are [abstract]ed (the main Qed). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import H_frame_hdr2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_tr_V.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_Vchk_lib.   (*                                               *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_S06_VOP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ------------------------------------------------------------------ *)
(** ** small lemmas no shared module has (udecZ_length, minv_machine, l0_pre, dconst_vnote_d, vnote_d_n_fail, reframe_sides:
       P_Vchk_lib) *)
(* ------------------------------------------------------------------ *)
(** one cell out of a cell list (for the band word the r2 short-frame code reads) *)
Lemma rw_cells_pick : forall m A pre c post,
  rw_cells psegs m A (pre ++ c :: post) -> rw_cells psegs m (A + Z.of_nat (cells_size pre)) [c].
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

(** band word 20 (SPF + 80 + 160) is the short-frame format string (PSpFrame.const_cells) *)
Lemma spriv_fmt_short {rc : runConstT} : forall F s sv m, spriv F s sv m -> rw_cells psegs m (ac_sp F + 240) [C8 (Z_to_bv 64 P_FMT_SHORT)].
Proof.
  intros F s sv m (_ & (B & _) & _).
  destruct (cell_at_split (const_cells (ac_k F) (ps_af s) (ps_rep s)) 160 (C8 (Z_to_bv 64 P_FMT_SHORT)) (C8 (Z_to_bv 64 P_FMT_SHORT))
              ltac:(reflexivity)) as (pre & post & E & S & _).
  rewrite E in B. apply rw_cells_pick in B. rewrite S in B. unfold P_BAND_OFF in B.
  change (Z.of_nat 160) with 160 in B. replace (ac_sp F + 80 + 160) with (ac_sp F + 240) in B by lia. exact B.
Qed.

Section SegVOP.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the 11-15 hypotheses (P_fr_vop.v:52-53, :94-95) and the R3 site the 11-15 note_siteP became *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.
  Hypothesis HCHK : forall sub, 1 <= sub <= 7 -> V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp sub.
  Hypothesis HSNAP : V_snap_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (* minv_machine hp, l0_pre hp, dconst_vnote_d, vnote_d_n_fail, udecZ_length and the tactic reframe_sides: P_Vchk_lib *)

  (** the note site at the target's limits, with AMP's two laws (the site's LR_FRAME_law / LR_VM_law are the field shapes) *)
  Definition NOTE := note_siteP_r2 librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) TW (dtD_limits TGT) eq_refl eq_refl.

  Lemma frag_VOP_proof : frag_VOP_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold frag_VOP_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI ROOM FRM.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_pre hp F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. pose proof SP as (_ & _ & _ & _ & _ & FB1 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL.
    pose proof (vw_out_bytes _ WF) as ROB. pose proof (vw_alloc_n _ WF) as RAN. pose proof (vw_alloc_base _ WF) as RAB.
    pose proof (spriv_fmt_short F s sv m SPR) as FSH.
    unfold vroom in ROOM. destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    unfold lregsP, plregs, wz, P_V_OFF in *.
    (* the model's first step: avail *)
    unfold dsl_vopD. apply implMD_pure_bind. cbn [fst snd].
    apply implM_prefix.
    eapply (tr_VH _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c m FR fc); [lia| lia| exact V| exact WFC| exact MEMI| exact FSH| rewrite E18; lia| rewrite E19; lia| |].
    - (* V_short: the empty frame *)
      intros m' EQ V' MU' WM' MI'. apply evt_done. unfold plregs.
      rewrite E5, E3 in EQ. replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with true by (symmetry; apply N.eqb_eq; lia).
      unfold chk_enter, chk_fail. apply implMD_modify_bind. apply implMD_modify_bind.
      set (d2 := sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + 1)) (d_n_fail (sd_n_chk d (d_n_chk d + 1)) + 1)) true).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (fail_vmc (chk_vmc c))) by abstract (
        subst d2; let RL := fresh "RL" in pose proof REL as RL; unfold vm_rel, fail_vmc, chk_vmc in RL |- *; dvcbn_in RL; dvcbn;
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity; try congruence).
      assert (WF2 : vm_wf d2) by abstract (subst d2; destruct WF; constructor; dvcbn; try assumption; try lia).
      assert (SPR2 : spriv F s sv m') by abstract (eapply spriv_frame; [exact SPR| exact MU'| exact WM'| cbn; lia| cbn; lia]).
      assert (MINV2 : MINV F d2 st m') by abstract (
        (eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d2 st m m' _ c (fail_vmc (chk_vmc c)) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU'| exact WM'| exact MI'| exact V'| exact REL2| exact WF2]);
        try (subst d2; dvcbn; reflexivity); reframe_sides; (eapply spriv_band; exact SPR2)).
      assert (DC2 : dconst K d2) by (subst d2; exact DC).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by abstract (subst d2; dvcbn; lia).
      eapply implM_post_evt.
      { eapply (NOTE F K d2 st m' s sv FMT_expect_short _ [] P_FMT_SHORT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | abstract (vm_compute; reflexivity)
          | exact I
          | apply line_expect_short
          | abstract (vm_compute; reflexivity)
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      cbv beta. intros [[] d3] st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
      cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x3fc))) by (cbn; lia).
      eapply (tr_J_stub _ (addr! (AddrP.f_target_run + 0x3fc))); [cbn; tauto|]. apply evt_done.
      exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3fc))), t0, t1, t2, x8, x9, a0, a1, a2, a3, a4, a5, a6, a7, x18, x19, t3, t4, t5, t6, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
      eapply presP_trans; [| exact PR3].
      eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU'| exact WM'| unfold wbelow; repeat constructor; cbn; lia].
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
      assert (DI1 : dinv d1) by abstract (subst d1; destruct DI as [W L A H0 HB HID]; constructor; [destruct W; constructor; dvcbn; try assumption; lia| exact L| exact A| exact H0| exact HB| exact HID]).
      assert (DC1 : dconst K d1) by (subst d1; exact DC).
      assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (mv_pc c + 1))) by abstract (
        subst d1; let RL := fresh "RL" in pose proof REL as RL; unfold vm_rel, set_pc in RL |- *; dvcbn_in RL; dvcbn;
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity; try congruence).
      assert (RELC : vm_rel hp (ac_pay F) (ac_cfg F) (vchk_d d) (chk_vmc (set_pc c (mv_pc c + 1)))) by abstract (
        let RL := fresh "RL" in pose proof REL as RL; unfold vm_rel, vchk_d, chk_vmc, set_pc in RL |- *; dvcbn_in RL; dvcbn;
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity; try congruence).
      assert (DIC : dinv (vchk_d d)) by abstract (unfold vchk_d; destruct DI as [W L A H0 HB HID]; constructor; [destruct W; constructor; dvcbn; try assumption; lia| exact L| exact A| exact H0| exact HB| exact HID]).
      assert (DCC : dconst K (vchk_d d)) by exact DC.
      (* the MemInvP re-framings after the fetch (+ n_chk) stores: pc @V+16, n_chk @V+120 *)
      assert (MINV_of : forall m' c' d', (d' = d1 /\ c' = set_pc c (mv_pc c + 1)) \/ (d' = vchk_d d /\ c' = chk_vmc (set_pc c (mv_pc c + 1))) ->
                VAT psegs m' (ac_sp F + 520) c' -> munch [(ac_sp F + 536, ac_sp F + 544); (ac_sp F + 640, ac_sp F + 648)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
                MINV F d' st m' /\ spriv F s sv m' /\ presP F (winF F) m m').
      { abstract (intros m' c' d' CASE V' MU' WM' MI';
        assert (SPR' : spriv F s sv m') by (eapply spriv_frame; [exact SPR| exact MU'| exact WM'| cbn; lia| cbn; lia]);
        split; [| split; [exact SPR'| eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU'| exact WM'| unfold wbelow; repeat constructor; cbn; lia]]];
        destruct CASE as [[-> ->]|[-> ->]];
        [ (eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d d1 st m m' _ c _ LA LBL errv);
            try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                      | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU'| exact WM'| exact MI'| exact V'| exact REL1| exact (di_wf _ DI1)]);
          try (subst d1; dvcbn; reflexivity); reframe_sides; (eapply spriv_band; exact SPR')
        | (eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d (vchk_d d) st m m' _ c _ LA LBL errv);
            try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                      | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU'| exact WM'| exact MI'| exact V'| exact RELC| exact (di_wf _ DIC)]);
          try (unfold vchk_d; dvcbn; reflexivity); reframe_sides; (eapply spriv_band; exact SPR') ]). }
      apply implM_prefix.
      eapply (tr_VD _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c (to_bytes (d_prog d)) m FR fc); [lia| lia| exact V| exact WFC| exact MEMI| exact PB
        | rewrite to_bytes_length, E2; reflexivity| lia| rewrite E3, E5; lia| rewrite E5, E2; lia| rewrite E18; lia| | | |].
      + (* V_allocs *)
        intros m' S8 V' MU' WM' MI'. unfold plregs. rewrite SUBB in S8. rewrite S8. cbn [Z.eqb Pos.eqb DSL_VOP_SNAP DSL_VOP_ALLOCS].
        destruct (MINV_of m' _ _ (or_introl (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. apply implM_getD. apply implM_prefix.
        pose proof AEF as (_ & AEFN & _).
        eapply (tr_V8 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (d_alloc_n d) (set_pc c (mv_pc c + 1)) (Z_to_bv 64 (d_sched32 d)) m' FR fc);
          [lia| lia| exact V'| | exact MI'| | lia|].
        { destruct WFC; split; cbn; try assumption. unfold zu64 in *. lia. }
        { unfold PAEF_BLOCK in *. eapply rw_cells_transport; [exact AEFN| exact MU'| exact WM'| cbn; lia]. }
        intros y12 HY. apply evt_done. unfold plregs.
        assert (ATR : alloc_this_repeat d1 = (d_alloc_n d - mv_alloc_base c) mod 2^32).
        { unfold alloc_this_repeat. subst d1. dvcbn. rewrite E21. rewrite DslBytes.m32_mod. reflexivity. }
        pose proof (m32_range (d_alloc_n d1 - d_alloc_base d1)) as ATRR. change (m32 (d_alloc_n d1 - d_alloc_base d1)) with (alloc_this_repeat d1) in ATRR.
        assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (subst d1; dvcbn; lia).
        pose proof (udecZ_length (alloc_this_repeat d1)) as LN1.
        eapply implM_post_evt.
        { eapply (NOTE F K d1 st m' s sv FMT_allocs _ [PA_u (alloc_this_repeat d1)] P_FMT_ALLOCS []);
            [ exact SP | exact MINV1 | exact SPR1 | exact DC1
            | abstract (vm_compute; reflexivity)
            | cbn [args_static_r2 arg_static_r2 app]; split; [split; [lia| rewrite HY, <- ATR; reflexivity]| exact I]
            | apply line_allocs; lia
            | abstract (vm_compute; reflexivity)
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB1 | exact FRM ]. }
        cbv beta. intros [[] d3] st3 ms3 PO.
        destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
        cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x5e0))) by (cbn; lia).
        eapply (tr_J_stub _ (addr! (AddrP.f_target_run + 0x5e0))); [cbn; tauto|]. apply evt_done.
        exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x5e0))), t0, t1, t2, x8, x9, a0, a1, a2, a3, a4, a5, a6, a7, x18, x19, t3, t4, t5, t6, FR3, fc3, m3.
        split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. eapply presP_trans; [exact PR1| exact PR3].
      + (* V_snap *)
        intros m' S0 V' MU' WM' MI'. rewrite SUBB in S0. rewrite S0. cbn [Z.eqb DSL_VOP_SNAP].
        destruct (MINV_of m' _ _ (or_introl (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done.
        eapply implMD_mono.
        { eapply (HSNAP F K d1 st m' s sv); try eassumption.
          subst d1. unfold aroom. dvcbn. lia. }
        intros [[] d3] st3 ms3 (y1 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & z12 & y13 & y14 & y15 & z16 & y17 & y18 & y19 & y28 & y29 & y30 & y31 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3).
        exists y1, y5, y6, y7, y8, y9, y10, y11, z12, y13, y14, y15, z16, y17, y18, y19, y28, y29, y30, y31, FR3, fc3, m3.
        split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. eapply presP_trans; [exact PR1| exact PR3].
      + (* V_unknown: sub >= 9 *)
        intros m' y16 GE9 V' MU' WM' MI'. unfold plregs. rewrite SUBB in GE9 |- *.
        replace (sub =? DSL_VOP_SNAP) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_SNAP; lia).
        replace (sub =? DSL_VOP_ALLOCS) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_ALLOCS; lia).
        destruct (MINV_of m' _ _ (or_intror (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. unfold chk_enter. apply implMD_modify_bind.
        change (sd_n_chk d1 (d_n_chk d1 + 1)) with (vchk_d d).
        eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => fst r = false /\
                  exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m'' : mem),
                    ms' = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x33c4))) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19
                                  (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS)
                                  (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 255) t3 t4 t5 t6) FR' (Z_to_bv 64 P_T_FAIL) fc' None m'' (seg_rom psegs)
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
          apply evt_done. unfold plregs.
          eapply implMD_bind.
          { eapply (NOTE F K (vchk_d d) st m' s sv FMT_expect_unknown _ [PA_u sub] P_FMT_UNKNOWN []);
              [ exact SP | exact MINV1 | exact SPR1 | exact DCC
              | abstract (vm_compute; reflexivity)
              | cbn [args_static_r2 arg_static_r2 app]; split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]| exact I]
              | apply line_expect_unknown; lia
              | abstract (vm_compute; reflexivity)
              | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
              | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
              | apply bytes_at_nil; lia | unfold zlength, P_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB1 | exact FRM ]. }
          cbv beta. intros [] d3 st3 ms3 PO.
          destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
          cbn [snd] in MI3, ED3 |- *. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x33c4))) by (cbn; lia).
          apply implMD_ret. eapply (tr_F_stub _ (addr! (AddrP.f_target_run + 0x33c4))); [cbn; tauto|]. apply evt_done.
          split; [reflexivity|]. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR3, fc3, m3.
          split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [eapply presP_trans; [exact PR1| exact PR3]| exact ED3].
        * (* chk_fail *)
          intros ok d3 st3 ms3 (Hok & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
          cbn [fst snd] in Hok, ED3. subst ok. unfold chk_fail, modify. apply implMD_modify.
          destruct MI3 as (c3 & LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SC3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
          assert (DC3 : dconst K d3) by (rewrite ED3; apply dconst_vnote_d; exact DCC).
          pose proof (minv_machine hp F K d3 st3 m3 c3 LA3 LBL3 SP DC3 V3 REL3 WF3 CH3 HP3) as (WFC3 & _ & _ & _ & _ & _ & _ & B1' & B2' & B3' & B4' & B5' & B6').
          pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E19' & _).
          assert (NF3 : d_n_fail d3 = d_n_fail d) by (rewrite ED3, vnote_d_n_fail; unfold vchk_d; dvcbn; reflexivity).
          unfold P_V_OFF in V3.
          eapply (tr_Tfail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c3 m3 FR3 fc3); [lia| lia| exact V3| exact WFC3| exact MEMI3| rewrite E19', NF3; lia|].
          intros m4 V4 MU4 WM4 MI4. apply evt_done.
          assert (SPR4 : spriv F s sv m4) by abstract (eapply spriv_frame; [exact SPR3| exact MU4| exact WM4| cbn; lia| cbn; lia]).
          exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x33c4))), t0, t1, t2, x8, x9, (Z_to_bv 64 (mv_n_fail c3 + 1)), a1, a2, a3, a4, a5, a6, a7, x18, x19, t3, t4, t5, t6, FR3, fc3, m4.
          split; [reflexivity|]. split; [exact FRM3|].
          split.
          { abstract (
            (eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d3 _ st3 m3 m4 _ c3 (fail_vmc c3) LA3 LBL3 errv3);
              try first [exact V3| exact REL3| exact WF3| exact CH3| exact SC3| exact HP3| exact LR3| exact AEF3| exact SO3| exact PAY3| exact CFG3| exact IB13| exact IB23| exact IB33
                        | exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK| exact MU4| exact WM4| exact MI4| exact V4]);
            try (dvcbn; reflexivity); reframe_sides;
            [ (eapply spriv_band; exact SPR4)
            | (let RL := fresh "RL" in pose proof REL3 as RL; unfold vm_rel, fail_vmc in RL |- *; dvcbn_in RL; dvcbn;
               repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity; try congruence)
            | (destruct WF3; constructor; dvcbn; try assumption; try lia) ]). }
          split; [exact SPR4|]. eapply presP_trans; [exact PR3|].
          eapply (presP_of_munch F st3 (LA3 ++ LBL3)); [exact HP3| lia| exact MU4| exact WM4| unfold wbelow; repeat constructor; cbn; lia].
      + (* the seven CHECK arms *)
        intros m' y12 y15 y16' RANGE V' MU' WM' MI'. rewrite SUBB in RANGE.
        replace (sub =? DSL_VOP_SNAP) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_SNAP; lia).
        replace (sub =? DSL_VOP_ALLOCS) with false by (symmetry; apply Z.eqb_neq; unfold DSL_VOP_ALLOCS; lia).
        destruct (MINV_of m' _ _ (or_intror (conj eq_refl eq_refl)) V' MU' WM' MI') as (MINV1 & SPR1 & PR1).
        apply evt_done. unfold chk_enter. apply implMD_modify_bind.
        change (sd_n_chk d1 (d_n_chk d1 + 1)) with (vchk_d d).
        rewrite SUBB.
        eapply implMD_mono.
        { eapply (HCHK sub RANGE F K (vchk_d d) st m' s sv); try eassumption.
          - unfold vchk_d, aroom. dvcbn. lia.
          - unfold vchk_d. dvcbn. lia.
          - unfold vchk_d. dvcbn. subst sub. f_equal. lia.
          - rewrite E1. reflexivity.
          - rewrite E5. reflexivity.
          - unfold vchk_d. dvcbn. rewrite E3. reflexivity.
          - unfold vchk_d. dvcbn. rewrite E3. unfold wz. f_equal. lia. }
        intros [[] d3] st3 ms3 (y1 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & z12 & y13 & y14 & z15 & z16 & y17 & y18 & y19 & y28 & y29 & y30 & y31 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3).
        exists y1, y5, y6, y7, y8, y9, y10, y11, z12, y13, y14, z15, z16, y17, y18, y19, y28, y29, y30, y31, FR3, fc3, m3.
        split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. eapply presP_trans; [exact PR1| exact PR3].
  Qed.

  (** the segment *)
  Theorem P_S06_VOP_proof : frag_VOP_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof. exact frag_VOP_proof. Qed.
End SegVOP.
(* Print Assumptions P_S06_VOP_proof: in Chk_P_S06_VOP.v (   ). *)
