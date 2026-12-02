(*                           (api r2          UBSAN, pin                     , lps         ): the proof of segment U_V4_SUB14,
   statements D17b/DU/Tr2/Seg/U_V_stmts.V_check_stmt 2 (the VM sub-op table word 1 = CHECK sub 2 "count", entry
   P_V_COUNT = target_run+0x1ca8) and V_check_stmt 5 (word 4 = CHECK sub 5 "slot", entry P_V_SLOT = target_run+0x1c48); exit the
   join P_JOIN = target_run+0x29a4, directly or through the fail tail P_T_FAIL = target_run+0x1f3c and chk_fail.
   Route: the 11-15 D17b/DP/Sp/P_fr_vchk.v V_count_proof (l.523) and V_slot_proof (l.406), the same steps, on the r2 UBSan machine
   walks D17b/DU/Tr2/Pf/U_V4_SUB14_walk (mine: tr_V2u, tr_V5u, tr_Rcount, tr_Rslot; 11-15 P_tr_Vc.v tr_V2 l.429, tr_V5 l.318,
   tr_Twg_retA8 l.404, tr_Twg_ret80 l.303). 11-15 P_fr_td.v:242 slot_facts is used only for the kind equation and range, which
   follow from vm_rel / vm_wf: proved here as slot_kind4 (RULING    ), no librep law needed.
   Built / published modules used (           ,    ):       D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv}, Seg/{SegBase, U_V_stmts},
   Sp/PA_fr_lib (      ), D17b/DU/Sp/{U_u8, U_u32};              's D17b/DU/Tr2/Pf/U_S06_VOP_wH (          tr_F_stub);
                's D17b/DU/Tr2/Pf/U_Vchk_lib (c996146c: chk_finish, minv_machine, rd_ok, rdW, readers, dconst_vnote_d,
   vnote_d_n_fail, implMD_bind_eval);              's D17b/DU/Tr2/Pf/U_Vchk_lib2 (2fb04733: l0_pre, l0_rd, minv_advance,
   udecZ_length, sdecZ_length, close_mid).
   Section hypotheses (        R1,    , R3,    ;              section 2):
     LR_FRAME, LR_VM  = the 11-15 AMP (P_fr_vchk.v:47, arm_machP) carried as the two fields this proof uses (lr_frame, lr_vm),
                        in the shapes LR_FRAME_law / LR_VM_law of                                 ;
     TW               = P_fr_vchk.v:48 (towrite_stmt, D17b/DU/Pf/F_printf_iface);
     note_siteP_r2    = the 11-15 note_siteP (P_fr_note.v:423), used at P_fr_vchk.v:53 (NOTE): the DU site
                                                         (             , md5         ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg F_allocinj RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S06_VOP_wH U_Vchk_lib U_Vchk_lib2 U_V4_SUB14_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the kind of V's handle slot [i] is the model's (11-15 P_fr_td.v:242 slot_facts, the two conjuncts V_slot_proof uses;    ) *)
Lemma slot_kind4 : forall (hp : option DslZlib.zobj -> Z -> Prop) PAY CFG (d : DS) c i kd p n,
  vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= i < 16 -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) ->
  kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ 0 <= kd <= 64.
Proof.
  intros hp PAY CFG d c i kd p n REL WF IR NTH.
  pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
  pose proof (vw_h_len _ WF) as DL.
  pose proof HS as HR. eapply hs_rel_nth with (i := Z.to_nat i) (e0 := h_empty) (c0 := (0, 0, 0)) in HR; [| lia].
  rewrite (nth_error_nth _ _ _ NTH) in HR. cbn in HR. destruct HR as (EK & _).
  rewrite nthN_nth, Z_N_nat. split; [exact EK|].
  assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
  pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _]. lia.
Qed.

(* =================================================================== *)
(** ** The segment *)
(* =================================================================== *)
Section FrVchk4.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (** the 11-15 AMP (P_fr_vchk.v:47, arm_machP) carried as the two fields this proof uses (RULING    ) *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  (** 11-15 P_fr_vchk.v:48 *)
  Hypothesis TW : towrite_stmt.
  (** the callee dsl_vnote at target_run+0x1d0c, +0x1f38, +0x2740 and +0x2774 (11-15 P_fr_note.v:423 note_siteP, used at
      P_fr_vchk.v:53; site D17b/DU/Tr2/Sites/note_siteP_r2) *)
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  #[local] Abbreviation NOTE := (note_siteP_r2 librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_mid librep hp).

  (** U_Vchk_lib2.close_mid with the return-address constant [ra] unfolded for the range side goal (11-15 P_fr_vchk.v:206) *)
  Local Ltac close_mid4 ra ED3 :=
    cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
    destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
    cbn [snd] in *; rewrite (ret_pc_even ra) by (unfold ra; cbn; lia); apply implMD_ret.

  (* ------------------------------------------------------------------ *)
  (** ** sub 5: slot (11-15 P_fr_vchk.v:406) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_slot_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 5.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    assert (RD : rd_ok (ac_sp F) (ac_lo F) c (to_bytes (d_prog d)) m) by (eapply l0_rd; eassumption).
    assert (PL0 : u8ro psegs m (mv_prog c) (to_bytes (d_prog d)) /\ u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d))
                  /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c) by (eapply l0_pre; eassumption).
    destruct PL0 as (_ & _ & PLO & _).
    pose proof SPR as (_ & _ & _ & BND & _).
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    unfold lregsP, wz in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LR_FRAME LR_VM F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 5) with P_V_SLOT.
    set (slot := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (SLOT : znth (d_prog d) (d_pc d) = slot) by (subst slot; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (WANT : znth (d_prog d) (d_pc d + 1) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold slot in SR.
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    eapply (tr_V5u _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) (ac_k F) (ps_af s) (ps_rep s) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| unfold P_TR_FRAME; lia| exact PLO| exact RD| exact BND| | |]; fold slot want.
    - (* fewer than 2 operand bytes: the short line, ret false *)
      intros LT. rewrite E5, E3 in LT.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_slot_short _ [] P_FMT_SLOT_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC
          | vm_compute; reflexivity
          | exact I
          | apply line_expect_slot_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM ]. }
      close_mid4 P_R_SHORT4 ED3.
      apply tr_F_stub. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      rewrite ED3, vnote_d_n_fail. lia.
    - (* slot out of range: the range FAIL line, ret false *)
      intros m' y13 GE SG RD' MU' WM'. rewrite E5, E3 in GE.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; lia).
      destruct RD' as (V' & _ & MI' & _ & _ & ST'). rewrite E3 in V'.
      destruct (minv_advance librep hp LR_FRAME LR_VM F K d st m m' s sv c LA LBL errv (d_pc d + 2) _ SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) V' MU' WM' ltac:(unfold wbelow, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length slot) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_slot_range _ [PA_u slot] P_FMT_SLOT_RANGE []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_slot_range; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid4 P_T_FAIL ED3.
      apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
    - (* the line: ret ((unsigned)h[slot].kind == kind) *)
      intros m' kd p n GE SL NTH RD' MU' WM'. rewrite E5, E3 in GE.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
      unfold handle_at. apply implMD_pure_bind. cbn [fst snd].
      destruct (slot_kind4 hp (ac_pay F) (ac_cfg F) d c slot kd p n REL WF ltac:(lia) NTH) as (EKD & KR).
      assert (EH : d_h (sd_pc d (d_pc d + 2)) = d_h d) by (dvcbn; reflexivity). rewrite EH, <- EKD.
      unfold kind_matches_u. rewrite (DslBytes.m32_mod kd). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kd (2^32)) by lia.
      destruct RD' as (V' & _ & MI' & _ & _ & ST'). rewrite E3 in V'.
      destruct (minv_advance librep hp LR_FRAME LR_VM F K d st m m' s sv c LA LBL errv (d_pc d + 2) _ SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) V' MU' WM' ltac:(unfold wbelow, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      set (ok := kd =? want).
      pose proof (udecZ_length slot) as LN1. pose proof (udecZ_length want) as LN2. pose proof (sdecZ_length kd) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_slot _ [PA_u slot; PA_u want; PA_i kd; PA_s (pass_fail ok)] P_FMT_SLOT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia;
            split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [unfold pf_str4; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_slot; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid4 P_R_SLOT ED3.
      eapply (tr_Rslot _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) want kd); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** sub 2: count (11-15 P_fr_vchk.v:523) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_count_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    pose proof (wf_steps c WFC) as C0. pose proof (wf_n_ok c WFC) as C1. pose proof (wf_n_liberr c WFC) as C2. pose proof (wf_n_skip c WFC) as C3.
    unfold zu64 in C0, C1, C2, C3.
    assert (RD : rd_ok (ac_sp F) (ac_lo F) c (to_bytes (d_prog d)) m) by (eapply l0_rd; eassumption).
    assert (PL0 : u8ro psegs m (mv_prog c) (to_bytes (d_prog d)) /\ u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d))
                  /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c) by (eapply l0_pre; eassumption).
    destruct PL0 as (_ & _ & PLO & _).
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    unfold lregsP, wz in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LR_FRAME LR_VM F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 2) with P_V_COUNT.
    set (sel := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := u32_at4 (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (SEL : znth (d_prog d) (d_pc d) = sel) by (subst sel; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold sel in SR.
    pose proof (u32_at4_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    assert (GOT : count_got4 c sel = (if sel =? 0 then d_steps d else if sel =? 1 then d_n_ok d else if sel =? 2 then d_n_liberr d else d_n_skip d))
      by (unfold count_got4; rewrite E12, E13, E14, E15; reflexivity).
    assert (GR : 0 <= count_got4 c sel < 2^64) by (unfold count_got4; destruct (sel =? 0); [lia|]; destruct (sel =? 1); [lia|]; destruct (sel =? 2); lia).
    eapply (tr_V2u _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| unfold P_TR_FRAME; lia| exact PLO| exact RD| | |]; fold sel want.
    - (* fewer than 5 operand bytes: the short line, ret false *)
      intros LT. rewrite E5, E3 in LT.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_count_short _ [] P_FMT_COUNT_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC
          | vm_compute; reflexivity
          | exact I
          | apply line_expect_count_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM ]. }
      close_mid4 P_R_SHORT4 ED3.
      apply tr_F_stub. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      rewrite ED3, vnote_d_n_fail. lia.
    - (* sel > 3: the unknown FAIL line, ret false *)
      intros m' y13 GE SG RD' MU' WM'. rewrite E5, E3 in GE.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d sel (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SEL. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 5)) st).
      { rewrite dsl_u32_eval, (u32D_fun (sd_pc d (d_pc d + 1))) by (rewrite ?d_prog_sd_pc, ?d_pc_sd_pc; first [exact (vw_prog _ WF)| lia]).
        rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite (u32_fun_in4 _ _ (d_pc d + 1)) by lia. cbn [fst snd].
        replace (d_pc d + 1 + 4) with (d_pc d + 5) by lia. subst want. rewrite E3. reflexivity. }
      apply implM_getD. replace (3 <? sel) with true by (symmetry; apply Z.ltb_lt; lia).
      destruct RD' as (V' & _ & MI' & _ & _ & ST'). rewrite E3 in V'.
      destruct (minv_advance librep hp LR_FRAME LR_VM F K d st m m' s sv c LA LBL errv (d_pc d + 5) _ SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) V' MU' WM' ltac:(unfold wbelow, rdW, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold rdW, P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 5)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length sel) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 5)) st m' s sv FMT_expect_count_unknown _ [PA_u sel] P_FMT_COUNT_UNKNOWN []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_count_unknown; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid4 P_T_FAIL ED3.
      apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
    - (* the line: ret (want =? counter[sel]) *)
      intros m' GE SL RD' MU' WM'. rewrite E5, E3 in GE.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d sel (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SEL. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 5)) st).
      { rewrite dsl_u32_eval, (u32D_fun (sd_pc d (d_pc d + 1))) by (rewrite ?d_prog_sd_pc, ?d_pc_sd_pc; first [exact (vw_prog _ WF)| lia]).
        rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite (u32_fun_in4 _ _ (d_pc d + 1)) by lia. cbn [fst snd].
        replace (d_pc d + 1 + 4) with (d_pc d + 5) by lia. subst want. rewrite E3. reflexivity. }
      apply implM_getD. replace (3 <? sel) with false by (symmetry; apply Z.ltb_ge; lia).
      assert (GOT2 : (if sel =? 0 then d_steps (sd_pc d (d_pc d + 5)) else if sel =? 1 then d_n_ok (sd_pc d (d_pc d + 5))
                      else if sel =? 2 then d_n_liberr (sd_pc d (d_pc d + 5)) else d_n_skip (sd_pc d (d_pc d + 5))) = count_got4 c sel)
        by (rewrite GOT; dvcbn; reflexivity).
      rewrite GOT2.
      destruct RD' as (V' & _ & MI' & _ & _ & ST'). rewrite E3 in V'.
      destruct (minv_advance librep hp LR_FRAME LR_VM F K d st m m' s sv c LA LBL errv (d_pc d + 5) _ SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) V' MU' WM' ltac:(unfold wbelow, rdW, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold rdW, P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 5)) + 239 < 2^63) by (dvcbn; lia).
      set (got := count_got4 c sel) in *. set (ok := want =? got).
      pose proof (udecZ_length sel) as LN1. pose proof (udecZ_length want) as LN2. pose proof (udecZ_length got) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 5)) st m' s sv FMT_expect_count _ [PA_u sel; PA_lu want; PA_lu got; PA_s (pass_fail ok)] P_FMT_COUNT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia;
            split; [split; [lia| apply Z.mod_small; lia]| split; [lia| split; [lia| split; [unfold pf_str4; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_count; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid4 P_R_COUNT ED3.
      eapply (tr_Rcount _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) want got); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
  Qed.

  (** the segment U_V4_SUB14: both statements *)
  Theorem U_V4_SUB14_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 2
                             /\ V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 5.
  Proof. split; [exact V_count_proof| exact V_slot_proof]. Qed.
End FrVchk4.
