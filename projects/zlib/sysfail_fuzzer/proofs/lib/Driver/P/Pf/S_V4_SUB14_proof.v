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
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP.Sp Require Import PSpMD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_vop_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS note_sitePS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_tr_V S_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V4_SUB14_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.

 
Lemma slot_kindS : forall (hp : option DslZlibS.zobj -> Z -> Prop) (d : DS) c i kd p n,
  hs_rel hp (d_h d) (mv_h c) -> vm_wf d -> 0 <= i < 16 -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) ->
  kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ 0 <= kd <= 64.
Proof.
  intros hp d c i kd p n HS WF IR NTH.
  pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
  assert (Hi : (Z.to_nat i < length (mv_h c))%nat) by (apply nth_error_Some; congruence).
  pose proof (hs_rel_nth hp _ _ (Z.to_nat i) h_empty (0, 0, 0) HS ltac:(lia)) as HR.
  rewrite (nth_error_nth _ _ (0, 0, 0) NTH) in HR. cbn [h_rel] in HR. destruct HR as (E1 & _).
  rewrite nthN_nth, Z_nat_N by lia.
  assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
  pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
  split; [exact E1| lia].
Qed.

 
Lemma u32_funP_in : forall fe payload pc, 0 <= pc -> pc + 4 <= fe -> u32_funP fe payload pc = (u32_at payload pc, pc + 4).
Proof.
  intros fe payload pc H0 H4. unfold u32_funP, u16_fun, obyte, u32_at.
  replace (pc <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1 + 1 <? fe) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (pc + 1 + 1) with (pc + 2) by lia. replace (pc + 2 + 1) with (pc + 3) by lia. f_equal. lia.
Qed.

 
 
 
 
Ltac note_sideS LINE :=
  lazymatch goal with
  | |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity
  | |- fp_calls _ _ _ = [] => vm_compute; reflexivity
  | |- Pf_iface.args_static _ [] => exact I
  | |- renders _ _ _ => apply LINE
  | |- 1 <= zlength _ < _ => unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
  | |- Forall _ _ => repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
  | |- bytes_at _ _ _ _ => apply bytes_at_nil; lia
  | |- 8 * zlength _ <= _ => unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia
  end.

 
Ltac close_midS ra ED3 :=
  cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
  destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
  cbn [snd] in *; rewrite (ret_pc_even ra) by (cbn; lia); apply implMD_ret.

 
Lemma presS_winFS_winSpS : forall F m m', presS F (winFS F) m m' -> presS F (winSpS F) m m'.
Proof. intros F m m' H. eapply presS_mono; [| exact H]. intros a Ha. unfold winSpS. left. exact Ha. Qed.

Section SegV4S.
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

  #[local] Abbreviation NOTE := (note_sitePS librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_midS librep hp).
  #[local] Abbreviation ADV := (minv_advanceS librep hp LR_FRAME LR_VM).
  #[local] Abbreviation FIN := (chk_finishS librep hp LR_FRAME LR_VM).

   
   
   
  Lemma V_slot_proofS : V_check_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 5.
  Proof using LR_FRAME LR_VM TW note_sitePS.
    unfold V_check_stmtS. intros F K d st m s sv x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX).
    pose proof (minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HS & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    assert (PB : u8ro psegsS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    unfold lregsS, slregs, KLink.wz, S_V_OFF, S_TR_FRAME in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconstS K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (S_V_ENTRY 5) with S_V_SLOT.
    replace (Z_to_bv 64 (d_fe d)) with (Z_to_bv 64 (mv_frame_end c) : word) by (rewrite E5; reflexivity).
    replace (Z_to_bv 64 (d_pc d)) with (Z_to_bv 64 (mv_pc c) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (d_pc d - 1)) with (Z_to_bv 64 (mv_pc c - 1) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (ac_pay F)) with (Z_to_bv 64 (mv_prog c) : word) by (rewrite E1; reflexivity).
    set (slot := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (SLOT : znth (d_prog d) (d_pc d) = slot) by (subst slot; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (WANT : znth (d_prog d) (d_pc d + 1) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold slot in SR.
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    eapply (tr_S5 _ (ac_sp F) c (to_bytes (d_prog d)) m FR fc);
      [lia| unfold S_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact PB| rewrite to_bytes_length, E2; reflexivity
      | rewrite E1, E2; unfold zlength in *; lia| rewrite E3, E5; lia| rewrite E5, E2; lia| | |]; fold slot want.
    -  
      intros LT. rewrite E5, E3 in LT |- *.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_slot_short _ [] S_FMT_SLOT_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_sideS line_expect_slot_short .. | exact OB | exact FRM ]. }
      close_midS (addr! (AddrPS.f_target_run + 0x6a4)) ED3.
      eapply tr_F_stubS. apply evt_done.
      split; [| rewrite ED3; apply dconstS_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failS. lia.
    -  
      intros m' y13 y14 GE SG V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; lia).
      assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (ADV F K d st m m' s sv c (d_pc d + 2) _ SP SPR DC MC ltac:(lia) ltac:(unfold S_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) ltac:(unfold S_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length slot) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_slot_range _ [PA_u slot] S_FMT_SLOT_RANGE []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_slot_range; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midS (addr! (AddrPS.f_target_run + 0xbc8)) ED3.
      apply evt_done.
      split; [| rewrite ED3; apply dconstS_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presS_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failS. dvcbn. lia.
    -  
      intros m' kd p n GE SL NTH V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
      unfold handle_at. apply implMD_pure_bind. cbn [fst snd].
      destruct (slot_kindS hp d c slot kd p n HS WF ltac:(lia) NTH) as (EKD & KDR).
      assert (EH : d_h (sd_pc d (d_pc d + 2)) = d_h d) by (dvcbn; reflexivity). rewrite EH, <- EKD.
      unfold kind_matches_u. rewrite (DslBytes.m32_mod kd). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kd (2^32)) by lia.
      assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (ADV F K d st m m' s sv c (d_pc d + 2) _ SP SPR DC MC ltac:(lia) ltac:(unfold S_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) ltac:(unfold S_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      set (ok := kd =? want).
      pose proof (udecZ_length slot) as LN1. pose proof (udecZ_length want) as LN2. pose proof (sdecZ_length kd) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_slot _ [PA_u slot; PA_u want; PA_i kd; PA_s (pass_fail ok)] S_FMT_SLOT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [unfold pf_strS; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_slot; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midS (addr! (AddrPS.f_target_run + 0xaf8)) ED3.
      eapply (tr_ret_slotS _ (ac_sp F) want kd); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconstS_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presS_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failS. dvcbn. lia.
  Qed.

   
   
   
  Lemma V_count_proofS : V_check_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 2.
  Proof using LR_FRAME LR_VM TW note_sitePS.
    unfold V_check_stmtS. intros F K d st m s sv x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX).
    pose proof (minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    pose proof (vw_steps _ WF) as C0. pose proof (vw_n_ok _ WF) as C1'. pose proof (vw_n_liberr _ WF) as C2'. pose proof (vw_n_skip _ WF) as C3'.
    pose proof (vw_budget _ WF) as CBU. pose proof (vw_step_max _ WF) as CSM.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    assert (PB : u8ro psegsS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    unfold lregsS, slregs, KLink.wz, S_V_OFF, S_TR_FRAME in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconstS K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (S_V_ENTRY 2) with S_V_COUNT.
    replace (Z_to_bv 64 (d_fe d)) with (Z_to_bv 64 (mv_frame_end c) : word) by (rewrite E5; reflexivity).
    replace (Z_to_bv 64 (d_pc d)) with (Z_to_bv 64 (mv_pc c) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (d_pc d - 1)) with (Z_to_bv 64 (mv_pc c - 1) : word) by (rewrite E3; reflexivity).
    replace (Z_to_bv 64 (ac_pay F)) with (Z_to_bv 64 (mv_prog c) : word) by (rewrite E1; reflexivity).
    set (sel := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := u32_at (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (SEL : znth (d_prog d) (d_pc d) = sel) by (subst sel; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold sel in SR.
    pose proof (u32_at_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    assert (GOT : count_got c sel = (if sel =? 0 then d_steps d else if sel =? 1 then d_n_ok d else if sel =? 2 then d_n_liberr d else d_n_skip d))
      by (unfold count_got; rewrite E12, E13, E14, E15; reflexivity).
    assert (GR : 0 <= count_got c sel < 2^64) by (rewrite GOT; destruct (sel =? 0); [lia|]; destruct (sel =? 1); [lia|]; destruct (sel =? 2); lia).
     
    assert (U32 : forall st0, 5 <= d_fe d - d_pc d ->
              @dsl_u32 PState bptr DslZlibS.zt DslZlibS.zobj (sd_pc d (d_pc d + 1)) st0 = Monad.mret (want, sd_pc d (d_pc d + 5)) st0).
    { intros st0 GE5. rewrite dsl_u32_eval, (u32D_fun (sd_pc d (d_pc d + 1))) by (first [exact (vw_prog _ WF)| cbn; lia]).
      rewrite d_fe_sd_pc, d_prog_sd_pc, d_pc_sd_pc, sd_pc_sd_pc. rewrite u32_funP_in by lia.
      replace (d_pc d + 1 + 4) with (d_pc d + 5) by lia. subst want. rewrite E3. reflexivity. }
    eapply (tr_S2 _ (ac_sp F) c (to_bytes (d_prog d)) m FR fc);
      [lia| unfold S_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact PB| rewrite to_bytes_length, E2; reflexivity
      | rewrite E1, E2; unfold zlength in *; lia| rewrite E3, E5; lia| rewrite E5, E2; lia| | |]; fold sel want.
    -  
      intros LT. rewrite E5, E3 in LT |- *.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_count_short _ [] S_FMT_COUNT_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_sideS line_expect_count_short .. | exact OB | exact FRM ]. }
      close_midS (addr! (AddrPS.f_target_run + 0x6a4)) ED3.
      eapply tr_F_stubS. apply evt_done.
      split; [| rewrite ED3; apply dconstS_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failS. lia.
    -  
      intros m' y13 y14 y15' y16' GE SG V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d sel (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SEL. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 5)) st); [exact (U32 st GE)|].
      apply implM_getD. replace (3 <? sel) with true by (symmetry; apply Z.ltb_lt; lia).
      assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (ADV F K d st m m' s sv c (d_pc d + 5) _ SP SPR DC MC ltac:(lia) ltac:(unfold S_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) ltac:(unfold S_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 5)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length sel) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 5)) st m' s sv FMT_expect_count_unknown _ [PA_u sel] S_FMT_COUNT_UNKNOWN []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_count_unknown; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midS (addr! (AddrPS.f_target_run + 0xbc8)) ED3.
      apply evt_done.
      split; [| rewrite ED3; apply dconstS_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presS_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failS. dvcbn. lia.
    -  
      intros m' y16' GE SL V' MU' WM' MI'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d sel (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SEL. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 5)) st); [exact (U32 st GE)|].
      apply implM_getD. replace (3 <? sel) with false by (symmetry; apply Z.ltb_ge; lia).
      assert (GOT2 : (if sel =? 0 then d_steps (sd_pc d (d_pc d + 5)) else if sel =? 1 then d_n_ok (sd_pc d (d_pc d + 5)) else if sel =? 2 then d_n_liberr (sd_pc d (d_pc d + 5)) else d_n_skip (sd_pc d (d_pc d + 5)))
                     = count_got c sel) by (rewrite GOT; dvcbn; reflexivity).
      rewrite ?GOT2.
      assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia]).
      destruct (ADV F K d st m m' s sv c (d_pc d + 5) _ SP SPR DC MC ltac:(lia) ltac:(unfold S_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) ltac:(unfold S_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 5)) + 239 < 2^63) by (dvcbn; lia).
      set (got := count_got c sel) in *. set (ok := want =? got).
      pose proof (udecZ_length sel) as LN1. pose proof (udecZ_length want) as LN2. pose proof (udecZ_length got) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 5)) st m' s sv FMT_expect_count _ [PA_u sel; PA_lu want; PA_lu got; PA_s (pass_fail ok)] S_FMT_COUNT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [lia| split; [lia| split; [unfold pf_strS; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_count; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midS (addr! (AddrPS.f_target_run + 0xb20)) ED3.
      eapply (tr_ret_countS _ (ac_sp F) want got); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconstS_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presS_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failS. dvcbn. lia.
  Qed.

   
  Theorem S_V4_SUB14_proof :
    V_check_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 2
    /\ V_check_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 5.
  Proof using LR_FRAME LR_VM TW note_sitePS. split; [exact V_count_proofS| exact V_slot_proofS]. Qed.
End SegV4S.
