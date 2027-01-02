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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU note_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_V SU_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V4_SUB14_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma Z_nat_NSU : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.

 
Lemma slot_kindSU : forall (hp : option DslZlibS.zobj -> Z -> Prop) (d : DS) c i kd p n,
  hs_rel hp (d_h d) (mv_h c) -> vm_wf d -> 0 <= i < 16 -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) ->
  kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ 0 <= kd <= 64.
Proof.
  intros hp d c i kd p n HS WF IR NTH.
  pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
  assert (Hi : (Z.to_nat i < length (mv_h c))%nat) by (apply nth_error_Some; congruence).
  pose proof (hs_rel_nth hp _ _ (Z.to_nat i) h_empty (0, 0, 0) HS ltac:(lia)) as HR.
  rewrite (nth_error_nth _ _ (0, 0, 0) NTH) in HR. cbn [h_rel] in HR. destruct HR as (E1 & _).
  rewrite nthN_nth, Z_nat_NSU by lia.
  assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
  pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
  split; [exact E1| lia].
Qed.

 
 
 
 
Ltac note_sideSU LINE :=
  lazymatch goal with
  | |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity
  | |- fp_calls _ _ _ = [] => vm_compute; reflexivity
  | |- Pf_iface.args_static _ [] => exact I
  | |- renders _ _ _ => apply LINE
  | |- 1 <= zlength _ < _ => unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
  | |- Forall _ _ => repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
  | |- bytes_at _ _ _ _ => apply bytes_at_nil; lia
  | |- 8 * zlength _ <= _ => unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia
  end.

 
Ltac close_midSU ra ED3 :=
  cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
  destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
  cbn [snd] in *; rewrite (ret_pc_even ra) by (unfold SU_R_SHORT, SU_R_COUNT, SU_R_SLOT, SU_FAIL_TAIL; cbn; lia); apply implMD_ret.

 
Lemma presSU_winFSU_winSpSU : forall F m m', presSU F (winFSU F) m m' -> presSU F (winSpSU F) m m'.
Proof. intros F m m' H. eapply presSU_mono; [| exact H]. intros a Ha. unfold winSpSU. left. exact Ha. Qed.

 
Lemma rd_ok_entrySU {rc : runConstT} : forall (hp : option DslZlibS.zobj -> Z -> Prop) F (d : DS) m c,
  ac_sp F mod 16 = 0 -> ATOP <= ac_lo F -> ac_lo F + 65536 <= ac_sp F -> ac_sp F + SU_TR_FRAME <= 2^47 ->
  0 < blk_addr (ac_buf F) -> blk_addr (ac_buf F) < ac_cfg F -> ac_cfg F <= ac_pay F ->
  ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP ->
  VAT psegsUS m (ac_sp F + 432) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> vmc_wf c -> mem_inv psegsUS m ->
  bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> stk psegsUS m (ac_lo F) (ac_sp F) ->
  rd_okSU (ac_sp F) (ac_lo F) c (to_bytes (d_prog d)) m.
Proof.
  intros hp F d m c A16 ALO ASTK AB47 BP BC CP PE BE V REL WF WFC MI PAY ST.
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
  pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
  unfold SU_TR_FRAME in *.
  split; [exact V|]. split; [exact WFC|]. split; [exact MI|]. split; [unfold u8ro; rewrite E1; exact PAY|]. split; [| exact ST].
  unfold u8_pre, VSIZE. split; [exact WFC|].
  rewrite to_bytes_length. rewrite E1, E2, E3, E5. unfold zlength in *.
  repeat split; try lia.
Qed.

Section SegV4SU.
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
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvSU librep hp).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis TW : towrite_stmt.
   
  Hypothesis note_sitePSU : note_sitePSU_stmt.

  #[local] Abbreviation NOTE := (note_sitePSU librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_midSU librep hp).
  #[local] Abbreviation ADV := (minv_advanceSU librep hp LR_FRAME LR_VM).
  #[local] Abbreviation FIN := (chk_finishSU librep hp LR_FRAME LR_VM).

   
   
   
  Lemma V_slot_proofSU : V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 5.
  Proof using LR_FRAME LR_VM TW note_sitePSU.
    unfold V_check_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HS & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof (rd_ok_entrySU hp F d m c S4 S5 S6 S3 B1 B5 B6 B3 B2 ltac:(unfold SU_V_OFF in V; exact V) REL WF WFC MEMI PAY ST) as RD.
    pose proof (proj1 (proj2 SPR)) as SUC.
    unfold lregsSU, slregsSU, KLink.wz, SU_V_OFF, SU_TR_FRAME in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv rep m r st' ms' /\ dconstSU K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv rep m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT. cbn [Z.eqb Pos.eqb].
    apply implM_prefix'. change (SU_V_ENTRY 5) with SU_V_SLOT.
    set (slot := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (SLOT : znth (d_prog d) (d_pc d) = slot) by (subst slot; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (WANT : znth (d_prog d) (d_pc d + 1) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold slot in SR.
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    eapply (tr_S5SU _ (ac_sp F) rep (ac_lo F) (ac_k F) (ps_af s) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| unfold SU_TR_FRAME; lia| rewrite E1, E2; unfold zlength in *; lia| exact RD| exact SUC| | |]; fold slot want.
    -  
      intros LT. rewrite E5, E3 in LT.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_slot_short _ [] SU_FMT_SLOT_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_sideSU line_expect_slot_short .. | exact OB | exact FRM ]. }
      close_midSU SU_R_SHORT ED3.
      eapply tr_F_stubSU. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. lia.
    -  
      intros m' y13 GE SG RD' MU' WM'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. rewrite d_fe_sd_pcU, d_pc_sd_pcU, d_prog_sd_pcU, sd_pc_sd_pcU.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with true by (symmetry; apply Z.leb_le; lia).
      destruct RD' as (V' & _ & MI' & _ & _ & ST').
      destruct (ADV F K d st m m' s sv c (d_pc d + 2) _ SP SPR DC MC ltac:(lia) ltac:(unfold SU_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) ltac:(unfold SU_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_lengthU slot) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_slot_range _ [PA_u slot] SU_FMT_SLOT_RANGE []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_slot_range; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midSU SU_FAIL_TAIL ED3.
      apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presSU_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
    -  
      intros m' kd p n GE SL NTH RD' MU' WM'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d slot (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SLOT. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. rewrite d_fe_sd_pcU, d_pc_sd_pcU, d_prog_sd_pcU, sd_pc_sd_pcU.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      change (Z.of_N (DSL_HANDLES (dtD_limits TGT))) with 16. replace (16 <=? slot) with false by (symmetry; apply Z.leb_gt; lia).
      unfold handle_at. apply implMD_pure_bind. cbn [fst snd].
      destruct (slot_kindSU hp d c slot kd p n HS WF ltac:(lia) NTH) as (EKD & KDR).
      assert (EH : d_h (sd_pc d (d_pc d + 2)) = d_h d) by (dvcbn; reflexivity). rewrite EH, <- EKD.
      unfold kind_matches_u. rewrite (DslBytes.m32_mod kd). change DslBytes.two32 with (2^32). rewrite (Z.mod_small kd (2^32)) by lia.
      destruct RD' as (V' & _ & MI' & _ & _ & ST').
      destruct (ADV F K d st m m' s sv c (d_pc d + 2) _ SP SPR DC MC ltac:(lia) ltac:(unfold SU_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) ltac:(unfold SU_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      set (ok := kd =? want).
      pose proof (udecZ_lengthU slot) as LN1. pose proof (udecZ_lengthU want) as LN2. pose proof (sdecZ_lengthU kd) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_slot _ [PA_u slot; PA_u want; PA_i kd; PA_s (pass_fail ok)] SU_FMT_SLOT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [unfold pf_strSU; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_slot; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midSU SU_R_SLOT ED3.
      eapply (tr_ret_slotSU _ (ac_sp F) rep want kd); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presSU_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
  Qed.

   
   
   
  Lemma V_count_proofSU : V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 2.
  Proof using LR_FRAME LR_VM TW note_sitePSU.
    unfold V_check_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    pose proof (vw_steps _ WF) as C0. pose proof (vw_n_ok _ WF) as C1'. pose proof (vw_n_liberr _ WF) as C2'. pose proof (vw_n_skip _ WF) as C3'.
    pose proof (vw_budget _ WF) as CBU. pose proof (vw_step_max _ WF) as CSM.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof (rd_ok_entrySU hp F d m c S4 S5 S6 S3 B1 B5 B6 B3 B2 ltac:(unfold SU_V_OFF in V; exact V) REL WF WFC MEMI PAY ST) as RD.
    unfold lregsSU, slregsSU, KLink.wz, SU_V_OFF, SU_TR_FRAME in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv rep m r st' ms' /\ dconstSU K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv rep m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT. cbn [Z.eqb Pos.eqb].
    apply implM_prefix'. change (SU_V_ENTRY 2) with SU_V_COUNT.
    set (sel := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := u32_at4SU (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (SEL : znth (d_prog d) (d_pc d) = sel) by (subst sel; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold sel in SR.
    pose proof (u32_at4SU_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    assert (GOT : count_gotSU c sel = (if sel =? 0 then d_steps d else if sel =? 1 then d_n_ok d else if sel =? 2 then d_n_liberr d else d_n_skip d))
      by (unfold count_gotSU; rewrite E12, E13, E14, E15; reflexivity).
    assert (GR : 0 <= count_gotSU c sel < 2^64) by (rewrite GOT; destruct (sel =? 0); [lia|]; destruct (sel =? 1); [lia|]; destruct (sel =? 2); lia).
     
    assert (U32 : forall st0, 5 <= d_fe d - d_pc d ->
              @dsl_u32 PState bptr DslZlibS.zt DslZlibS.zobj (sd_pc d (d_pc d + 1)) st0 = Monad.mret (want, sd_pc d (d_pc d + 5)) st0).
    { intros st0 GE5. rewrite dsl_u32_evalU, (u32DU_fun (sd_pc d (d_pc d + 1))) by (first [exact (vw_prog _ WF)| rewrite d_pc_sd_pcU; lia]).
      rewrite d_fe_sd_pcU, d_prog_sd_pcU, d_pc_sd_pcU, sd_pc_sd_pcU. rewrite u32_fun_in4SU by lia.
      cbn [fst snd]. replace (d_pc d + 1 + 4) with (d_pc d + 5) by lia. subst want. rewrite E3. reflexivity. }
    eapply (tr_S2SU _ (ac_sp F) rep (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| unfold SU_TR_FRAME; lia| rewrite E1, E2; unfold zlength in *; lia| exact RD| | |]; fold sel want.
    -  
      intros LT. rewrite E5, E3 in LT.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_count_short _ [] SU_FMT_COUNT_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_sideSU line_expect_count_short .. | exact OB | exact FRM ]. }
      close_midSU SU_R_SHORT ED3.
      eapply tr_F_stubSU. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. lia.
    -  
      intros m' y13 GE SG RD' MU' WM'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d sel (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SEL. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 5)) st); [exact (U32 st GE)|].
      apply implMD_getD. replace (3 <? sel) with true by (symmetry; apply Z.ltb_lt; lia).
      destruct RD' as (V' & _ & MI' & _ & _ & ST').
      destruct (ADV F K d st m m' s sv c (d_pc d + 5) _ SP SPR DC MC ltac:(lia) ltac:(unfold SU_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, rdWSU, SU_V_OFF; repeat constructor; cbn; lia) ltac:(unfold rdWSU, SU_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 5)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_lengthU sel) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 5)) st m' s sv FMT_expect_count_unknown _ [PA_u sel] SU_FMT_COUNT_UNKNOWN []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_count_unknown; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midSU SU_FAIL_TAIL ED3.
      apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presSU_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
    -  
      intros m' GE SL RD' MU' WM'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (5 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d sel (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite SEL. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 5)) st); [exact (U32 st GE)|].
      apply implMD_getD. replace (3 <? sel) with false by (symmetry; apply Z.ltb_ge; lia).
      assert (GOT2 : (if sel =? 0 then d_steps (sd_pc d (d_pc d + 5)) else if sel =? 1 then d_n_ok (sd_pc d (d_pc d + 5)) else if sel =? 2 then d_n_liberr (sd_pc d (d_pc d + 5)) else d_n_skip (sd_pc d (d_pc d + 5)))
                     = count_gotSU c sel) by (rewrite GOT; dvcbn; reflexivity).
      rewrite ?GOT2.
      destruct RD' as (V' & _ & MI' & _ & _ & ST').
      destruct (ADV F K d st m m' s sv c (d_pc d + 5) _ SP SPR DC MC ltac:(lia) ltac:(unfold SU_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, rdWSU, SU_V_OFF; repeat constructor; cbn; lia) ltac:(unfold rdWSU, SU_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 5)) + 239 < 2^63) by (dvcbn; lia).
      set (got := count_gotSU c sel) in *. set (ok := want =? got).
      pose proof (udecZ_lengthU sel) as LN1. pose proof (udecZ_lengthU want) as LN2. pose proof (udecZ_lengthU got) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 5)) st m' s sv FMT_expect_count _ [PA_u sel; PA_lu want; PA_lu got; PA_s (pass_fail ok)] SU_FMT_COUNT []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [lia| split; [lia| split; [unfold pf_strSU; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_count; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midSU SU_R_COUNT ED3.
      eapply (tr_ret_countSU _ (ac_sp F) rep want got); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presSU_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
  Qed.

   
  Theorem SU_V4_SUB14_proof :
    V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 2
    /\ V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 5.
  Proof using LR_FRAME LR_VM TW note_sitePSU. split; [exact V_count_proofSU| exact V_slot_proofSU]. Qed.
End SegV4SU.
