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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V4_SUB14_walk SU_V4_SUB14_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V3_SUB23_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma ZN_eqbV23SU : forall (a : Z) (g : N), 0 <= a -> (Z.to_N a =? g)%N = (a =? Z.of_N g).
Proof.
  intros a g Ha. destruct (Z.eqb_spec a (Z.of_N g)) as [E|NE].
  - apply N.eqb_eq. lia.
  - apply N.eqb_neq. lia.
Qed.

 
Lemma live_cnt_relSU : forall (hp : option DslZlibS.zobj -> Z -> Prop) kind (dh : list (handle DslZlibS.zobj)) (mh : list (Z * Z * Z)),
  hs_rel hp dh mh ->
  Z.of_N (DslBytes.lengthN (filter (fun e => negb (h_kind e =? 0) && ((kind =? 0) || kind_matches_u (h_kind e) kind)) dh)) = live_cntSU kind mh.
Proof.
  intros hp kind dh. unfold kind_matches_u, DslBytes.m32, DslBytes.ones32.
  induction dh as [|e dh IH]; intros [|[[kd p] n] mh] R; cbn [hs_rel] in R; try contradiction.
  - reflexivity.
  - destruct R as [[Ek [_ [_ En]]] R']. subst kd. cbn [live_cntSU]. unfold live_hitSU.
    destruct (negb (h_kind e =? 0) && ((kind =? 0) || (Z.land (h_kind e) 4294967295 =? kind))) eqn:EB.
    + rewrite list_basics.list.filter_cons_True by (rewrite EB; exact I). cbn [DslBytes.lengthN]. rewrite N2Z.inj_succ, (IH mh R'). lia.
    + rewrite list_basics.list.filter_cons_False by (rewrite EB; exact id). rewrite (IH mh R'). lia.
Qed.

 
Ltac close_midV23SU ra ED3 :=
  cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
  destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
  cbn [snd] in *; rewrite (ret_pc_even ra) by (unfold SU_R_SHORT, SU_R_LAST, SU_R_SLOT, SU_FAIL_TAIL; cbn; lia); apply implMD_ret.

Section SegV23SU.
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

  #[local] Abbreviation NOTE := (note_sitePSU librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_midSU librep hp).
  #[local] Abbreviation ADV := (minv_advanceSU librep hp LR_FRAME LR_VM).
  #[local] Abbreviation FIN := (chk_finishSU librep hp LR_FRAME LR_VM).

   
   
   
  Lemma V_last_proofSU : V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 3.
  Proof using LR_FRAME LR_VM TW note_sitePSU.
    unfold V_check_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_last_rc _ WF) as RLR. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof (rd_ok_entrySU hp F d m c S4 S5 S6 S3 B1 B5 B6 B3 B2 ltac:(unfold SU_V_OFF in V; exact V) REL WF WFC MEMI PAY ST) as RD.
    unfold lregsSU, slregsSU, KLink.wz, SU_V_OFF, SU_TR_FRAME in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv rep m r st' ms' /\ dconstSU K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv rep m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd]. unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST. cbn [Z.eqb Pos.eqb].
    apply implM_prefix'. change (SU_V_ENTRY 3) with SU_V_LAST.
    set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c)).
    assert (WANT : znth (d_prog d) (d_pc d) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as WR. fold want in WR.
    eapply (tr_S3SU _ (ac_sp F) rep (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| unfold SU_TR_FRAME; lia| rewrite E1, E2; unfold zlength in *; lia| exact RD| | |]; fold want.
    -  
      intros EQ. rewrite E5, E3 in EQ.
      replace (1 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_last_short _ [] SU_FMT_LAST_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_sideSU line_expect_last_short .. | exact OB | exact FRM ]. }
      close_midV23SU SU_R_SHORT ED3.
      eapply tr_F_stubSU. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. lia.
    -  
      intros m' y13 LT GE4 RD' MU' WM'. rewrite E5, E3 in LT.
      replace (1 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d want (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. reflexivity. }
      apply implMD_getD. unfold DSL_NONE. replace (3 <? want) with true by (symmetry; apply Z.ltb_lt; lia).
      destruct RD' as (V' & _ & MI' & _ & _ & ST').
      destruct (ADV F K d st m m' s sv c (d_pc d + 1) _ SP SPR DC MC ltac:(lia) ltac:(unfold SU_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) ltac:(unfold SU_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 1)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_lengthU want) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 1)) st m' s sv FMT_expect_last_unknown _ [PA_u want] SU_FMT_LAST_UNKNOWN []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_last_unknown; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midV23SU SU_FAIL_TAIL ED3.
      apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presSU_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
    -  
      intros m' LT LE3 RD' MU' WM'. rewrite E5, E3 in LT.
      replace (1 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d want (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. reflexivity. }
      apply implMD_getD. unfold DSL_NONE. replace (3 <? want) with false by (symmetry; apply Z.ltb_ge; lia).
      destruct RD' as (V' & _ & MI' & _ & _ & ST').
      destruct (ADV F K d st m m' s sv c (d_pc d + 1) _ SP SPR DC MC ltac:(lia) ltac:(unfold SU_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) ltac:(unfold SU_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 1)) + 239 < 2^63) by (dvcbn; lia).
      replace (d_last_rc (sd_pc d (d_pc d + 1))) with (mv_last_rc c) by (dvcbn; exact E17).
      set (ok := want =? mv_last_rc c).
      rewrite <- E17 in RLR.
      pose proof (udecZ_lengthU want) as LN1. pose proof (sdecZ_lengthU (mv_last_rc c)) as LN2.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 1)) st m' s sv FMT_expect_last _ [PA_u want; PA_i (mv_last_rc c); PA_s (pass_fail ok)] SU_FMT_LAST []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [unfold pf_strSU; destruct ok; vm_compute; reflexivity| exact I]]]
          | unfold pass_fail; apply line_expect_last; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midV23SU SU_R_LAST ED3.
      eapply (tr_ret_lastSU _ (ac_sp F) rep want (mv_last_rc c)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presSU_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
  Qed.

   
   
   
  Lemma V_live_proofSU : V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 4.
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
    unfold lregsSU, slregsSU, KLink.wz, SU_V_OFF, SU_TR_FRAME in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv rep m r st' ms' /\ dconstSU K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv rep m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE. cbn [Z.eqb Pos.eqb].
    apply implM_prefix'. change (SU_V_ENTRY 4) with SU_V_LIVE.
    set (kind := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (KIND : znth (d_prog d) (d_pc d) = kind) by (subst kind; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (WANT : znth (d_prog d) (d_pc d + 1) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold kind in SR.
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    pose proof (live_cnt_relSU hp kind (d_h d) (mv_h c) HS) as GOTZ.
    pose proof (live_cnt_rangeSU kind (mv_h c)) as GR. rewrite (wf_h_len c WFC) in GR. unfold NHANDLES in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
    set (got := live_cntSU kind (mv_h c)) in *.
    eapply (tr_S4SU _ (ac_sp F) rep (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| unfold SU_TR_FRAME; lia| rewrite E1, E2; unfold zlength in *; lia| exact RD| | |]; fold kind want got.
    -  
      intros LT. rewrite E5, E3 in LT.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_live_short _ [] SU_FMT_LIVE_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_sideSU line_expect_live_short .. | exact OB | exact FRM ]. }
      close_midV23SU SU_R_SHORT ED3.
      eapply tr_F_stubSU. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. lia.
    -  
      intros m' y13 GE KG RD' MU' WM'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d kind (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. rewrite d_fe_sd_pcU, d_pc_sd_pcU, d_prog_sd_pcU, sd_pc_sd_pcU.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      apply implMD_getD. change (DSL_KIND_MAX (dtD_limits TGT)) with 64. replace (64 <? kind) with true by (symmetry; apply Z.ltb_lt; lia).
      destruct RD' as (V' & _ & MI' & _ & _ & ST').
      destruct (ADV F K d st m m' s sv c (d_pc d + 2) _ SP SPR DC MC ltac:(lia) ltac:(unfold SU_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) ltac:(unfold SU_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_lengthU kind) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_live_range _ [PA_u kind] SU_FMT_LIVE_RANGE []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_live_range; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midV23SU SU_FAIL_TAIL ED3.
      apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presSU_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
    -  
      intros m' GE KLE RD' MU' WM'. rewrite E5, E3 in GE. rewrite ?E3.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d kind (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_evalU. unfold u8DU. rewrite d_fe_sd_pcU, d_pc_sd_pcU, d_prog_sd_pcU, sd_pc_sd_pcU.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      apply implMD_getD. change (DSL_KIND_MAX (dtD_limits TGT)) with 64. replace (64 <? kind) with false by (symmetry; apply Z.ltb_ge; lia).
      assert (EH : d_h (sd_pc d (d_pc d + 2)) = d_h d) by (dvcbn; reflexivity). rewrite EH.
      set (gN := DslBytes.lengthN _). assert (EG : Z.of_N gN = got) by exact GOTZ.
      rewrite (ZN_eqbV23SU want gN) by lia. rewrite <- EG. set (ok := want =? Z.of_N gN).
      destruct RD' as (V' & _ & MI' & _ & _ & ST').
      destruct (ADV F K d st m m' s sv c (d_pc d + 2) _ SP SPR DC MC ltac:(lia) ltac:(unfold SU_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) ltac:(unfold SU_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_lengthU kind) as LN1. pose proof (udecZ_lengthU want) as LN2. pose proof (udecZ_lengthU (Z.of_N gN)) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_live _ [PA_u kind; PA_u want; PA_u (Z.of_N gN); PA_s (pass_fail ok)] SU_FMT_LIVE []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [unfold pf_strSU; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_live; lia
          | vm_compute; reflexivity
          | unfold zlength, DslBytes.udecN; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail, DslBytes.udecN; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midV23SU SU_R_SLOT ED3.
      eapply (tr_ret_slotSU _ (ac_sp F) rep (Z.of_N gN) want); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presSU_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
  Qed.

   
  Theorem SU_V3_SUB23_proof :
    V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 3
    /\ V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 4.
  Proof using LR_FRAME LR_VM TW note_sitePSU. split; [exact V_last_proofSU| exact V_live_proofSU]. Qed.
End SegV23SU.
