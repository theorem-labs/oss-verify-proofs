(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_inf_site_stmtOS inflateMark_siteOS note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A21_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A21.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
 
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma rw_cells_nilS : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

 
Lemma cells_size_map_C8S : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

 
Definition FMT_inf_query_markS : list Z := str "inf_query mark=%ld" ++ [10; 0].
Definition query_lineS (mark : Z) : list Z := s"inf_query mark=" ++ sdecZ mark ++ nl.

Lemma line_inf_query_markS : forall mark, -2^63 <= mark < 2^63 ->
  renders FMT_inf_query_markS [PA_li mark] (query_lineS mark).
Proof. intros mark R. unfold FMT_inf_query_markS, query_lineS, nl. pp_line. Qed.

Lemma query_lineS_len : forall mark, 1 <= zlength (query_lineS mark) <= 239.
Proof.
  intros mark. unfold query_lineS, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length mark) as L1. cbv delta [DslBytes.byte] in L1.
  generalize dependent (sdecZ mark). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma query_lineS_bytes : forall mark, Forall (fun ch => 0 <= ch < 256) (query_lineS mark).
Proof.
  intros. unfold query_lineS, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Section Arm21S.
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
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.                                      
  Hypothesis LR_VM : LR_VM_lawS librep.                                            
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.    
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.                                          
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.                                
  Hypothesis KILL_S : kill_stmtS.KILL_S_stmt KD KI KG librep hp.                                      
  Hypothesis HPUT_S : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.                  
  Hypothesis TW : F_printf_iface.towrite_stmt.                                     
  Hypothesis want_inf_site_stmtOS : want_inf_site_stmtOS.want_inf_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis inflateMark_siteOS : inflateMark_siteOS.inflateMark_siteOS_stmt librep hp.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis Z21S : zstepS 21%N = ZArmsGen.op_inf_query_r2 raw_malloc raw_free ps_so set_so_ps.                             
   
  Hypothesis BK21S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 21%N.
  Hypothesis BKK21S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 21%N.

  Theorem query_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 21%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GR EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 21%N d) with (zstepS 21%N d).
    rewrite Z21S. unfold ZArmsGen.op_inf_query_r2.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_site_stmtOS.want_inf_mPS.
    rewrite <- S_Q_ENTRY_arm. unfold wz in *.
     
    assert (WD : (want_inf_site_stmtOS.WI_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in WD.
    assert (MD : (inflateMark_siteOS.INFLATEMARK_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in MD.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    apply PA_fr_lib.implM_prefix'.
    apply s21_s0.
    apply evt_done.
    eapply implMD_bind.
    { eapply (want_inf_site_stmtOS LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL_S HPUT_S F (ac_sp F - 336) [] d st m c 0);
        first [ exact AOK| exact MC| exact DI| exact FRM| exact SPD16| (left; reflexivity)| (apply rw_cells_nilS; lia)
              | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
              | (unfold want_inf_site_stmtOS.ZI_TICKS_S; lia) | lia
              | exact (proj2 (proj2 EXK))    
              | (unfold GzCloseM.GZCLOSE_TICKS_S; lia)    
              | (match goal with |- ?G => idtac "S21_WI_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even S_Q_RET_WI) by (unfold S_Q_RET_WI; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply PA_hnO.rw_cells_presS_keepO; [exact SV| exact PR2| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| | ].
      - rewrite cells_size_map_C8S, LSV. unfold S_DS_SAVES_OFF. lia.
      - intros a Ha [X|[X _]]; [unfold winVS, S_V_OFF in X; rewrite cells_size_map_C8S, LSV in Ha; unfold S_DS_SAVES_OFF in Ha; lia| apply X; reflexivity]. }
    assert (LOC2 : rw_cells psegsS m2 (ac_sp F - 336) [CB 232 loc]).
    { eapply PA_hnO.rw_cells_presS_keepO; [exact LOC| exact PR2| unfold S_DS_FRAME; lia| cbn; lia| ].
      intros a Ha [X|[X _]]; [unfold winVS, S_V_OFF in X; cbn in Ha; lia| apply X; reflexivity]. }
    assert (PRA2 : presS F (winArmS F) m m2).
    { eapply P_fr_lib.presS_mono; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF2) as OBX; gzt; lia).
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s21_s1 _ pv m2 FR2 fc2); [exact PVR| |].
    -  
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM2|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -  
      intros PNZ. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      apply PA_fr_lib.implM_prefix'.
       
      eapply evt_cut.
      { replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws c2) 0)) by (rewrite PWSL; reflexivity).
        eapply (inflateMark_siteOS F d2 st2 m2 c2 slot z ist hnv (ac_sp F - 336) []);
          first [ exact AOK| exact MC2| exact SLT| exact NTH| exact FRM2| exact SPD16| (apply rw_cells_nilS; lia)
                | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
                | (unfold S_Q_RET_MARK; vm_compute; reflexivity) | lia
                | (match goal with |- ?G => idtac "S21_IMK_LEFT" G end; fail 1) ]. }
      cbv beta. intros ms3 (MK & u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & fc3 & m3 & -> & FRM3 & MC3 & FC3 & PR3).
      rewrite (ret_pc_even S_Q_RET_MARK) by (unfold S_Q_RET_MARK; cbn; lia).
      set (mark := InflateApi2.inflateMark_m ist) in *.
      eapply (s21_s2 _ (Z_to_bv 64 mark) m3 FR2 fc3).
      apply evt_done.
       
      change (s"inf_query mark=" ++ sdecZ mark ++ nl) with (query_lineS mark).
      eapply implMD_bind.
      { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d2 st2 m3 c2 FMT_inf_query_markS (query_lineS mark) [PA_li mark]
                  S_FMT_INF_QUERY [] []).
        

        - exact AOK.
        - exact MC3.
        - apply rw_cells_nilS; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - unfold S_DS_FRAME; lia.
        - lia.
        - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilS; lia.
        - vm_compute; reflexivity.
        - cbn [note_siteGS.args_static_S Pf_iface.args_static Pf_iface.arg_static app].
          split; [split; [exact MK| rewrite Z_to_bv_unsigned; reflexivity]| exact I].
        - apply line_inf_query_markS; exact MK.
        - unfold FMT_inf_query_markS; vm_compute; reflexivity.
        - apply query_lineS_len.
        - apply query_lineS_bytes.
        - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia.
        - exact OB2.
        - exact FRM3. }
      cbv beta. intros [] d4 st4 ms4 PO4.
      destruct PO4 as (o0 & o1 & o2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & o3 & o4 & o5 & o6 & FR4 & fc4 & m4 & -> & FRM4 & Ed4 & MC4 & FC4 & PR4 & MU4 & WM4).
      cbn [snd] in Ed4, MC4. subst d4.
      apply implMD_ret.    
      rewrite (ret_pc_even S_Q_RET_NOTE) by (unfold S_Q_RET_NOTE; cbn; lia).
      eapply (s21_s3 _ mark m4 FR4 fc4); [exact MK|]. intros y10.
      pose proof (query_lineS_len mark) as LL.
       
      assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply PA_hnO.rw_cells_presS_keepO; [eapply PA_hnO.rw_cells_presS_keepO; [exact SV2| exact PR3| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| |]| exact PR4| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| |].
        all: try (rewrite cells_size_map_C8S, LSV; unfold S_DS_SAVES_OFF; lia).
        all: intros a Ha X; try exact X; unfold winVS, S_V_OFF in X; rewrite cells_size_map_C8S, LSV in Ha; unfold S_DS_SAVES_OFF in Ha; lia. }
      assert (LOC4 : rw_cells psegsS m4 (ac_sp F - 336) [CB 232 loc]).
      { eapply PA_hnO.rw_cells_presS_keepO; [eapply PA_hnO.rw_cells_presS_keepO; [exact LOC2| exact PR3| unfold S_DS_FRAME; lia| cbn; lia|]| exact PR4| unfold S_DS_FRAME; lia| cbn; lia|].
        all: intros a Ha X; try exact X; unfold winVS, S_V_OFF in X; cbn in Ha; lia. }
      assert (PRA4 : presS F (winArmS F) m m4).
      { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply PA_fr_lib.presS_trans.
        - eapply P_fr_lib.presS_mono; [| exact PR3]. intros a [].
        - eapply P_fr_lib.presS_mono; [| exact PR4]. intros a X. left. exact X. }
      assert (MF4 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 1) d (note_siteGS.vnote_d_S true (query_lineS mark) d2)).
      { eapply mf_trans; [exact MF2| apply PA_model.vnote_d_mf; [lia| exact PC2]| gzt; lia| lia]. }
      apply evt_done. unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM4|]. split; [destruct (mark =? - 65536); unfold DSL_LIBERR, DSL_OK; lia|].
      split; [eexists; exact MC4|].
      split; [exact SV4|]. split; [exact LOC4|]. split; [exact PRA4|].
      eapply mf_arm_frame; [exact MF4| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

   
  Theorem S_A21_proof : S_A21.S_A21_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A21.S_A21_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 21%N
             query_S_core BK21S BKK21S).
  Qed.
End Arm21S.
