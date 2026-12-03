(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2 InflateSync.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepInf_r2 LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface P_fr_lib Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_hnO PA_model P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_inf_site_stmtOS inflateReset_sitePS inflateReset2_sitePS note_siteGS
     minvc_reframe_hS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A15_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP RDriver_ctx.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
 
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma rw_cells_nil15S : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
 
Definition al16S (x : Z) : Prop := x mod 16 = 0.
Definition al8S (x : Z) : Prop := x mod 8 = 0.
Lemma cells_size_map_C8_15S : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

Section Arm15S.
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
  Variable srep_inf  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep      : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.                                      
  Hypothesis LR_VM : LR_VM_lawS librep.                                            
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.    
  Hypothesis LR_SLOT_INF : LR_SLOT_INF_lawS librep srep_inf trep tfp hfp.          
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.                                      
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.                                
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.                                      
  Hypothesis LR_INF_HN_SET : LibRepInf_r2.LR_INF_HN_SET_stmt librep.               
  Hypothesis LR_WORDS_APART : LibRepDef_r2.LR_WORDS_APART_stmt librep.             
  Hypothesis KILL_S : kill_stmtS.KILL_S_stmt KD KI KG librep hp.                                      
  Hypothesis HPUT_S : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.                  
  Hypothesis TW : F_printf_iface.towrite_stmt.                                     
  Hypothesis want_inf_site_stmtOS : want_inf_site_stmtOS.want_inf_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis inflateReset_sitePS : inflateReset_sitePS.inflateReset_sitePS_stmt librep hp srep_inf trep tfp hfp.
  Hypothesis inflateReset2_sitePS : inflateReset2_sitePS.inflateReset2_sitePS_stmt librep hp srep_inf trep tfp hfp.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis minvc_reframe_hS : minvc_reframe_hS.minvc_reframe_hS_stmt librep hp.
  Hypothesis Z15S : zstepS 15%N = ZArmsGen.op_inf_reset_r2 raw_malloc raw_free ps_so set_so_ps.                             
   
  Hypothesis BK15S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 15%N.
  Hypothesis BKK15S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 15%N.

  Theorem reset_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 15%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GZR EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 15%N d) with (zstepS 15%N d).
    rewrite Z15S. unfold ZArmsGen.op_inf_reset_r2.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_site_stmtOS.want_inf_mPS.
    rewrite <- S_A15_ENTRY_arm. unfold wz in *.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
     
    assert (WD : (want_inf_site_stmtOS.WI_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in WD.
    assert (RD0 : (inflateReset_sitePS.INFLATERESET_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in RD0.
    assert (RD2 : (inflateReset2_sitePS.INFLATERESET2_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in RD2.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : al16S (ac_sp F - 336)) by (unfold al16S; rewrite Zminus_mod, A16; reflexivity).
    assert (HN8 : al8S (ac_sp F - 336 + 112)) by (unfold al8S; clear - A16; Z.div_mod_to_equations; lia).
    clear A16.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
     
    pose proof (rw_cells_split_CB psegsS m (ac_sp F - 336) [] 232 loc [] [112; 8; 112]%nat LOC eq_refl) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 112 ?a :: CB 8 ?b :: CB 112 ?e :: _) =>
      set (l0 := a) in LS; set (lh := b) in LS; set (l2 := e) in LS end.
    pose proof (rw_cells_cb_wordsS m (ac_sp F - 336) [CB 112 l0] 1 lh [CB 112 l2] LS) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w112 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsS _ _ [CB 112 l0] _) LW) as [LC0 LW1]. cbn [cells_size csize Nat.add] in LW1.
    change (Z.of_nat 112) with 112 in LW1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [C8 (Z_to_bv 64 w112)] _) LW1) as [N0 LC2]. cbn [cells_size csize Nat.add] in LC2.
    change (Z.of_nat 8) with 8 in LC2.
    clear LS LW LW1.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s15_s0 _ (ac_sp F - 336) (Z_to_bv 64 w112) m FR fc); [lia| lia| exact MEMI| exact N0|].
    intros m1 N1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (S_A15_lib.stk_store_cellS m m1 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 0)]
                [(ac_sp F - 336 + 112, ac_sp F - 336 + 120)]);
        [exact ST| lia| cbn; lia| exact MU1| exact WM1| cbn; split; [lia| exact I]| cbn; split; [lia| exact I]| exact N1]. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V0| exact MU1| exact WM1| rewrite vcells_size; cbn; split; [lia| exact I]]. }
    destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d d st m m1 c c (ac_sp F - 336 + 112) (ac_sp F - 336 + 120)
                AOK MC MU1 WM1 MI1 ST1 ltac:(unfold S_DS_FRAME; lia) ltac:(lia) V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC1 PR01].
    assert (LC01 : rw_cells psegsS m1 (ac_sp F - 336) [CB 112 l0]).
    { eapply rw_cells_transport; [exact LC0| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (LC21 : rw_cells psegsS m1 (ac_sp F - 336 + 112 + 8) [CB 112 l2]).
    { eapply rw_cells_transport; [exact LC2| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (SV1 : rw_cells psegsS m1 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SV| exact MU1| exact WM1| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; cbn; split; [lia| exact I]]. }
     
    eapply implMD_bind.
    { eapply (want_inf_site_stmtOS LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL_S HPUT_S F (ac_sp F - 336) [] d st m1 c (ac_sp F - 336 + 112)).
      - exact AOK.
      - exact MC1.
      - apply rw_cells_nil15S; lia.
      - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - lia.
      - exact DI.
      - lia.
      - unfold want_inf_site_stmtOS.ZI_TICKS_S; lia.
      - lia.
      - right. unfold S_DS_FRAME, S_DS_SAVES_OFF. cbn [cells_size Z.of_nat].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HN8|]. eexists; exact N1.
      - exact FRM.
      -  
        assert (EXK1 : ExitKitP.exit_kitP m1).
        { apply (ExitKitP.exit_kitP_munch _ m m1 MU1 WM1); [| exact EXK].
          intros a Ha.
          assert (HA : a < AddrPS.img_hi)
            by (unfold ExitKitP.exit_kit_cellsP, RDriver_ctx.rstat_addr, RDriver_ctx.stderr_addr, ExitKitP.locale_tlsP, RATP in Ha;
                lia).
          cbn [outside]. split; [| exact I]. intros R. first [clear - HA R AL ALO ARS; lia | lia]. }
        exact (proj2 (proj2 EXK1)).
      -  
        unfold GzCloseM.GZCLOSE_TICKS_S; lia. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even S_A15_RET_WI) by (unfold S_A15_RET_WI; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    pose proof (S_A15_lib.u8_pre_ofS hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & Frest).
    pose proof (mf_prog _ _ _ MF2) as EP2. pose proof (mf_cfg _ _ _ MF2) as EC2.
    set (P := to_bytes (d_prog d)) in *.
    assert (PB2 : u8ro psegsS m2 (mv_prog c2) P) by (rewrite F1; unfold u8ro; subst P; rewrite <- EP2; exact PAY2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    pose proof (bv_unsigned_in_range 64 w') as W'R. unfold bv_modulus in W'R. change (2 ^ Z.of_N 64) with (2^64) in W'R.
    assert (N2' : rw_cells psegsS m2 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 (bv_unsigned w'))]) by (rewrite MState.Z_to_bv_bv_unsigned; exact N2).
     
    assert (KEEP2 : forall A cs, rw_cells psegsS m1 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ want_inf_site_stmtOS.hnWinOS_i F (ac_sp F - 336 + 112) a) ->
                      rw_cells psegsS m2 A cs).
    { intros A cs H HA HB HW. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR2| unfold S_DS_FRAME; lia| exact HB| exact HW]. }
    assert (LC02 : rw_cells psegsS m2 (ac_sp F - 336) [CB 112 l0]).
    { apply KEEP2; [exact LC01| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (LC22 : rw_cells psegsS m2 (ac_sp F - 336 + 112 + 8) [CB 112 l2]).
    { apply KEEP2; [exact LC21| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS in X; lia. }
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { apply KEEP2; [exact SV1| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; lia|].
      intros a Ha [X|[_ X]]; rewrite cells_size_map_C8_15S, LSV in Ha; unfold S_DS_FRAME, S_DS_SAVES_OFF in Ha; unfold winVS in X; lia. }
    assert (PR02 : presS F (S_A15_lib.W15S F) m m2).
    { eapply PA_fr_lib.presS_trans.
      - eapply P_fr_lib.presS_mono; [| exact PR01]. intros a Ha. right. unfold S_DS_FRAME. cbv beta in Ha. lia.
      - eapply P_fr_lib.presS_mono; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold S_DS_FRAME; lia]. }
     
    eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_choice 2) (A26D.choiceD 2)); [intros st0; apply A26D.dsl_choice_run|].
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UB3 & REL3 & WF3 & K3). rewrite EP2 in UB3. fold P in UB3.
    rewrite <- S_A15_lib.u8_val_aflagS in UB3. rewrite <- S_A15_lib.u8_pc_aflagS in REL3.
    pose proof (PA_model.u8D_prstep d2) as PS3.
    pose proof (S_A15_lib.u8D_stepsS d2) as EST3.
    unfold A26D.choiceD. destruct (A26D.u8D d2) as [b d3] eqn:EU3. cbn [fst snd N.eqb] in UB3, REL3, WF3, K3, PS3, EST3 |- *.
    set (c3 := set_pc c2 (u8_pc c2)) in *.
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    pose proof (PA_model.prstep_mf _ _ PS3 PC2) as MF3.
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF3); pose proof (mf_fe _ _ _ MF3); lia).
    assert (MF03 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0) d d3) by (eapply mf_trans; [exact MF2| exact MF3| gzt; lia| lia]).
    pose proof (PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    pose proof K3 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    pose proof (u8_val_range c2 P) as BR. rewrite <- UB3 in BR.
    assert (OB3 : d_out_bytes d3 + 239 * 3 < 2^63) by (rewrite E3OB; pose proof (mf_out_bytes _ _ _ MF2) as OBX; gzt; clear -OBX RM3; lia).
    assert (AN3 : d_alloc_n d3 + 2 < 2^31) by (rewrite E3N; pose proof (mf_alloc_n _ _ _ MF2) as ANX; gzt; clear -ANX RM2; lia).
     
    assert (MSTORE : forall m4, munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m2 m4 -> wmono psegsS m2 m4 ->
                       mem_inv psegsS m4 -> VAT psegsS m4 (ac_sp F + S_V_OFF) c3 ->
                       MemInvSc librep hp F d3 st2 m4 c3 /\ presS F (fun a => ac_sp F + S_V_OFF + 16 <= a < ac_sp F + S_V_OFF + 24) m2 m4).
    { intros m4 MU WM MI4 V4.
      apply (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d2 d3 st2 m2 m4 c2 c3); try assumption.
      - eapply stk_transport_disjoint; [exact ST2| exact MU| exact WM| cbn; split; [unfold S_V_OFF; lia| exact I]].
      - unfold S_DS_FRAME, S_V_OFF; lia.
      - lia.
      - reflexivity.
      - reflexivity. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s15_s1 _ (ac_sp F - 336) (ac_sp F + S_V_OFF) pv (bv_unsigned w') c2 P m2 FR2 fc2);
      [lia| unfold S_V_OFF; lia| exact PVR| exact V2| exact PB2| exact MEMI2| subst P; rewrite <- EP2; exact PRE2
      | rewrite F1, F2; unfold zlength in *; lia| exact N2'| | |].
    -  
      intros m4 z10 z11 z12 z13 PV0 V4 PB4 MI4 N4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      destruct (MSTORE m4 MU24 WM24 MI4 V4) as [MC4 PR24].
      assert (KEEP4 : forall A cs, rw_cells psegsS m2 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 16 ->
                        0 <= A -> rw_cells psegsS m4 A cs).
      { intros A cs H HB H0. eapply rw_cells_transport; [exact H| exact MU24| exact WM24| cbn; split; [lia| exact I]]. }
      destruct (S_A15_lib.locals_closeS m4 (ac_sp F - 336) l0 (Z_to_bv 64 (bv_unsigned w')) l2) as (loc4 & LOC4).
      { apply KEEP4; [exact LC02| cbn; unfold S_V_OFF; lia| lia]. }
      { exact N4. }
      { apply KEEP4; [exact LC22| cbn; unfold S_V_OFF; lia| lia]. }
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM2|]. split; [unfold DSL_SKIP; lia|]. split; [exists c3; exact MC4|].
      split; [apply KEEP4; [exact SV2| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia]|].
      split; [exact LOC4|].
      split.
      { eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR02]|].
        eapply P_fr_lib.presS_mono; [| exact PR24]. intros a Ha. left. unfold winVS. cbv beta in Ha. lia. }
      eapply mf_arm_frame; [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -  
      intros m4 z9 z11 z12 z13 PNZ W0 V4 PB4 MI4 N4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'.
      rewrite (unsigned_lit hnv) in * by lia.
      apply evt_done. cbn beta iota zeta.
      assert (EW : (Z.to_N b mod 2)%N = Z.to_N (u8_val c2 P mod 2)) by (rewrite UB3, Z2N.inj_mod by lia; reflexivity).
      rewrite EW, W0. cbn [Z.to_N N.eqb]. clear EW W0.
      destruct (MSTORE m4 MU24 WM24 MI4 V4) as [MC4 PR24].
      assert (PR04 : presS F (S_A15_lib.W15S F) m m4).
      { eapply PA_fr_lib.presS_trans; [exact PR02|]. eapply P_fr_lib.presS_mono; [| exact PR24].
        intros a Ha. left. unfold winVS. cbv beta in Ha. lia. }
      assert (KEEP4 : forall A cs, rw_cells psegsS m2 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 16 ->
                        0 <= A -> rw_cells psegsS m4 A cs).
      { intros A cs H HB H0. eapply rw_cells_transport; [exact H| exact MU24| exact WM24| cbn; split; [lia| exact I]]. }
      assert (LC04 : rw_cells psegsS m4 (ac_sp F - 336) [CB 112 l0]) by (apply KEEP4; [exact LC02| cbn; unfold S_V_OFF; lia| lia]).
      assert (LC24 : rw_cells psegsS m4 (ac_sp F - 336 + 112 + 8) [CB 112 l2]) by (apply KEEP4; [exact LC22| cbn; unfold S_V_OFF; lia| lia]).
      assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
        by (apply KEEP4; [exact SV2| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia]).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite E3H; exact NTH).
      assert (PWS3 : nthN slot (pws c3) 0 = pv) by exact PWSL.
       
      apply S_A15_lib.implMD_bind_cpsS.
      eapply implMD_bind.
      { rewrite <- PWS3.
        eapply (inflateReset_sitePS F d3 st2 m4 c3 slot hnv z ist (ac_sp F - 336) []).
        - exact LR_SLOT_INF.
        - exact LR_BLKS.
        - exact LR_ZTINV.
        - exact LR_HP_SOME.
        - exact LR_HP_NZ.
        - exact LR_ZSTRM.
        - exact AOK.
        - exact MC4.
        - exact DI3.
        - exact PC3.
        - unfold inflateReset_sitePS.ZI2_TICKS_S; lia.
        - exact SLT.
        - exact NTH3.
        - apply rw_cells_nil15S; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - unfold S_DS_FRAME; lia.
        - lia.
        - unfold S_A15_RET_R0. vm_compute. reflexivity.
        - exact FRM2. }
      cbv beta. intros [[ist' z'] rcv] d5h st5 ms5 PO5. cbv beta iota in PO5.
      destruct PO5 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & -> & FRM5 & RCR & DI5h
                       & MF4h & MC5a & FC5 & PR45).
      apply implMD_ret. apply evt_done. cbn [fst snd]. cbv beta iota.
       
      unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind.
      set (d5a := sd_h d5h (set_nthN slot (d_h d5h) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})) in *.
      assert (DI5a : dinv d5a) by (apply S_A15_lib.hstore_dinvS; [exact DI5h| reflexivity| unfold K_INF; lia| exact HNR]).
      assert (MF04 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 2 + 0) d d5a).
      { eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF4h| gzt; lia| lia]| eapply S_A15_lib.hstore_mf0S; exact MF4h| gzt; lia| lia]. }
      assert (KEEP5 : forall A cs, rw_cells psegsS m4 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                        rw_cells psegsS m5 A cs).
      { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR45| unfold S_DS_FRAME; lia| lia|].
        intros a Ha X. unfold winVS in X. lia. }
      assert (N5 : rw_cells psegsS m5 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 hnv)]) by (apply KEEP5; [exact N4| lia| cbn; unfold S_V_OFF; lia]).
      assert (LC05 : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l0]) by (apply KEEP5; [exact LC04| lia| cbn; unfold S_V_OFF; lia]).
      assert (LC25 : rw_cells psegsS m5 (ac_sp F - 336 + 112 + 8) [CB 112 l2]) by (apply KEEP5; [exact LC24| lia| cbn; unfold S_V_OFF; lia]).
      assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
        by (apply KEEP5; [exact SV4| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia]).
       
      rewrite (ret_pc_even S_A15_RET_R0) by (unfold S_A15_RET_R0; cbn; lia).
      apply PA_fr_lib.implM_prefix'.
      eapply (s15_r0back _ (Z_to_bv 64 (wbS hnv)) (Z_to_bv 64 rcv) m5 FR5 fc5). apply evt_done.
      assert (WBR : -64 <= wbS hnv < 192).
      { unfold wbS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)). lia. }
      assert (OB5 : d_out_bytes d5a + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF04) as OBH; gzt; clear -OBH RM3; lia).
      eapply implMD_bind.
      { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d5a st5 m5 c3 ZF_inf_reset_which _
                  [PA_u 0; PA_i (wbS hnv); PA_i rcv] S_A15_FMT [] []).
         
        - exact AOK.
        - exact MC5a.
        - apply rw_cells_nil15S; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - unfold S_DS_FRAME; lia.
        - lia.
        - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil15S; lia.
        - vm_compute; reflexivity.
        - cbn [note_siteGS.args_static_S Pf_iface.args_static app].
          split; [apply S_A15_lib.arg_u_ofS; lia|]. split; [apply S_A15_lib.arg_i_ofS; lia|].
          split; [apply S_A15_lib.arg_i_ofS; exact RCR| exact I].
        - unfold nl. apply (S_A15_lib.reset_lineS_renders 0 (wbS hnv) rcv); [lia| lia| exact RCR].
        - unfold ZF_inf_reset_which; vm_compute; reflexivity.
        - apply (S_A15_lib.reset_lineS_len 0).
        - apply (S_A15_lib.reset_lineS_bytes 0).
        - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia.
        - exact OB5.
        - exact FRM5. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                       & MC6 & FC6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6, MC6. subst d6.
      set (l1 := s"inf_reset which=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply (S_A15_lib.reset_lineS_len 0)).
      assert (MF06 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 2 + 0 + 1) d (note_siteGS.vnote_d_S true l1 d5a)).
      { eapply mf_trans; [exact MF04| apply PA_model.vnote_d_mf; [lia| subst d5a; cbn; pose proof (mf_pc _ _ _ MF4h) as Q1;
                                                                     pose proof (mf_fe _ _ _ MF4h) as Q2; clear - Q1 Q2; lia]| gzt; lia| lia]. }
      apply implMD_ret.    
      rewrite (ret_pc_even S_A15_RET_NOTE) by (unfold S_A15_RET_NOTE; cbn; lia).
      eapply (s15_post _ rcv m6 FR6 fc6); [exact RCR|].
      assert (KEEP6 : forall A cs, rw_cells psegsS m5 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                        rw_cells psegsS m6 A cs).
      { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR6| unfold S_DS_FRAME; lia| lia|].
        intros a Ha X. unfold winVS in X. lia. }
      destruct (S_A15_lib.locals_closeS m6 (ac_sp F - 336) l0 (Z_to_bv 64 hnv) l2) as (loc6 & LOC6).
      { apply KEEP6; [exact LC05| lia| cbn; unfold S_V_OFF; lia]. }
      { apply KEEP6; [exact N5| lia| cbn; unfold S_V_OFF; lia]. }
      { apply KEEP6; [exact LC25| lia| cbn; unfold S_V_OFF; lia]. }
      apply evt_done. unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM6|]. split; [unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia|].
      split; [eexists; exact MC6|].
      split; [apply KEEP6; [exact SV5| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia]|].
      split; [exact LOC6|].
      split.
      { eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR04]|].
        eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [| exact PR45]; intros a X; left; exact X|].
        eapply P_fr_lib.presS_mono; [| exact PR6]. intros a X. left. exact X. }
      eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -  
      intros m4 z13 PNZ W1 V4 PB4 MI4 N4 MU24 WM24.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'.
      rewrite (unsigned_lit hnv) in * by lia.
      apply evt_done. cbn beta iota zeta.
      assert (EW : (Z.to_N b mod 2)%N = Z.to_N (u8_val c2 P mod 2)) by (rewrite UB3, Z2N.inj_mod by lia; reflexivity).
      rewrite EW, W1. cbn [Z.to_N N.eqb].
      destruct (MSTORE m4 MU24 WM24 MI4 V4) as [MC4 PR24].
      assert (PR04 : presS F (S_A15_lib.W15S F) m m4).
      { eapply PA_fr_lib.presS_trans; [exact PR02|]. eapply P_fr_lib.presS_mono; [| exact PR24].
        intros a Ha. left. unfold winVS. cbv beta in Ha. lia. }
      assert (KEEP4 : forall A cs, rw_cells psegsS m2 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 16 ->
                        0 <= A -> rw_cells psegsS m4 A cs).
      { intros A cs H HB H0. eapply rw_cells_transport; [exact H| exact MU24| exact WM24| cbn; split; [lia| exact I]]. }
      assert (LC04 : rw_cells psegsS m4 (ac_sp F - 336) [CB 112 l0]) by (apply KEEP4; [exact LC02| cbn; unfold S_V_OFF; lia| lia]).
      assert (LC24 : rw_cells psegsS m4 (ac_sp F - 336 + 112 + 8) [CB 112 l2]) by (apply KEEP4; [exact LC22| cbn; unfold S_V_OFF; lia| lia]).
      assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
        by (apply KEEP4; [exact SV2| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia]).
       
      assert (LT2 : mv_pc c2 < mv_frame_end c2).
      { destruct (Z.ltb_spec (mv_pc c2) (mv_frame_end c2)) as [X|X]; [exact X|].
        exfalso. unfold u8_val in W1. replace (mv_pc c2 <? mv_frame_end c2) with false in W1 by (symmetry; apply Z.ltb_ge; lia).
        cbn in W1. discriminate W1. }
      assert (UPC2 : u8_pc c2 = mv_pc c2 + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT2); reflexivity).
      clear EW W1.
      apply S_A15_lib.implMD_bind_cpsS.
       
      eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_choice 8) (A26D.choiceD 8)); [intros st0; apply A26D.dsl_choice_run|].
      eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_choice 5) (A26D.choiceD 5)); [intros st0; apply A26D.dsl_choice_run|].
      pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (UB4 & REL4 & WF4 & K4).
      rewrite <- S_A15_lib.u8_val_aflagS in UB4. rewrite <- S_A15_lib.u8_pc_aflagS in REL4.
      pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) (snd (A26D.u8D d3)) (set_pc c3 (u8_pc c3)) REL4 WF4) as (UB5 & REL5 & WF5 & K5).
      rewrite <- S_A15_lib.u8_val_aflagS in UB5. rewrite <- S_A15_lib.u8_pc_aflagS in REL5.
      pose proof (PA_model.u8D_prstep d3) as PS4. pose proof (PA_model.u8D_prstep (snd (A26D.u8D d3))) as PS5.
      pose proof (S_A15_lib.u8D_stepsS d3) as ES4. pose proof (S_A15_lib.u8D_stepsS (snd (A26D.u8D d3))) as ES5.
      unfold A26D.choiceD. destruct (A26D.u8D d3) as [b0 d3a] eqn:EU4.
      cbn [fst snd N.eqb] in UB4, REL4, WF4, K4, PS4, UB5, REL5, WF5, K5, PS5, ES4, ES5 |- *.
      destruct (A26D.u8D d3a) as [b1 d3b] eqn:EU5. cbn [fst snd N.eqb] in UB5, REL5, WF5, K5, PS5, ES5 |- *.
      pose proof K4 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
      pose proof K5 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
      set (c5 := set_pc (set_pc c3 (u8_pc c3)) (u8_pc (set_pc c3 (u8_pc c3)))) in *.
      assert (EP3 : d_prog d3 = d_prog d) by (rewrite E3P; exact EP2).
      rewrite EP3 in UB4. fold P in UB4. rewrite E4P, EP3 in UB5. fold P in UB5.
      pose proof (u8_val_range c3 P) as BR0. pose proof (u8_val_range (set_pc c3 (u8_pc c3)) P) as BR1.
      assert (EWB : ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N b0 mod 8)) (Z.to_N b1 mod 5)%N = wi_wbS c3 P).
      { unfold wi_wbS. rewrite S_A15_lib.iwbS_of, <- UB4, <- UB5.
        f_equal; [rewrite N2Z.inj_mod, Z2N.id by (clear - UB4 BR0; lia); reflexivity
                 | rewrite Z2N.inj_mod by (clear - UB5 BR1; lia); reflexivity]. }
      rewrite EWB. clear EWB.
      assert (WBR2 : -15 <= wi_wbS c3 P <= 47).
      { unfold wi_wbS. rewrite S_A15_lib.iwbS_of. apply S_A15_lib.iwb_of_rangeS. apply Z.mod_pos_bound. lia. }
      pose proof (PA_model.prstep_mf _ _ PS4 PC3) as MF4a.
      assert (PC3a : d_pc d3a <= d_fe d3a) by (pose proof (mf_pc _ _ _ MF4a); pose proof (mf_fe _ _ _ MF4a); lia).
      pose proof (PA_model.prstep_mf _ _ PS5 PC3a) as MF4b.
      assert (PC3b : d_pc d3b <= d_fe d3b) by (pose proof (mf_pc _ _ _ MF4b); pose proof (mf_fe _ _ _ MF4b); lia).
      assert (MF03b : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 0) d d3b).
      { eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF4a| gzt; lia| lia]| exact MF4b| gzt; lia| lia]. }
      pose proof (PA_model.prstep_dinv _ _ PS5 PC3a (PA_model.prstep_dinv _ _ PS4 PC3 DI3)) as DI3b.
       
      apply PA_fr_lib.implM_prefix'.
      replace (Z_to_bv 64 (u8_pc c2)) with (Z_to_bv 64 (mv_pc c3)) by (subst c3; vmcbn; reflexivity).
      replace (Z_to_bv 64 (mv_pc c2)) with (Z_to_bv 64 (mv_pc c3 - 1)) by (subst c3; vmcbn; rewrite UPC2; f_equal; lia).
      replace (Z_to_bv 64 (mv_frame_end c2)) with (Z_to_bv 64 (mv_frame_end c3)) by (subst c3; vmcbn; reflexivity).
      assert (PB4' : u8ro psegsS m4 (mv_prog c3) P) by (subst c3; vmcbn; exact PB4).
      assert (PRE3 : u8_pre (ac_sp F + S_V_OFF) c3 P) by (subst c3; apply u8_pre_next; subst P; rewrite <- EP2; exact PRE2).
      eapply (s15_r2 _ (ac_sp F - 336) (ac_sp F + S_V_OFF) c3 P m4 FR2 fc2);
        [lia| unfold S_V_OFF; lia| subst c3; vmcbn; rewrite UPC2; pose proof (wf_pc c2 WFC2) as WPC; unfold zu64 in WPC; lia
        | exact V4| exact PB4'| exact MI4| exact PRE3|].
      intros m5' y12 y13 y14 V5' PB5' MI5' MU45 WM45. apply evt_done.
       
      pose proof MC4 as (LA4 & LBL4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST4 & _).
      assert (ST5' : stk psegsS m5' (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST4| exact MU45| exact WM45| cbn; split; [unfold S_V_OFF; lia| exact I]]).
      destruct (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d3 d3b st2 m4 m5' c3 c5 (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24)
                  AOK MC4 MU45 WM45 MI5' ST5' ltac:(unfold S_DS_FRAME, S_V_OFF; lia) ltac:(lia) V5' REL5 WF5 eq_refl eq_refl
                  (eq_trans E5A E4A) (eq_trans E5H E4H) (eq_trans E5T E4T) (eq_trans E5B E4B)
                  (eq_trans E5P E4P) (eq_trans E5C E4C) (eq_trans E5S E4S) (eq_trans E5N E4N) (eq_trans ES5 ES4)) as [MC4b PR45'].
      assert (PR05' : presS F (S_A15_lib.W15S F) m m5').
      { eapply PA_fr_lib.presS_trans; [exact PR04|]. eapply P_fr_lib.presS_mono; [| exact PR45'].
        intros a Ha. left. unfold winVS. cbv beta in Ha. lia. }
      assert (KEEP5' : forall A cs, rw_cells psegsS m4 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 16 ->
                         0 <= A -> rw_cells psegsS m5' A cs).
      { intros A cs H HB H0. eapply rw_cells_transport; [exact H| exact MU45| exact WM45| cbn; split; [lia| exact I]]. }
      assert (N5' : rw_cells psegsS m5' (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 hnv)]) by (apply KEEP5'; [exact N4| cbn; unfold S_V_OFF; lia| lia]).
      assert (LC05' : rw_cells psegsS m5' (ac_sp F - 336) [CB 112 l0]) by (apply KEEP5'; [exact LC04| cbn; unfold S_V_OFF; lia| lia]).
      assert (LC25' : rw_cells psegsS m5' (ac_sp F - 336 + 112 + 8) [CB 112 l2]) by (apply KEEP5'; [exact LC24| cbn; unfold S_V_OFF; lia| lia]).
      assert (SV5' : rw_cells psegsS m5' (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
        by (apply KEEP5'; [exact SV4| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia]).
      assert (NTH3b : nthN slot (d_h d3b) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
        by (rewrite E5H, E4H, E3H; exact NTH).
      assert (PWS5 : nthN slot (pws c5) 0 = pv) by exact PWSL.
       
      eapply implMD_bind.
      { rewrite <- PWS5.
        eapply (inflateReset2_sitePS F d3b st2 m5' c5 slot hnv z ist (wi_wbS c3 P) (ac_sp F - 336) []).
        - exact LR_SLOT_INF.
        - exact LR_BLKS.
        - exact LR_ZTINV.
        - exact LR_HP_SOME.
        - exact LR_HP_NZ.
        - exact LR_ZSTRM.
        - exact AOK.
        - exact MC4b.
        - exact DI3b.
        - exact PC3b.
        - unfold inflateReset2_sitePS.ZI2_TICKS_S; rewrite E5N, E4N; lia.
        - exact SLT.
        - exact NTH3b.
        - lia.
        - apply rw_cells_nil15S; lia.
        - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        - exact SPD16.
        - unfold S_DS_FRAME; lia.
        - lia.
        - unfold S_A15_RET_R2. vm_compute. reflexivity.
        - exact FRM2. }
      cbv beta. intros [[ist' z'] rcv] d5h st5 ms5 PO5. cbv beta iota in PO5.
      destruct PO5 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & -> & FRM5 & RCR & DI5h
                       & MF4h & MC5a & FC5 & PR45).
      assert (MF04 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 0 + 2) d d5h) by (eapply mf_trans; [exact MF03b| exact MF4h| gzt; lia| lia]).
      assert (KEEP5 : forall A cs, rw_cells psegsS m5' A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                        rw_cells psegsS m5 A cs).
      { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR45| unfold S_DS_FRAME; lia| lia|].
        intros a Ha X. unfold winVS in X. lia. }
      assert (N5 : rw_cells psegsS m5 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 hnv)]) by (apply KEEP5; [exact N5'| lia| cbn; unfold S_V_OFF; lia]).
      assert (LC05 : rw_cells psegsS m5 (ac_sp F - 336) [CB 112 l0]) by (apply KEEP5; [exact LC05'| lia| cbn; unfold S_V_OFF; lia]).
      assert (LC25 : rw_cells psegsS m5 (ac_sp F - 336 + 112 + 8) [CB 112 l2]) by (apply KEEP5; [exact LC25'| lia| cbn; unfold S_V_OFF; lia]).
      assert (SV5 : rw_cells psegsS m5 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
        by (apply KEEP5; [exact SV5'| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia]).
      assert (PR05 : presS F (S_A15_lib.W15S F) m m5).
      { eapply PA_fr_lib.presS_trans; [exact PR05'|]. eapply P_fr_lib.presS_mono; [exact (S_A15_lib.winVS_W15S F)| exact PR45]. }
      assert (WBR : -64 <= wbS hnv < 192).
      { unfold wbS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound hnv (2^8) ltac:(lia)). lia. }
      rewrite (ret_pc_even S_A15_RET_R2) by (unfold S_A15_RET_R2; cbn; lia).
      destruct (Z.eq_dec rcv Z_OK) as [ROK|RNO].
      +  
        rewrite ROK. cbn [Z.eqb]. apply implMD_ret. apply evt_done. cbn [fst snd]. cbv beta iota.
        unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind.
        set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |}) in *.
        set (e2 := {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := wi_wbS c3 P + WB_BIAS |}).
        set (d5a := sd_h d5h (set_nthN slot (d_h d5h) e1)) in *.
        set (d5 := sd_h d5h (set_nthN slot (d_h d5h) e2)).
        apply PA_fr_lib.implM_prefix'.
        eapply (s15_r2back _ (ac_sp F + S_V_OFF) (wi_wbS c3 P) (Z_to_bv 64 (wbS hnv)) 0 m5 FR5 fc5);
          [lia| lia| lia| unfold S_V_OFF; lia| intros E; exfalso; exact (E eq_refl)| intros _].
        pose proof MC5a as (LA5 & LBL5 & V5 & REL5a & WF5a & CH5 & SCR5 & HP5 & CB5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35
                            & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZB5).
        lazymatch type of GZB5 with _ /\ _ => destruct GZB5 as [GZB5 ASTRm] | _ => idtac end.
        assert (NTH5a : nthN slot (d_h d5a) h_empty = e1).
        { subst d5a. cbn. rewrite set_nthN_set_nth, nthN_nth. apply nth_set_nth_same. rewrite (vw_h_len _ (di_wf _ DI5h)). lia. }
         
        assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d5a) h_empty) = h_kind e2 -> nthN j (pws c5) 0 <> pv).
        { intros j Hj Ek. rewrite <- PWS5.
          apply (LR_WORDS_APART m5 d5a (pws c5) LA5 LBL5 j slot LR5 ltac:(clear - Hj SLT; lia) SLT ltac:(clear - Hj; lia)).
          - assert (Ij : In (nthN j (d_h d5a) h_empty) (d_h d5a)).
            { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF5a). lia. }
            destruct (LR_KINDS m5 d5a (pws c5) LA5 LBL5 LR5) as (KE & _ & _).
            destruct (KE _ Ij) as (_ & [KIn _] & _).
            subst e2. cbn [h_kind] in Ek. destruct (KIn Ek) as (zj & sj & Ej). rewrite Ej. discriminate.
          - rewrite NTH5a. subst e1. discriminate.
          - intros (_ & f & Ef). rewrite NTH5a in Ef. subst e1. discriminate Ef. }
         
        assert (HPE : hp (h_p e2) pv).
        { pose proof REL5a as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
          pose proof (hs_rel_nth hp _ _ (N.to_nat slot) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF5a); lia)) as R.
          rewrite <- nthN_nth, NTH5a in R.
          rewrite <- PWS5, nthN_nth, S_A15_lib.pws_nthS.
          destruct (nth (N.to_nat slot) (mv_h c5) (0, 0, 0)) as [[k0 p0] n0]. cbn in R |- *. destruct R as (_ & R2 & _).
          subst e1 e2. exact R2. }
        assert (WFC5 : vmc_wf c5) by (exact (proj1 (u8_pre_next _ _ _ (u8_pre_next _ _ _ PRE3)))).
        destruct (S_A15_lib.hsetS_rel hp (ac_pay F) (ac_cfg F) d5a c5 slot e2 pv (wi_wbS c3 P + 64) REL5a WF5a WFC5 SLT
                    PWS5 ltac:(rewrite NTH5a; reflexivity) FIRST
                    ltac:(subst e2; unfold WB_BIAS; reflexivity) HPE
                    ltac:(lia) ltac:(lia) ltac:(subst e2; cbn; unfold K_INF; lia)) as (EH & REL6 & WFC6 & PWS6).
        change (h_kind e2) with 4 in EH, REL6, WFC6, PWS6.
         
        rewrite PWS5.
        eapply (s15_hset _ (ac_sp F + S_V_OFF) c5 pv (wi_wbS c3 P + 64) m5 FR5 fc5);
          [ exact V5 | exact WFC5 | exact MEMI5 | lia | lia | unfold S_V_OFF; lia | unfold VSIZE, S_V_OFF; lia | ].
        intros y11' y12' y14' m6 MU6 WM6 MI6 V6. rewrite EH in V6.
        eapply (s15_hsjoin _ (Z_to_bv 64 (wi_wbS c3 P)) m6 FR5 fc5).
        eapply s15_note. apply evt_done.
        set (c6 := S_A15_lib.hset_cS c5 slot 4 pv (wi_wbS c3 P + 64)) in *.
        assert (ED5 : sd_h d5a (set_nthN slot (d_h d5a) e2) = d5).
        { subst d5 d5a. destruct d5h. cbn. rewrite !set_nthN_set_nth, PA_model.set_nth_set_nth. reflexivity. }
        rewrite ED5 in REL6.
        assert (DI5 : dinv d5) by (subst d5 e2; apply S_A15_lib.hstore_dinvS; [exact DI5h| reflexivity| unfold K_INF; lia| unfold WB_BIAS; lia]).
        assert (LR6 : librep m5 d5 (pws c6) LA5 LBL5).
        { rewrite PWS6. subst d5 e2.
          replace (sd_h d5h (set_nthN slot (d_h d5h) _)) with (LibRepInf_r2.inf_slot_set d5a slot z' ist' (wi_wbS c3 P + WB_BIAS))
            by (unfold LibRepInf_r2.inf_slot_set; subst d5a; destruct d5h; cbn; rewrite !set_nthN_set_nth, PA_model.set_nth_set_nth;
                reflexivity).
          eapply LR_INF_HN_SET; [exact LR5| exact SLT| exact NTH5a| unfold WB_BIAS; lia]. }
        assert (ST6 : stk psegsS m6 (ac_lo F) (ac_sp F))
          by (eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6| cbn; split; [unfold S_V_OFF; lia| exact I]]).
        assert (MC6 : MemInvSc librep hp F d5 st5 m6 c6).
        { eapply (minvc_reframe_hS LR_FRAME LR_VM F d5a d5 st5 m5 m6 [(ac_sp F + S_V_OFF + 192, ac_sp F + S_V_OFF + 576)] c5 c6 LA5 LBL5).
          - exact V5.
          - exact REL5a.
          - exact WF5a.
          - exact CH5.
          - exact SCR5.
          - exact HP5.
          - exact CB5.
          - exact LR6.
          - exact AEF5.
          - exact SO5.
          - exact PAY5.
          - exact CFG5.
          - exact IB15.
          - exact IB25.
          - exact IB35.
          - exact ERR5.
          - exact UP5.
          - exact UR5.
          - exact SYS5.
          - exact SB5.
          - exact AUX5.
          -  
            lazymatch goal with |- _ /\ _ => split; [| exact ASTRm] | _ => idtac end.
            subst d5. cbn [sd_h d_h d_steps].
            assert (ES : d_steps d5a = d_steps d5h) by (subst d5a; reflexivity). rewrite ES in GZB5.
            apply (S_A15_lib.gz_bound_refileS d5h slot e1 e2 (d_steps d5h) (fun s g => GzBoundS.gz_runU s g)).
            + rewrite (vw_h_len _ (di_wf _ DI5h)). lia.
            + intros g. subst e2. cbn. discriminate.
            + exact GZB5.
          - exact AOK.
          - exact MU6.
          - exact WM6.
          - repeat constructor; cbn; unfold S_V_OFF; lia.
          - exact MI6.
          - exact ST6.
          - exact V6.
          - exact REL6.
          - exact (di_wf _ DI5).
          - reflexivity.
          - subst d5 d5a; reflexivity.
          - subst d5 d5a; reflexivity.
          - subst d5 d5a; reflexivity.
          - subst d5 d5a; reflexivity.
          - subst d5 d5a; reflexivity.
          - subst d5 d5a; reflexivity. }
        assert (PR56 : presS F (winVS F) m5 m6).
        { eapply (PA_hnO.presS_storeO F st5 (LA5 ++ LBL5) m5 m6 (winVS F) (ac_sp F + S_V_OFF + 192) (ac_sp F + S_V_OFF + 576));
            [exact HP5| exact AOK| unfold S_DS_FRAME, S_V_OFF; lia| exact MU6| exact WM6|].
          intros a Ha. unfold winVS. lia. }
        assert (KEEP6 : forall A cs, rw_cells psegsS m5 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF + 192 ->
                          0 <= A -> rw_cells psegsS m6 A cs).
        { intros A cs H HB H0. eapply rw_cells_transport; [exact H| exact MU6| exact WM6| cbn; split; [lia| exact I]]. }
        assert (N6 : rw_cells psegsS m6 (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 hnv)]) by (apply KEEP6; [exact N5| cbn; unfold S_V_OFF; lia| lia]).
        assert (LC06 : rw_cells psegsS m6 (ac_sp F - 336) [CB 112 l0]) by (apply KEEP6; [exact LC05| cbn; unfold S_V_OFF; lia| lia]).
        assert (LC26 : rw_cells psegsS m6 (ac_sp F - 336 + 112 + 8) [CB 112 l2]) by (apply KEEP6; [exact LC25| cbn; unfold S_V_OFF; lia| lia]).
        assert (SV6 : rw_cells psegsS m6 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv))
          by (apply KEEP6; [exact SV5| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia]).
         
        assert (MF05 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 0 + 2 + 0) d d5).
        { eapply mf_trans; [exact MF04| subst d5; eapply S_A15_lib.hstore_mf0S; exact MF4h| gzt; lia| lia]. }
        assert (OB6 : d_out_bytes d5 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBH; gzt; clear -OBH RM3; lia).
        eapply implMD_bind.
        { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d5 st5 m6 c6 ZF_inf_reset_which _
                    [PA_u 1; PA_i (wi_wbS c3 P); PA_i 0] S_A15_FMT [] []).
          - exact AOK.
          - exact MC6.
          - apply rw_cells_nil15S; lia.
          - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          - exact SPD16.
          - unfold S_DS_FRAME; lia.
          - lia.
          - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil15S; lia.
          - vm_compute; reflexivity.
          - cbn [note_siteGS.args_static_S Pf_iface.args_static app].
            split; [apply S_A15_lib.arg_u_ofS; lia|]. split; [apply S_A15_lib.arg_i_ofS; lia|].
            split; [apply S_A15_lib.arg_i_ofS; lia| exact I].
          - unfold nl. apply (S_A15_lib.reset_lineS_renders 1 (wi_wbS c3 P) 0); lia.
          - unfold ZF_inf_reset_which; vm_compute; reflexivity.
          - apply (S_A15_lib.reset_lineS_len 1).
          - apply (S_A15_lib.reset_lineS_bytes 1).
          - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia.
          - exact OB6.
          - exact FRM5. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0 & o1 & o2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & o3 & o4 & o5 & o6 & FR7 & fc7 & m7 & -> & FRM7 & Ed7
                         & MC7 & FC7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7, MC7. subst d7.
        set (l1 := s"inf_reset which=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply (S_A15_lib.reset_lineS_len 1)).
        assert (MF07 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 0 + 2 + 0 + 1) d (note_siteGS.vnote_d_S true l1 d5)).
        { eapply mf_trans; [exact MF05| apply PA_model.vnote_d_mf; [lia| subst d5; cbn; pose proof (mf_pc _ _ _ MF4h) as Q1;
                                                                       pose proof (mf_fe _ _ _ MF4h) as Q2; clear - Q1 Q2; lia]| gzt; lia| lia]. }
        apply implMD_ret.
        rewrite (ret_pc_even S_A15_RET_NOTE) by (unfold S_A15_RET_NOTE; cbn; lia).
        eapply (s15_post _ 0 m7 FR7 fc7); [lia|].
        assert (KEEP7 : forall A cs, rw_cells psegsS m6 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                          rw_cells psegsS m7 A cs).
        { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR7| unfold S_DS_FRAME; lia| lia|].
          intros a Ha X. unfold winVS in X. lia. }
        destruct (S_A15_lib.locals_closeS m7 (ac_sp F - 336) l0 (Z_to_bv 64 hnv) l2) as (loc7 & LOC7).
        { apply KEEP7; [exact LC06| lia| cbn; unfold S_V_OFF; lia]. }
        { apply KEEP7; [exact N6| lia| cbn; unfold S_V_OFF; lia]. }
        { apply KEEP7; [exact LC26| lia| cbn; unfold S_V_OFF; lia]. }
        apply evt_done. unfold arm_postS.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM7|]. split; [unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; cbn; lia|].
        split; [eexists; exact MC7|].
        split; [apply KEEP7; [exact SV6| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia]|].
        split; [exact LOC7|].
        split.
        { eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR05]|].
          eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [| exact PR56]; intros a X; left; exact X|].
          eapply P_fr_lib.presS_mono; [| exact PR7]. intros a X. left. exact X. }
        eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
      +  
        replace (rcv =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact RNO).
        apply implMD_ret. apply evt_done. cbn [fst snd]. cbv beta iota.
        unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind.
        set (d5a := sd_h d5h (set_nthN slot (d_h d5h) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})) in *.
        assert (DI5a : dinv d5a) by (apply S_A15_lib.hstore_dinvS; [exact DI5h| reflexivity| unfold K_INF; lia| exact HNR]).
        assert (MF05 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 0 + 2 + 0) d d5a).
        { eapply mf_trans; [exact MF04| eapply S_A15_lib.hstore_mf0S; exact MF4h| gzt; lia| lia]. }
        apply PA_fr_lib.implM_prefix'.
        eapply (s15_r2back _ (ac_sp F + S_V_OFF) (wi_wbS c3 P) (Z_to_bv 64 (wbS hnv)) rcv m5 FR5 fc5);
          [lia| lia| lia| unfold S_V_OFF; lia| intros _| intros E; exfalso; exact (RNO E)].
        eapply s15_note. apply evt_done.
        assert (OB5 : d_out_bytes d5a + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBH; gzt; clear -OBH RM3; lia).
        eapply implMD_bind.
        { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d5a st5 m5 c5 ZF_inf_reset_which _
                    [PA_u 1; PA_i (wbS hnv); PA_i rcv] S_A15_FMT [] []).
          - exact AOK.
          - exact MC5a.
          - apply rw_cells_nil15S; lia.
          - unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
          - exact SPD16.
          - unfold S_DS_FRAME; lia.
          - lia.
          - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil15S; lia.
          - vm_compute; reflexivity.
          - cbn [note_siteGS.args_static_S Pf_iface.args_static app].
            split; [apply S_A15_lib.arg_u_ofS; lia|]. split; [apply S_A15_lib.arg_i_ofS; lia|].
            split; [apply S_A15_lib.arg_i_ofS; exact RCR| exact I].
          - unfold nl. apply (S_A15_lib.reset_lineS_renders 1 (wbS hnv) rcv); [lia| lia| exact RCR].
          - unfold ZF_inf_reset_which; vm_compute; reflexivity.
          - apply (S_A15_lib.reset_lineS_len 1).
          - apply (S_A15_lib.reset_lineS_bytes 1).
          - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia.
          - exact OB5.
          - exact FRM5. }
        cbv beta. intros [] d6 st6 ms6 PO6.
        destruct PO6 as (o0 & o1 & o2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6
                         & MC6 & FC6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed6, MC6. subst d6.
        set (l1 := s"inf_reset which=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply (S_A15_lib.reset_lineS_len 1)).
        assert (MF06 : mf (1 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 0 + 2 + 0 + 1) d (note_siteGS.vnote_d_S true l1 d5a)).
        { eapply mf_trans; [exact MF05| apply PA_model.vnote_d_mf; [lia| subst d5a; cbn; pose proof (mf_pc _ _ _ MF4h) as Q1;
                                                                       pose proof (mf_fe _ _ _ MF4h) as Q2; clear - Q1 Q2; lia]| gzt; lia| lia]. }
        apply implMD_ret.
        rewrite (ret_pc_even S_A15_RET_NOTE) by (unfold S_A15_RET_NOTE; cbn; lia).
        eapply (s15_post _ rcv m6 FR6 fc6); [exact RCR|].
        assert (KEEP6 : forall A cs, rw_cells psegsS m5 A cs -> ac_sp F - 336 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF ->
                          rw_cells psegsS m6 A cs).
        { intros A cs H HA HB. eapply PA_hnO.rw_cells_presS_keepO; [exact H| exact PR6| unfold S_DS_FRAME; lia| lia|].
          intros a Ha X. unfold winVS in X. lia. }
        destruct (S_A15_lib.locals_closeS m6 (ac_sp F - 336) l0 (Z_to_bv 64 hnv) l2) as (loc6 & LOC6).
        { apply KEEP6; [exact LC05| lia| cbn; unfold S_V_OFF; lia]. }
        { apply KEEP6; [exact N5| lia| cbn; unfold S_V_OFF; lia]. }
        { apply KEEP6; [exact LC25| lia| cbn; unfold S_V_OFF; lia]. }
        apply evt_done. unfold arm_postS.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM6|]. split; [unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia|].
        split; [eexists; exact MC6|].
        split; [apply KEEP6; [exact SV5| unfold S_DS_FRAME, S_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_15S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF; lia]|].
        split; [exact LOC6|].
        split.
        { eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [exact (S_A15_lib.W15S_arm F)| exact PR05]|].
          eapply P_fr_lib.presS_mono; [| exact PR6]. intros a X. left. exact X. }
        eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

   
  Theorem S_A15_proof : S_A15.S_A15_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A15.S_A15_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 15%N
             reset_S_core BK15S BKK15S).
  Qed.
End Arm15S.
