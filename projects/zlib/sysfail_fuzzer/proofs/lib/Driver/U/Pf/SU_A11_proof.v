(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_def_site_stmtOSU deflatePending_siteOSU deflateBound_siteOSU
     compressBound_seg_r2 note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_hnO PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A11.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A11_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
 
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma u8D_steps11 : forall d : DS, d_steps (snd (A26D.u8D d)) = d_steps d.
Proof. intros d. unfold A26D.u8D. destruct (d_fe d <=? d_pc d); reflexivity. Qed.
Lemma u32D_steps11 : forall d : DS, d_steps (snd (u32D d)) = d_steps d.
Proof.
  assert (U16 : forall e : DS, d_steps (snd (A26D.u16D e)) = d_steps e).
  { intros e. unfold A26D.u16D.
    pose proof (u8D_steps11 e) as S1. destruct (A26D.u8D e) as [a e1]. cbn [snd] in S1.
    pose proof (u8D_steps11 e1) as S2. destruct (A26D.u8D e1) as [b e2]. cbn [snd] in S2 |- *. congruence. }
  intros d. unfold u32D.
  pose proof (U16 d) as S1. destruct (A26D.u16D d) as [a d1]. cbn [snd] in S1.
  pose proof (U16 d1) as S2. destruct (A26D.u16D d1) as [b d2]. cbn [snd] in S2 |- *. congruence.
Qed.

 
Section Arm11U.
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
   
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).
   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
   
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis KILL_SU : kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT_SU : hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis TW : F_printf_iface.towrite_stmt.
   
  Hypothesis WD_SU : want_def_site_stmtOSU.want_def_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis PEND_SU : deflatePending_siteOSU.deflatePending_siteOSU_stmt librep hp.
  Hypothesis BOUND_SU : deflateBound_siteOSU.deflateBound_siteOSU_stmt librep hp.
  Hypothesis CB_SU : compressBound_seg_r2.compressBound_seg_r2_stmt.
  Hypothesis NOTE_SU : note_siteGSU.note_siteGSU_stmt.
   
  Hypothesis Z11S : zstepS 11%N = ZArmsGen.op_def_query raw_malloc raw_free ps_so set_so_ps.
   
  Hypothesis BK11S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 11%N.
  Hypothesis BKK11S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 11%N.

  Theorem SU_A11_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 11%N.
  Proof.
    unfold arm_stmtSUx.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SAV LOC -> -> FRM FSZ GZR EXK.
    clear FSZ GZR.
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 11%N d) with (zstepS 11%N d).
    rewrite Z11S. unfold ZArmsGen.op_def_query.
    change (ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps) with want_def_site_stmtOSU.want_def_mPSU.
    rewrite <- S_DQ_ENTRY_arm. unfold wz in *.
     
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS
                      & SB & MEMI & ST & AUX & GZB).
    pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3).
    assert (ND : (SU_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (DPD : (deflatePending_siteOSU.DPD_DEPTH_SU <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in DPD.
    assert (DBD : (deflateBound_siteOSU.DBD_DEPTH_SU <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in DBD.
    pose proof (WD_DEPTH_SU_le GZCLOSE_STACK_SU GZS_LE) as WDL.
     
    destruct (locals_split11 m (ac_sp F - SU_DS_FRAME) loc LOC)
      as (w0 & b1 & p0 & p1 & b3 & wh & b5 & q0 & q1 & L0 & L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (sa_s0 _ (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) wh m FR fc);
      [ (unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)
      | (unfold SU_DS_FRAME, SU_TR_FRAME in *; lia)
      | (unfold SU_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia)
      | exact MEMI | exact L5 | ].
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
     
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_store11 m m1 (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 0)] _ ST MU1 WM1 HN1);
        cbn; unfold SU_DS_FRAME, ARM_STACK_SU in *; intuition lia. }
    assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|].
      rewrite vcells_size. cbn. unfold SU_V_OFF, SU_DS_FRAME in *; try unfold VSIZE; intuition lia. }
    assert (MC1 : MemInvSUc librep hp F d s m1 c).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d d s m m1 _ c c);
        try first [exact AOK| exact MI| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL| exact WF| reflexivity| apply Z.le_refl].
      unfold wbelow; repeat constructor; cbn; unfold SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia. }
     
    eapply implMD_bind.
    { eapply (WD_SU KILL_SU HPUT_SU LR_HP_NZ LR_FA_READY F (ac_sp F - SU_DS_FRAME) [] d s m1 c (ac_sp F - SU_DS_FRAME + 128));
        [ exact AOK | exact MC1
        | apply rw_cells_nilS; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
        | cbn; unfold SU_DS_FRAME in *; lia
        | unfold SU_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
        | lia
        | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | exact DI | exact RM1
        | unfold want_def_site_stmtOSU.ZD_TICKS_SU, ARM_TICKS_MAX in *; lia
        | unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia
        | right; split; [lia|]; split; [unfold SU_DS_SAVES_OFF; lia|]; split; [cbn; lia|]; split;
            [unfold SU_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia| eexists; exact HN1]
        | exact FRM
        | exact (LocalePresSU.LOCALE_OK_munchSU _ (ac_sp F - SU_DS_FRAME) (ac_sp F) m m1 MU1 WM1
            ltac:(constructor; [cbn [fst snd]; unfold SU_DS_FRAME in *; lia| constructor])
            ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia) (proj2 (proj2 EXK)))
        | clear - RM2; gzt; unfold ARM_TICKS_MAX in *; lia ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FRC2 & PR12 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even S_DQ_RET_WD) by (unfold S_DQ_RET_WD; cbn; lia).
    destruct (HNC ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as (hw & HN2 & HWE). clear HNC.
     
    eapply (implMD_run_bindS _ u32D); [intros st0; apply dsl_u32_run|].
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    pose proof (u32_simS hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (U32V & REL3 & WF3 & K23).
    pose proof (opnd_pre_ofS hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & U8P2 & PPOS2 & PTOP2).
    pose proof REL2 as (F1 & _).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (sa_s1 _ (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) (Z_to_bv 64 pv) m2 FR2 fc2).
    eapply evt_cut.
    { eapply (dsl_u32_spec (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) c2 (to_bytes (d_prog d2)) (ac_lo F) m2 FR2 fc2);
        [ exact V2
        | rewrite F1; unfold u8ro; exact PAY2
        | exact MEMI2
        | exact U8P2
        | destruct (stk_split psegsUS m2 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) ST2 ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [SS _]; exact SS
        | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SU_DS_FRAME, SU_V_OFF in *; lia
        | pose proof REL2 as (E1' & E2' & _); rewrite E1', E2'; unfold zlength in *; lia ]. }
     
    intros ms3 (x1u & y11 & y12 & y13 & m3 & -> & MU3 & WM3 & MI3 & V3 & U8R3 & ST3a).
    unfold u32_val, u32_pc in *.
    rewrite (ret_pc_even S_DQ_RET_U32) by (unfold S_DQ_RET_U32; cbn; lia).
    pose proof (u32_valS (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)) as U32R.
    rewrite U32V in U32R |- *.
     
    pose proof (u32D_prstepS d2) as PS3.
    pose proof (mf_pcfe _ _ _ MF2) as PC2.
    pose proof (prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    pose proof (u32D_steps11 d2) as EST3.
    assert (MF3 : mf (6 + GzCloseM.GZCLOSE_TICKS_S) d (snd (u32D d2))).
    { replace (6 + GzCloseM.GZCLOSE_TICKS_S) with ((6 + GzCloseM.GZCLOSE_TICKS_S) + 0) by lia.
      eapply mf_trans; [exact MF2| apply prstep_mf; [exact PS3| exact PC2]| gzt; lia| lia]. }
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
     
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS m2 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) ST2 ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [_ SH].
      eapply (stk_merge psegsUS m3 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F)); [exact ST3a| | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (stk_transport_disjoint psegsUS _ m2 m3); [exact SH| exact MU3| exact WM3|].
      cbn. unfold SU_DS_FRAME, SU_V_OFF in *. intuition lia. }
    assert (MC3 : MemInvSUc librep hp F (snd (u32D d2)) st2 m3 (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d2 _ st2 m2 m3 _ c2 _);
        try first [exact AOK| exact MC2| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| exact REL3| exact WF3
                  | exact E3P| exact E3C| exact E3H| exact E3T| exact E3A| exact E3B| exact E3S| exact E3N| exact EST3| reflexivity| exact (Z.eq_le_incl _ _ (eq_sym EST3))| apply Z.le_refl].
      unfold wbelow; repeat constructor; cbn; unfold SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia. }
     
    assert (PR01 : presSU F (winArmSU F) m m1).
    { eapply (presSU_storeO F s (LA ++ LBL) m m1 (winArmSU F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 136));
        [exact HP| exact AOK| lia| exact MU1| exact WM1| intros a Ha; right; unfold winDSU, SU_DS_SAVES_OFF; lia]. }
    assert (PR12w : presSU F (winArmSU F) m1 m2).
    { eapply presSU_weakenO; [| exact PR12]. intros a Ha. unfold want_def_site_stmtOSU.hnWinOSU in Ha.
      destruct Ha as [Ha|(_ & Ha)]; [left; exact Ha| right; unfold winDSU, SU_DS_SAVES_OFF; lia]. }
    assert (PR23 : presSU F (winArmSU F) m2 m3).
    { eapply (PA_minv.presSU_arm F st2 LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | apply scr_ivs_nilS].
      unfold PA_minv.wpres. constructor; [cbn; right; left; unfold SU_DS_FRAME, SU_V_OFF in *; lia|].
      constructor; [cbn; left; unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia| constructor]. }
    assert (PR03 : presSU F (winArmSU F) m m3) by (eapply presSU_trans; [exact PR01| eapply presSU_trans; [exact PR12w| exact PR23]]).
     
    destruct (rw_cells_of_stkS m3 (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME + 80) 4%nat ST3
                ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia) ltac:(unfold SU_DS_FRAME in *; lia)) as (pb3 & P3).
    destruct (rw_cells_of_stkS m3 (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME + 244) 4%nat ST3
                ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia) ltac:(unfold SU_DS_FRAME in *; lia)) as (qb3 & Q3).
    apply rw_cells_cb4_c4S in P3. apply rw_cells_cb4_c4S in Q3.
     
    eapply (sa_s2 _ (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) pv (fst (u32D d2)) _ _ m3 FR2 fc2);
      [ unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
      | unfold SU_DS_FRAME, SU_TR_FRAME in *; lia
      | unfold SU_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
      | destruct w as [[[[slot hnv] z] ds]|]; cbn in WRES; [destruct WRES as (WR1 & _); lia| lia]
      | lia
      | exact MI3 | exact P3 | exact Q3 | | ].
    -  
      intros m4 PZ MU4 WM4 MI4 P4 Q4. apply evt_done.
      destruct w as [[[[slot hnv] z] ds]|]; [cbn in WRES; destruct WRES as (WR1 & _); exfalso; lia|].
      apply implMD_ret. apply evt_done.
      assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|].
        rewrite vcells_size. cbn. unfold SU_V_OFF, SU_DS_FRAME in *; try unfold VSIZE; intuition lia. }
      assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
      { eapply (stk_store2_11 m3 m4 (ac_lo F) (ac_sp F) _ _ _ _ _ ST3 MU4 WM4 P4 Q4);
          cbn; unfold SU_DS_FRAME, ARM_STACK_SU in *; intuition lia. }
      assert (MC4 : MemInvSUc librep hp F (snd (u32D d2)) st2 m4 (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F _ _ st2 m3 m4 _ _ _);
          try first [exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact ST4| exact V4| exact REL3| exact WF3| reflexivity| apply Z.le_refl].
        unfold wbelow; repeat constructor; cbn; unfold SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia. }
      assert (PR34 : presSU F (winArmSU F) m3 m4).
      { pose proof MC3 as (LA3 & LBL3 & _ & _ & _ & _ & _ & HP3 & _).
        eapply (PA_minv.presSU_arm F st2 LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | apply scr_ivs_nilS].
        unfold PA_minv.wpres. constructor; [cbn; left; unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
        constructor; [cbn; left; unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia| constructor]. }
      assert (PR04 : presSU F (winArmSU F) m m4) by (eapply presSU_trans; [exact PR03| exact PR34]).
      assert (SAV4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presSU_keepO F (winArmSU F) m m4); [exact SAV| exact PR04| unfold SU_DS_SAVES_OFF; lia| |].
        - rewrite cells_size_C8S, LSV. unfold SU_DS_FRAME, SU_DS_SAVES_OFF, SU_TR_FRAME, ARM_STACK_SU in *; lia.
        - rewrite cells_size_C8S, LSV. intros a Ha [Hv|Hd]; unfold winVSU, winDSU, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia. }
      destruct (rw_cells_of_stkS m4 (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) 248%nat ST4
                  ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia) ltac:(unfold SU_DS_FRAME in *; lia)) as (loc4 & LOC4).
      unfold arm_postSU.
      do 27 eexists. exists FR2, fc2, m4, loc4.
      split; [reflexivity|].
      split; [exact FRM2|].
      split; [unfold DSL_SKIP; lia|].
      split; [exists (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)))); exact MC4|].
      split; [exact SAV4|]. split; [exact LOC4|]. split; [exact PR04|].
      eapply mf_arm_frame; [exact MF3| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -  
      intros m4 PNZ MU4 WM4 MI4 P4 Q4.
      destruct w as [[[[slot hnv] z] ds]|]; [| cbn in WRES; exfalso; lia].
      cbn in WRES. destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
      cbn in HWE. subst hw.
       
      assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|].
        rewrite vcells_size. cbn. unfold SU_V_OFF, SU_DS_FRAME in *; try unfold VSIZE; intuition lia. }
      assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
      { eapply (stk_store2_11 m3 m4 (ac_lo F) (ac_sp F) _ _ _ _ _ ST3 MU4 WM4 P4 Q4);
          cbn; unfold SU_DS_FRAME, ARM_STACK_SU in *; intuition lia. }
      assert (MC4 : MemInvSUc librep hp F (snd (u32D d2)) st2 m4 (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F _ _ st2 m3 m4 _ _ _);
          try first [exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact ST4| exact V4| exact REL3| exact WF3| reflexivity| apply Z.le_refl].
        unfold wbelow; repeat constructor; cbn; unfold SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia. }
      assert (PR34 : presSU F (winArmSU F) m3 m4).
      { pose proof MC3 as (LA3 & LBL3 & _ & _ & _ & _ & _ & HP3 & _).
        eapply (PA_minv.presSU_arm F st2 LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | apply scr_ivs_nilS].
        unfold PA_minv.wpres. constructor; [cbn; left; unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
        constructor; [cbn; left; unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia| constructor]. }
      assert (NTH3 : nthN slot (d_h (snd (u32D d2))) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (rewrite E3H; exact NTH2).
      assert (PWS3 : nthN slot (pws (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))) 0 = pv)
        by exact PWS2.
      assert (HN4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 hnv)]).
      { eapply rw_cells_transport; [| exact MU4| exact WM4| cbn; unfold SU_DS_FRAME in *; intuition lia].
        eapply rw_cells_transport; [exact HN2| exact MU3| exact WM3| cbn; unfold SU_DS_FRAME, SU_V_OFF in *; intuition lia]. }
      assert (SLR : 0 <= fst (u32D d2) mod 2^20 < 2^20) by (apply Z.mod_pos_bound; lia).
       
      destruct (DeflateApi2.deflatePending14_m ds) as [[rcv pending] pbits] eqn:EPD.
      cbv beta iota zeta.
       
      rewrite <- PWS3.
      eapply evt_cut.
      { eapply (PEND_SU F (ac_sp F - SU_DS_FRAME) (snd (u32D d2)) st2 m4
                  (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)))) [] slot z ds hnv
                  (Z_to_bv 64 0) (Z_to_bv 64 0));
          [ exact AOK | exact MC4 | apply rw_cells_nilS; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
          | cbn; unfold deflatePending_siteOSU.DPD_PEND_OFF_SU; lia
          | cbn; unfold SU_DS_FRAME in *; lia
          | unfold deflatePending_siteOSU.DPD_BITS_OFF_SU, SU_DS_FRAME in *; lia
          | unfold SU_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
          | lia
          | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
          | exact SLT | exact NTH3 | exact P4 | exact Q4
          | vm_compute; reflexivity
          | exact FRM2 ]. }
      intros ms5 PO5. unfold deflatePending_siteOSU.dpd_postOSU in PO5. rewrite EPD in PO5. cbv beta iota in PO5.
      destruct PO5 as (f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & f12 & f13 & fc5 & m5 & -> & FRM5 & RCR & PDR & PBR
                       & MC5 & PC5 & BC5 & PR45 & MU5 & WM5 & FRC5).
      rewrite PWS3.
      pose proof (pend_cells11 ds rcv pending pbits EPD) as [PCe BCe]. rewrite PCe in PC5. rewrite BCe in BC5.
      rewrite (ret_pc_even S_DQ_RET_PEND) by (unfold S_DQ_RET_PEND; cbn; lia).
      assert (PR45w : presSU F (winArmSU F) m4 m5).
      { eapply presSU_weakenO; [| exact PR45]. intros a Ha. right.
        unfold winDSU, deflatePending_siteOSU.DPD_PEND_OFF_SU, deflatePending_siteOSU.DPD_BITS_OFF_SU, SU_DS_SAVES_OFF in *. lia. }
      assert (HN5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presSU_keepO F _ m4 m5); [exact HN4| exact PR45| lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. cbn in Ha. unfold deflatePending_siteOSU.DPD_PEND_OFF_SU, deflatePending_siteOSU.DPD_BITS_OFF_SU. lia. }
       
      eapply (sa_s3 _ (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) pv (fst (u32D d2) mod 2^20) hnv (Z_to_bv 64 rcv) m5 FR2 fc5);
        [ unfold SU_DS_FRAME, ARM_STACK_SU in *; lia | unfold SU_DS_FRAME, SU_TR_FRAME in *; lia | exact HNR
        | apply rw_cells_C8_CB11S; exact HN5 | ].
      pose proof MC5 as (LA5 & LBL5 & _ & _ & _ & _ & _ & HP5 & _ & LR5 & _).
      rewrite <- PWS3.
      eapply evt_cut.
      { eapply (BOUND_SU F (ac_sp F - SU_DS_FRAME) (snd (u32D d2)) st2 m5
                  (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)))) [] slot z ds hnv
                  (fst (u32D d2) mod 2^20));
          [ exact AOK | exact MC5 | apply rw_cells_nilS; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
          | cbn; unfold SU_DS_FRAME in *; lia
          | unfold SU_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
          | lia
          | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
          | exact SLT | exact NTH3
          | intros NZ; destruct (LR_ZTINV _ _ _ _ _ LR5) as (_ & _ & GZN & _);
            destruct (GZN (nth (N.to_nat slot) (d_h (snd (u32D d2))) h_empty) z ds
                        ltac:(apply nth_In; rewrite (vw_h_len _ WF3); lia) ltac:(rewrite <- nthN_nth, NTH3; reflexivity)) as [G0|[_ HN]];
              [contradiction| exact HN]
          | lia
          | vm_compute; reflexivity
          | exact FRM5 ]. }
      intros ms6 PO6. unfold deflateBound_siteOSU.dbd_postOSU in PO6.
      destruct PO6 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & fc6 & m6 & -> & FRM6 & BNDR & MC6 & PR56 & FRC6).
      rewrite PWS3.
      rewrite (ret_pc_even S_DQ_RET_BOUND) by (unfold S_DQ_RET_BOUND; cbn; lia).
      assert (PR56w : presSU F (winArmSU F) m5 m6) by (eapply presSU_weakenO; [| exact PR56]; intros a []).
       
      eapply (sa_s4 _ (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) (fst (u32D d2) mod 2^20) _ m6 FR2 fc6).
      eapply (CB_SU _ (fst (u32D d2) mod 2^20) m6 FR2 fc6); [exact SLR|]. intros y11' y12' y13'.
      rewrite (ret_pc_even S_DQ_RET_CB) by (unfold S_DQ_RET_CB; cbn; lia).
       
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CB6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36
                         & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & GZB6).
      assert (PC6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + 80) [C4 (Z_to_bv 64 pending)]).
      { eapply (rw_cells_presSU_keepO F _ m5 m6); [exact PC5| exact PR56| lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia| intros a _ []]. }
      assert (BC6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + 244) [C4 (Z_to_bv 64 pbits)]).
      { eapply (rw_cells_presSU_keepO F _ m5 m6); [exact BC5| exact PR56| lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia| intros a _ []]. }
      destruct (rw_cells_of_stkS m6 (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) 8%nat ST6
                  ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia) ltac:(unfold SU_DS_FRAME in *; lia)) as (rb6 & RB6).
      pose proof (rw_cells_cb_wordsSU m6 (ac_sp F - SU_DS_FRAME) [] 1 rb6 [] RB6) as RB6'.
      cbn [zcells zjunks app map firstn skipn] in RB6'.
      eapply (sa_s5 _ (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) (fst (u32D d2) mod 2^20)
                (deflateBound_siteOSU.dbd_valSU (snd (u32D d2)) ds (fst (u32D d2) mod 2^20)) (Deflate.compressBound_m (fst (u32D d2) mod 2^20))
                pending pbits (hnv mod 256 - 64) (Z_to_bv 64 rcv) _ m6 FR2 fc6);
        [ unfold SU_DS_FRAME, ARM_STACK_SU in *; lia | unfold SU_DS_FRAME, SU_TR_FRAME in *; lia
        | unfold SU_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
        | exact PDR | exact PBR | exact MEMI6 | exact PC6 | exact BC6 | exact RB6' | ].
      intros m7 MU7 WM7 MI7 RC7 PC7 BC7. apply evt_done. cbv beta.
       
      assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { unfold VAT in *. eapply rw_cells_transport; [exact V6| exact MU7| exact WM7|].
        rewrite vcells_size. cbn. unfold SU_V_OFF, SU_DS_FRAME in *; try unfold VSIZE; intuition lia. }
      assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)).
      { eapply (stk_store11 m6 m7 (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) _ _ ST6 MU7 WM7 RC7);
          cbn; unfold SU_DS_FRAME, ARM_STACK_SU in *; intuition lia. }
      assert (MC7 : MemInvSUc librep hp F (snd (u32D d2)) st2 m7 (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F _ _ st2 m6 m7 _ _ _);
          try first [exact AOK| exact MC6| exact MU7| exact WM7| exact MI7| exact ST7| exact V7| exact REL3| exact WF3| reflexivity| apply Z.le_refl].
        unfold wbelow; repeat constructor; cbn; unfold SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia. }
      assert (PR67 : presSU F (winArmSU F) m6 m7).
      { eapply (presSU_storeO F st2 (LA6 ++ LBL6) m6 m7 (winArmSU F) (ac_sp F - SU_DS_FRAME) (ac_sp F - SU_DS_FRAME + 8));
          [exact HP6| exact AOK| lia| exact MU7| exact WM7| intros a Ha; right; unfold winDSU, SU_DS_SAVES_OFF; lia]. }
       
      apply implMD_hd_getS. cbv beta.
      rewrite (wb_of_mod11 hnv) by lia.
      rewrite (low20 (fst (u32D d2))) by lia.
      pose proof (mf_out_bytes _ _ _ MF3) as OBX.
      pose proof (compressBound_small (fst (u32D d2) mod 2^20) SLR) as [_ CBR].
      assert (WBR : 0 <= hnv mod 256 < 256) by (apply Z.mod_pos_bound; lia).
      eapply implMD_bind.
      { eapply (NOTE_SU librep hp LR_FRAME LR_VM TW F (ac_sp F - SU_DS_FRAME) (snd (u32D d2)) st2 m7
                  (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))
                  ZF_def_query_wb
                  (query_line11 (hnv mod 256 - 64) (fst (u32D d2) mod 2^20)
                                (deflateBound_siteOSU.dbd_valSU (snd (u32D d2)) ds (fst (u32D d2) mod 2^20))
                                (Deflate.compressBound_m (fst (u32D d2) mod 2^20)) pending pbits rcv)
                  [PA_i (hnv mod 256 - 64); PA_lu (fst (u32D d2) mod 2^20);
                   PA_lu (deflateBound_siteOSU.dbd_valSU (snd (u32D d2)) ds (fst (u32D d2) mod 2^20));
                   PA_lu (Deflate.compressBound_m (fst (u32D d2) mod 2^20)); PA_u pending; PA_i pbits; PA_i rcv]
                  SU_FMT_DEF_QUERY [Z_to_bv 64 rcv] []);
          [ exact AOK | exact MC7
          | apply rw_cells_nilS; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
          | cbn; unfold SU_DS_FRAME in *; lia
          | unfold SU_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
          | lia
          | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
          | pose proof (rw_cells_bytes_at _ _ _ _ RC7) as B; cbn [cells_bytes cbytes u64s] in B |- *; exact B
          | exact fmt_static_dqS
          | cbn [Pf_iface.args_static Pf_iface.arg_static app];
            repeat split; try lia;
            first [ apply unsigned_mod32S | apply unsigned_litS; lia | apply sx32_u32_low11; lia | apply sx32_i32_low11; lia ]
          | apply zline_def_query11; lia
          | apply fp_calls_dqS
          | apply query_line11_len
          | apply query_line11_bytes
          | unfold zlength; cbn [length]; unfold SU_DS_FRAME, SU_V_OFF in *; lia
          | unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; gzt; lia
          | exact FRM6 ]. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & FR9 & fc9 & m9 & -> & FRM9 & Ed9
                       & MC9 & FRc9 & PR79 & MU9 & WM9).
      cbn [snd] in Ed9. subst d9.
      set (l9 := query_line11 _ _ _ _ _ _ _) in *.
      assert (LL9 : 1 <= zlength l9 <= 239) by (subst l9; apply query_line11_len).
      pose proof (mf_pcfe _ _ _ MF3) as PC3.
      assert (MF9 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 1) d (PA_model.vnote_d true l9 (snd (u32D d2)))).
      { eapply mf_trans; [exact MF3| apply vnote_d_mf; [lia| exact PC3]| gzt; lia| lia]. }
      rewrite (ret_pc_even S_DQ_RET_NOTE) by (unfold S_DQ_RET_NOTE; cbn; lia).
       
      assert (PR09 : presSU F (winArmSU F) m m9).
      { eapply presSU_trans; [exact PR03|]. eapply presSU_trans; [exact PR34|]. eapply presSU_trans; [exact PR45w|].
        eapply presSU_trans; [exact PR56w|]. eapply presSU_trans; [exact PR67|].
        eapply presSU_weakenO; [| exact PR79]. intros a Ha. left. exact Ha. }
      assert (SAV9 : rw_cells psegsUS m9 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presSU_keepO F (winArmSU F) m m9); [exact SAV| exact PR09| unfold SU_DS_SAVES_OFF; lia| |].
        - rewrite cells_size_C8S, LSV. unfold SU_DS_FRAME, SU_DS_SAVES_OFF, SU_TR_FRAME, ARM_STACK_SU in *; lia.
        - rewrite cells_size_C8S, LSV. intros a Ha [Hv|Hd]; unfold winVSU, winDSU, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia. }
      pose proof MC9 as (LA9 & LBL9 & V9 & REL9 & WF9 & CH9 & SCR9 & HP9 & CB9 & LR9 & AEF9 & SO9 & PAY9 & CFG9 & IB19 & IB29 & IB39
                         & ERR9 & UP9 & UR9 & SYS9 & SB9 & MEMI9 & ST9 & AUX9 & GZB9).
      destruct (rw_cells_of_stkS m9 (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) 248%nat ST9
                  ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia) ltac:(unfold SU_DS_FRAME in *; lia)) as (loc9 & LOC9).
       
      apply implMD_ret.
      eapply (sa_s6 _ rcv m9 FR9 fc9); [exact RCR|].
      apply evt_done. rewrite (rc_ok11 rcv).
      unfold arm_postSU.
      do 27 eexists. exists FR9, fc9, m9, loc9.
      split; [reflexivity|].
      split; [exact FRM9|].
      split; [rewrite <- (rc_ok11 rcv); destruct (rcv =? 0); lia|].
      split; [eexists; exact MC9|].
      split; [exact SAV9|]. split; [exact LOC9|]. split; [exact PR09|].
      eapply mf_arm_frame; [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

   
  Theorem SU_A11_proof : SU_A11_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold SU_A11_stmt.
    exact (arm_stmtSUxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 11%N
             SU_A11_core
             BK11S BKK11S).
  Qed.
End Arm11U.
