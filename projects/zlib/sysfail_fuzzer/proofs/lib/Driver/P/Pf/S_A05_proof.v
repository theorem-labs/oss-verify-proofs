(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogDefInit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkWantS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_mut.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S5 Require Import S5_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A05_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A05.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import want_def_site_stmtOS deflateTune_siteOS note_siteGS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
 
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

 
 
 
Lemma cs_mapC8_5 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Lemma t5_u8_5 : forall v P x, u8_val (set_pc v x) P = fst (obyte (mv_frame_end v) P x) /\ u8_pc (set_pc v x) = snd (obyte (mv_frame_end v) P x).
Proof. intros v P x. unfold u8_val, u8_pc, obyte. vmcbn. destruct (x <? mv_frame_end v); split; reflexivity. Qed.
 
Lemma t5_b_eq : forall c P, u8_val (a5o_c3 c P) P = t5_b c P.
Proof. intros c P. unfold a5o_c3. rewrite (proj1 (t5_u8_5 _ _ _)). reflexivity. Qed.
Lemma t5_c4_eq : forall c P, a5o_c4 c P = set_pc c (t5_pc4 c P).
Proof.
  intros c P. unfold a5o_c4.
  pose proof (proj2 (t5_u8_5 (a5o_c2 c P) P (PA_mut.u16_pc (a5o_c2 c P) P))) as E.
  change (set_pc (a5o_c2 c P) (PA_mut.u16_pc (a5o_c2 c P) P)) with (a5o_c3 c P) in E. rewrite E. reflexivity.
Qed.

 
Lemma zline_def_tune5 : forall g l n c rc, -2^31 <= g < 2^31 -> -2^31 <= l < 2^31 -> -2^31 <= n < 2^31 -> -2^31 <= c < 2^31 ->
  -2^31 <= rc < 2^31 ->
  renders ZF_def_tune_g [PA_i g; PA_i l; PA_i n; PA_i c; PA_i rc]
          (s"def_tune g=" ++ sdecZ g ++ s" l=" ++ sdecZ l ++ s" n=" ++ sdecZ n ++ s" c=" ++ sdecZ c ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

 
Lemma presS_wd0_arm5 : forall F m m', presS F (hnWinOS F 0) m m' -> presS F (winArmS F) m m'.
Proof. intros F m m' H. eapply P_fr_lib.presS_mono; [| exact H]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. Qed.
Lemma presS_V_arm5 : forall F m m', presS F (winVS F) m m' -> presS F (winArmS F) m m'.
Proof. intros F m m' H. eapply P_fr_lib.presS_mono; [| exact H]. intros a X. left. exact X. Qed.
Lemma presS_cur_arm5 : forall F m m', presS F (fun a => ac_sp F + S_V_OFF + 16 <= a < ac_sp F + S_V_OFF + 24) m m' ->
  presS F (winArmS F) m m'.
Proof. intros F m m' H. eapply P_fr_lib.presS_mono; [| exact H]. intros a Ha. cbv beta in Ha. left. unfold winVS. lia. Qed.

Section Arm5S.
  Context {rc : runConstT}.
  #[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : (word -> option byte) -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : (word -> option byte) -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).

  

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_SLOT_DEF : LR_SLOT_DEF_lawS librep srep_def.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
   
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis KILL : KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis Z5S : zstepS 5%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_tune raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK5S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 5%N.
  Hypothesis BKK5S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 5%N.
   
  Hypothesis WD : want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis DTUNE : deflateTune_siteOS_stmt librep hp srep_def.
  Hypothesis NOTE : note_siteGS_stmt.

  

  Definition tune5_goal : Prop :=
    forall (F : actxS) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (sv : list word) (loc : list byte) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      sactx_ok F -> MemInvS librep hp F d s m -> dinv d -> arm_room d ->
      length sv = 13%nat -> rw_cells psegsS m (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsS m (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
      gp = wz (ac_gp F) -> tp = wz RATP -> frm0 fc -> dblk d -> ExitKitP.exit_kitP m ->
      implM psegsS (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 5%N d) s
            (arm_postS librep hp F 5%N d m sv gp tp)
            (MS (mkR ra (wz (ac_sp F - S_DS_FRAME)) gp tp t0 t1 t2 (wz (ac_sp F + S_V_OFF)) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz (S_ARM_ENTRY 5%N)) fc None m (seg_rom psegsS)).

  Theorem tune5_core : tune5_goal.
  Proof.
    unfold tune5_goal.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM LSV SVC LOC -> -> FC BLK0 XK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof PA_fr_lib.S_V_OFF_val as EVO.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (WDD : WD_DEPTH_S <= 65536) by (vm_compute; discriminate).
    assert (ND : S_VNOTE_DEPTH <= 65536) by (vm_compute; discriminate).
     
    set (frame := CB 232 loc :: map C8 sv).
    assert (FRM : rw_cells psegsS m (ac_sp F - 336) frame).
    { subst frame. change (CB 232 loc :: map C8 sv) with ([CB 232 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LOC|]. exact SVC. }
    assert (FRS : Z.of_nat (cells_size frame) = 336).
    { subst frame. cbn [cells_size csize]. rewrite cs_mapC8_5, LSV. reflexivity. }
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 5%N d) with (zstepS 5%N d).
    rewrite Z5S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_tune.
    rewrite <- S_T5_ENTRY_arm. unfold wz in *.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (t5_s0 _ m FR fc).
    apply evt_done.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.dT_want_def_blk raw_malloc raw_free ps_so set_so_ps d st BLK0) as TWD.
    eapply implMD_bind.
    { eapply BudLift.implM_tall_and; [| exact TWD].
      eapply (WD LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL HPUT F (ac_sp F - 336) frame d st m c 0).
      all: first [ exact AOK | exact MI | exact FRM | exact DI | exact FC | exact RM1 | exact SPD16
                 | exact (proj2 (proj2 XK))
                 | (unfold GzCloseM.GZCLOSE_TICKS_S; lia)
                 | (left; reflexivity)
                 | (rewrite FRS; unfold S_DS_FRAME; lia)
                 | (unfold S_DS_FRAME; lia)
                 | (unfold ZD_TICKS_S; lia)
                 | lia
                 | (idtac "UNSOLVED-WD"; match goal with |- ?G => idtac G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 [PO2 BW2]. cbn [fst snd] in BW2. destruct BW2 as [BLK2 _].
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FRM2
                     & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even S_T5_RET_WD) by (unfold S_T5_RET_WD; cbn; lia).
    unfold wz in *.
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & C6B2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2
                       & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    pose proof (S_A15_lib.u8_pre_ofS hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    set (P := to_bytes (d_prog d2)) in *.
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & Frest).
    assert (PB2 : u8ro psegsS m2 (mv_prog c2) P) by (rewrite F1; unfold u8ro; exact PAY2).
    assert (OP2 : opnd_pre (ac_sp F + S_V_OFF) c2 P).
    { pose proof PRE2 as (WFp & A8p & VPp & VBp & PLp & LEp & FEp & PPp & SEPp).
      refine (conj WFp (conj _ (conj VBp (conj PLp (conj LEp (conj FEp (conj _ SEPp))))))); lia. }
    assert (PRA2 : presS F (winArmS F) m m2) by exact (presS_wd0_arm5 F m m2 PR2).
     
    eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_bounded _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD 258%N));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_bounded_run|]. cbv beta.
    eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_bounded _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD 258%N));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_bounded_run|]. cbv beta.
    eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_bounded _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD 258%N));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_bounded_run|]. cbv beta.
    eapply (S_A15_lib.implMD_run_bindS (DslPrimD.dsl_choice _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.choiceD 128%N));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_choice_run|]. cbv beta zeta.
    pose proof (tune_reads_simO hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as RS. cbv zeta in RS. fold P in RS.
    destruct RS as (REL4 & WF4 & K24 & PS24 & EG & EL & EN & EC).
    rewrite EG, EL, EN, EC. clear EG EL EN EC.
    fold (a5o_dr d2).
    assert (EU1 : PA_mut.u16_val c2 P = t5_u1 c2 P) by reflexivity.
    assert (EU2 : PA_mut.u16_val (a5o_c1 c2 P) P = t5_u2 c2 P) by reflexivity.
    assert (EU3 : PA_mut.u16_val (a5o_c2 c2 P) P = t5_u3 c2 P) by reflexivity.
    rewrite EU1, EU2, EU3, (t5_b_eq c2 P). clear EU1 EU2 EU3.
    pose proof (t5_c4_eq c2 P) as C4E.
    set (d4 := a5o_dr d2) in *. set (c4 := a5o_c4 c2 P) in *.
    pose proof K24 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    pose proof (PA_model.prstep_mf _ _ PS24 PC2) as MF24.
    pose proof (PA_model.prstep_dinv _ _ PS24 PC2 DI2) as DI4.
    pose proof (mf_trans _ _ _ _ _ MF2 MF24 ltac:(gzt; lia) ltac:(lia)) as MF04.
    assert (BLK4 : dblk d4) by exact (dblk_eqh d2 d4 BLK2 E4H).
     
    assert (MSTORE : forall m4, munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m2 m4 -> wmono psegsS m2 m4 ->
                       mem_inv psegsS m4 -> VAT psegsS m4 (ac_sp F + S_V_OFF) c4 ->
                       MemInvSc librep hp F d4 st2 m4 c4 /\ presS F (fun a => ac_sp F + S_V_OFF + 16 <= a < ac_sp F + S_V_OFF + 24) m2 m4).
    { intros m4 MU WM MI4 V4.
      apply (S_A15_lib.s15_minv_store librep hp LR_FRAME LR_VM F d2 d4 st2 m2 m4 c2 c4); try assumption.
      - eapply stk_transport_disjoint; [exact ST2| exact MU| exact WM| cbn; split; [unfold S_V_OFF; lia| exact I]].
      - unfold S_DS_FRAME, S_V_OFF; lia.
      - lia.
      - reflexivity.
      - reflexivity.
      - destruct PS24 as (pc0 & rng0 & E0 & _). rewrite E0. reflexivity. }
    assert (FSTORE : forall m4, munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m2 m4 -> wmono psegsS m2 m4 ->
                       rw_cells psegsS m4 (ac_sp F - 336) frame).
    { intros m4 MU WM. eapply rw_cells_transport; [exact FRM2| exact MU| exact WM|]. rewrite FRS. cbn. split; [lia| exact I]. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (t5_rd _ (ac_sp F + S_V_OFF) pv c2 P m2 FR2 fc2); [exact V2| exact PB2| exact MEMI2| exact OP2| exact PVR| |].
    -  
      intros m4 y1 y10 y11 y12 y13 y14 y19 y20 PV0 V4 PB4 MU4 WM4 MI4.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
      rewrite <- C4E in V4.
      destruct (MSTORE m4 MU4 WM4 MI4 V4) as [MC4 PR24].
      pose proof (FSTORE m4 MU4 WM4) as FRM4.
      pose proof (proj1 (rw_cells_app psegsS m4 _ [CB 232 loc] (map C8 sv)) FRM4) as [LOC4 SV4].
      unfold arm_postS. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FC2|]. split; [unfold DSL_SKIP; lia|]. split; [exists c4; exact MC4|].
      split; [exact SV4|]. split; [exact LOC4|].
      split; [exact (PA_fr_lib.presS_trans F _ m m2 m4 PRA2 (presS_cur_arm5 F m2 m4 PR24))|].
      eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -  
      intros m4 g l n ch y15 y16 PNZ Eg El En Ech V4 PB4 MU4 WM4 MI4.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite <- C4E in V4.
      destruct (MSTORE m4 MU4 WM4 MI4 V4) as [MC4 PR24].
      pose proof (FSTORE m4 MU4 WM4) as FRM4.
      assert (ECH : ch = 1 + t5_b c2 P mod 128) by lia. clear Ech. subst g l n ch.
      pose proof (Z.mod_pos_bound (t5_u1 c2 P) 259 ltac:(lia)) as GB. pose proof (Z.mod_pos_bound (t5_u2 c2 P) 259 ltac:(lia)) as LB.
      pose proof (Z.mod_pos_bound (t5_u3 c2 P) 259 ltac:(lia)) as NB. pose proof (Z.mod_pos_bound (t5_b c2 P) 128 ltac:(lia)) as CB'.
       
      lazymatch goal with |- context [deflateTune_m ?a ?b ?cc ?dd ?ee] =>
        destruct (deflateTune_m a b cc dd ee) as [ds' rcv] eqn:ET end.
      cbv beta iota.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbv beta.
      change (sd_h d4 (set_nthN slot (d_h d4) {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hnv |}))
        with (LibRepDef_r2.def_slot_set d4 slot z ds' hnv).
      set (d5 := LibRepDef_r2.def_slot_set d4 slot z ds' hnv) in *.
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite E4H; exact NTH).
      assert (PWSL4 : nthN slot (pws c4) 0 = pv) by exact PWSL.
       
      apply PA_fr_lib.implM_prefix'.
      rewrite <- PWSL4.
      eapply evt_cut.
      { eapply (DTUNE LR_SLOT_DEF LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM F d4 st2 m4 c4 slot z ds hnv
                  (t5_u1 c2 P mod 259) (t5_u2 c2 P mod 259) (t5_u3 c2 P mod 259) (1 + t5_b c2 P mod 128) (ac_sp F - 336) frame).
         
        all: try first [ exact AOK | exact MC4 | exact DI4 | exact BLK4 | exact FRM4 | exact SPD16 | exact SLT | exact NTH4 | exact FC2 ].
        all: try (unfold S_T5_RET_TUNE; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity).
        all: try (rewrite FRS; unfold S_DS_FRAME; lia).
        all: first [ (unfold S_DS_FRAME; lia)
                   | (unfold DEFLATETUNE_DEPTH_S; lia)
                   | (repeat split; lia)
                   | (idtac "UNSOLVED-DTUNE"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros ms5 PO5. unfold dtune_postOS in PO5. rewrite ET in PO5.
      destruct PO5 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc5 & m5 & -> & FC5 & RCR
                       & MC5 & DI5 & PR45 & FRM5).
      fold d5 in MC5, DI5.
      apply evt_done.
      assert (MF45 : mf 0 d4 d5) by exact (hstore_mf0 _ _ _ _ MF24).
      pose proof (mf_trans _ _ _ _ _ MF04 MF45 ltac:(gzt; lia) ltac:(lia)) as MF05.
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      assert (OB5 : d_out_bytes d5 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; gzt; clear - OBX RM3; lia).
       
      rewrite (ret_pc_even S_T5_RET_TUNE) by (unfold S_T5_RET_TUNE; cbn; lia).
      apply PA_fr_lib.implM_prefix'.
      eapply (t5_s5 _ m5 FR2 fc5).
      apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d5 st2 m5 c4 ZF_def_tune_g _
                  [PA_i (t5_u1 c2 P mod 259); PA_i (t5_u2 c2 P mod 259); PA_i (t5_u3 c2 P mod 259); PA_i (1 + t5_b c2 P mod 128); PA_i rcv]
                  S_FMT_DEF_TUNE [] frame).
         
        - exact AOK.
        - exact MC5.
        - exact FRM5.
        - rewrite FRS; unfold S_DS_FRAME; lia.
        - exact SPD16.
        - unfold S_DS_FRAME; lia.
        - lia.
        - cbn [u64s map app concat]; apply bytes_at_nil; lia.
        - vm_compute; reflexivity.
        - cbn [Pf_iface.args_static app].
          split; [apply S_A15_lib.arg_i_ofS; lia|]. split; [apply S_A15_lib.arg_i_ofS; lia|].
          split; [apply S_A15_lib.arg_i_ofS; lia|]. split; [apply S_A15_lib.arg_i_ofS; lia|].
          split; [apply S_A15_lib.arg_i_ofS; exact RCR| exact I].
        - unfold nl; apply zline_def_tune5; [lia| lia| lia| lia| exact RCR].
        - unfold ZF_def_tune_g; vm_compute; reflexivity.
        - apply tune_lineO_len.
        - apply tune_lineO_bytes.
        - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia.
        - exact OB5.
        - exact FC5. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MC6 & FRM6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6, MC6. subst d6.
      set (l1 := s"def_tune g=" ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply tune_lineO_len).
      pose proof (mf_trans _ _ _ _ _ MF05 (PA_model.vnote_d_mf true l1 d5 ltac:(lia) PC5) ltac:(gzt; lia) ltac:(lia)) as MF06.
      apply implMD_ret.
       
      rewrite (ret_pc_even S_T5_RET_NOTE) by (unfold S_T5_RET_NOTE; cbn; lia).
      eapply (t5_s6 _ rcv m6 FR6 fc6); [exact RCR|].
      replace (if rcv =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ; reflexivity).
      apply evt_done.
      pose proof (proj1 (rw_cells_app psegsS m6 _ [CB 232 loc] (map C8 sv)) FRM6) as [LOC6 SV6].
      unfold arm_postS. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FC6|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia|].
      split; [eexists; exact MC6|].
      split; [exact SV6|]. split; [exact LOC6|].
      split.
      { eapply PA_fr_lib.presS_trans; [exact (PA_fr_lib.presS_trans F _ m m2 m4 PRA2 (presS_cur_arm5 F m2 m4 PR24))|].
        exact (PA_fr_lib.presS_trans F _ m4 m5 m6 (presS_V_arm5 F m4 m5 PR45) (presS_V_arm5 F m5 m6 PR56)). }
      eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

  

  Theorem S_A05_proof : S_A05.S_A05_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
   
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv gz_whinv
    librep hp srep_def LR_FRAME LR_VM LR_KINDS LR_SLOT_DEF LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM LR_FA_READY TW KILL HPUT Z5S
    BK5S BKK5S WD DTUNE NOTE.
    unfold S_A05.S_A05_stmt, arm_stmtSxB.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SVC LOC Egp Etp FC FS GR XK BPRE.
    pose proof BPRE as [S1 [BP KP]].
    eapply implM_mono.
    - eapply (BudLift.implM_tall_and psegsS _ _ _
                (fun p : (Z * DS) * PState => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                 /\ dblk (snd (fst p)))).
      + exact (tune5_core F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
                 AOK MI DI AR LSV SVC LOC Egp Etp FC KP XK).
      + eapply BlkLift.tall_and2.
        * apply (BK5S d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact I| exact BP].
        * apply (BKK5S d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact I| exact BP| exact KP].
    - intros [rcv d'] s' ms' [PO [BD KD]]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      assert (AF : arm_frame d d').
      { unfold arm_postS in PO. repeat match type of PO with ex _ => destruct PO as [? PO] end.
        destruct PO as (_ & _ & _ & _ & _ & _ & _ & AFX). exact AFX. }
      pose proof (af_steps _ _ AF) as ES.
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|]. rewrite ES. unfold BUD_W, BUD_F. lia.
  Qed.
End Arm5S.
