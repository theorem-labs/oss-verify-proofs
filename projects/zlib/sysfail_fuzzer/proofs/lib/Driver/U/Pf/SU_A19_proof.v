(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_inf_site_stmtOSU inflatePrime_sitePSU note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib SU_A19.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A19_walk SU_A19_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac bnd := try unfold SU_DS_FRAME in *; try unfold SU_DS_SAVES_OFF in *;
  try unfold ARM_STACK_SU in *; try unfold SU_TR_FRAME in *; lia.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition fr19U (loc : list byte) (sv : list word) : list cell := CB 248 loc :: map C8 sv.

Lemma fr19U_size : forall loc (sv : list word), length sv = 13%nat -> Z.of_nat (cells_size (fr19U loc sv)) = SU_DS_FRAME.
Proof. intros loc sv L. unfold fr19U, SU_DS_FRAME. cbn [cells_size csize]. rewrite cs_mapC8_19U, L. reflexivity. Qed.

Section Arm19SU.
  Context {rc : runConstT}.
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
   
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
   
  Variable srep_inf  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep      : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
   
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_SLOT_INF : LR_SLOT_INF_lawSU librep srep_inf trep tfp hfp.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
   
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
   
  Hypothesis KILL : kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT : hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis Z19S : zstepS 19%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_prime raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK19S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 19%N.
  Hypothesis BKK19S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 19%N.
   
  Hypothesis WI : want_inf_site_stmtOSU.want_inf_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis IPS : inflatePrime_sitePSU.inflatePrime_sitePSU_stmt librep hp srep_inf trep tfp hfp.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.

   
  Lemma exit19U : forall F (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) (st' : PState) (rcv : Z) (loc : list byte)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvSU librep hp F d' st' m' ->
    rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) (fr19U loc sv) ->
    presSU F (winArmSU F) m m' -> arm_frame d d' ->
    arm_postSU librep hp F 19%N d m sv gp tp (rcv, d') st'
      (MS (mkR ra (wz (ac_sp F - SU_DS_FRAME)) gp tp t0 t1 t2 s0 (wz rcv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) FR' (wz SU_DEPI) fc' None m' (seg_rom psegsUS)).
  Proof using.
    intros until fc'. intros FC RR MS FRM PR AF.
    unfold fr19U in FRM. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv) in FRM.
    pose proof (proj1 (rw_cells_app psegsUS _ _ _ _) FRM) as [B1 SV].
    unfold arm_postSU. cbv beta iota.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', loc.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RR|]. split; [exact MS|].
    split; [exact SV|]. split; [exact B1|]. split; [exact PR| exact AF].
  Qed.

   
  Lemma lr_stack19U : forall F st (m m' : mem) (d : DS) ps (LA LBL : list block) W hi,
    suactx_ok F -> librep m d ps LA LBL -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> arena_blocks_of d LA ->
    munch W m m' -> PA_fr_lib.wbelow W (ac_lo F) hi -> librep m' d ps LA LBL.
  Proof using LR_FRAME.
    intros F st m m' d ps LA LBL W hi AOK LR HP ABO MU WB.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (PW : 0 <= PLIB_W_LO /\ PLIB_W_HI <= AddrUS.img_hi /\ AddrUS.img_hi <= ATOP)
      by (clear - AL; unfold PLIB_W_LO, PLIB_W_HI; cbn in *; lia).
    apply (LR_FRAME m m' d ps LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
    assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
    { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
      - destruct Ha as (b & Hb & Hr).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb))
          as (R1 & _ & _ & R4 & _). lia.
      - destruct Ha as (b & Hb & Hr). apply PA_fr_lib.In_lib_arena in Hb.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (R1 & _ & _ & R4 & _). lia. }
    rewrite wa_unsigned by (clear - R PW AL AH; lia). eapply PA_fr_lib.wbelow_outside; [exact WB| clear - R PW AL ALO; lia].
  Qed.

   
   
   
  Theorem iprime_SU : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 19%N.
  Proof using GZS_LE HPUT IPS KILL LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_SLOT_INF LR_VM LR_ZSTRM LR_ZTINV NOTE TW WI Z19S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SVC LOC -> -> FC _ GZR XK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    assert (WID : want_inf_site_stmtOSU.WI_DEPTH_SU GZCLOSE_STACK_SU <= 20608).
    { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
      unfold want_inf_site_stmtOSU.WI_DEPTH_SU, want_inf_site_stmtOSU.WI_FRAME_SU, hput_siteSU.HPUT_DEPTH_SU, kill_stmtSU.KILL_STACK_SU.
      lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
        assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
      apply Z.leb_le in CV. lia. }
    assert (ND : (SU_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (SPDB : 0 <= (ac_sp F - 352) <= 2^64) by (clear - ALO ALS AL AAB AB47; lia).
    assert (FRM : rw_cells psegsUS m (ac_sp F - 352) (fr19U loc sv)).
    { unfold fr19U. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact LOC| exact SVC]. }
    pose proof (fr19U_size loc sv LSV) as FSZ. unfold SU_DS_FRAME in FSZ.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 19%N d) with (zstepS 19%N d).
    rewrite Z19S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_prime.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps)
      with want_inf_site_stmtOSU.want_inf_mPSU.
    rewrite <- su19_entry_arm. unfold wz in *.
     
    apply PA_fr_lib.implM_prefix'.
    eapply su19_w0. apply evt_done.
    unfold SU19_WANT_INF. change AddrUS.f_want_inf with want_inf_site_stmtOSU.P_WANT_INF_SU.
    eapply implMD_bind.
    { eapply (WI KILL HPUT LR_HP_NZ LR_FA_READY F (ac_sp F - 352) (fr19U loc sv) d st m c 0).
      - exact AOK.
      - exact MC.
      - exact FRM.
      - rewrite FSZ; bnd.
      - exact SPD16.
      - bnd.
      - bnd.
      - exact DI.
      - exact RM1.
      - unfold want_inf_site_stmtOSU.ZI_TICKS_SU. lia.
      - lia.
      - left. reflexivity.
      - exact FC.
      -  
        exact (proj2 (proj2 XK)).
      -  
        gzt. lia. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FC2 & MC2 & FRM2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even SU19_RET_WI) by (unfold SU19_RET_WI; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by exact (PA_model.mf_pcfe _ _ _ MF2).
    assert (PR02 : presSU F (winArmSU F) m m2).
    { eapply SU_A15_lib.presSU_mono; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
    destruct (proj1 (MemInvSUc_NL librep hp F d2 st2 m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & C6B2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2
                       & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
    destruct (SU_A15_lib.u8_pre_ofSU hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC & PRE & PPOS & PTOP).
    pose proof REL2 as (F1 & F2 & Frest).
    assert (PB : u8ro psegsUS m2 (mv_prog c2) (to_bytes (d_prog d2))) by (rewrite F1; unfold u8ro; exact PAY2).
    assert (PLEN : mv_prog c2 + mv_prog_len c2 <= ac_lo F).
    { rewrite F1, F2. unfold zlength in *. rewrite ?PA_fr_lib.to_bytes_length. lia. }
    destruct (stk_split psegsUS m2 (ac_lo F) (ac_sp F - 352) (ac_sp F) ST2 ltac:(bnd)) as [STL STU].
     
    destruct (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (EV1 & REL3 & WF3 & K3).
    pose proof (PA_model.u8D_prstep d2) as PS3.
    pose proof (U_u8.u8_val_range c2 (to_bytes (d_prog d2))) as U8R. rewrite <- EV1 in U8R.
    destruct (u16_sim19U hp (ac_pay F) (ac_cfg F) (snd (A26D.u8D d2)) (set_pc c2 (U_u8.u8_pc c2)) REL3 WF3) as (EV2 & REL4 & WF4 & K4 & PS4).
    pose proof K3 as (KP1 & _). rewrite KP1 in EV2, REL4.
    pose proof (U_u8.u8_pre_next _ _ _ PRE) as PRE3.
    pose proof PRE3 as (_ & _ & _ & _ & _ & LE3 & _).
    pose proof (H_u16.u16_bounds (mv_frame_end (set_pc c2 (U_u8.u8_pc c2))) (to_bytes (d_prog d2)) (mv_pc (set_pc c2 (U_u8.u8_pc c2))) LE3) as [UB _].
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 19) (A26D.choiceD 19)); [intros st0; apply A26D.dsl_choice_run|].
    rewrite choice_u8_19U. cbn [fst snd]. cbv beta.
    eapply (SU_A15_lib.implMD_run_bindSU DslPrimD.dsl_u16 A26D.u16D); [intros st0; apply A26D.dsl_u16_run|].
    cbv beta.
     
    apply PA_fr_lib.implM_prefix'.
    eapply su19_w1. unfold SU19_U8. change AddrUS.f_dsl_u8 with U_u8.U_DSL_U8.
    eapply evt_cut; [eapply U_u8.dsl_u8_spec; [exact V2| exact PB| exact MEMI2| exact PRE]|].
    cbv beta. intros ms3 (z11 & z12 & z13 & m3 & -> & MU3 & WM3 & MI3 & VA3 & PB3).
    rewrite (ret_pc_even SU19_RET_U8) by (unfold SU19_RET_U8; cbn; lia).
     
    eapply su19_w2. unfold SU19_U16. change AddrUS.f_dsl_u16 with U_u16_SU.SU_DSL_U16.
    assert (STL3 : stk psegsUS m3 (ac_lo F) (ac_sp F - 352)).
    { eapply stk_transport_disjoint; [exact STL| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [| exact I]. bnd. }
    eapply evt_cut.
    { eapply (U_u16_SU_proof.U_dsl_u16_SU_proof (ac_sp F - 352) (ac_sp F + SU_V_OFF) (set_pc c2 (U_u8.u8_pc c2)) (to_bytes (d_prog d2)) (ac_lo F));
        [exact VA3| exact PB3| exact MI3| exact PRE3| exact STL3| bnd| bnd| exact PLEN]. }
    cbv beta. intros ms4 (y1 & y11 & y12 & y13 & y14 & y15 & m4 & -> & MU4 & WM4 & MI4 & VA4 & PB4 & STL4).
    rewrite (ret_pc_even SU19_RET_U16) by (unfold SU19_RET_U16; cbn; lia).
    rewrite <- EV1, <- EV2.
    set (u := fst (A26D.u8D d2)) in *.
    set (d3 := snd (A26D.u8D d2)) in *.
    set (d4 := snd (A26D.u16D d3)) in *.
    set (c4 := set_pc (set_pc c2 (U_u8.u8_pc c2)) (H_u16.u16_pc (set_pc c2 (U_u8.u8_pc c2)) (to_bytes (d_prog d2)))) in *.
     
    set (W := [((ac_sp F + SU_V_OFF) + 16, (ac_sp F + SU_V_OFF) + 24); ((ac_sp F - 352) - 32, (ac_sp F - 352))]) in *.
    assert (MU24 : munch W m2 m4).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU3]| exact MU4]. unfold sub_fp, W. cbn [outside]. intros x Hx. tauto. }
    assert (WM24 : wmono psegsUS m2 m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
    assert (WB : PA_fr_lib.wbelow W (ac_lo F) ((ac_sp F + SU_V_OFF) + 648)).
    { unfold PA_fr_lib.wbelow, W. repeat constructor; cbn [fst snd]; bnd. }
    assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STL4| | bnd].
      eapply stk_transport_disjoint; [exact STU| exact MU24| exact WM24|]. unfold W. cbn [disjoint_from].
      split; [bnd| split; [bnd| exact I]]. }
    assert (PS24 : PA_model.prstep d2 d4) by (eapply prstep_trans19U; [exact PS3| exact PS4]).
    assert (KP24 : PA_model.dkeep d2 d4) by (eapply PA_model.dkeep_trans; [exact K3| exact K4]).
    pose proof KP24 as (KQ1 & KQ2 & KQ3 & KQ4 & KQ5 & KQ6 & KQ7 & KQ8 & KQ9 & _).
    assert (NL4 : MemInvSUcNL hp F d4 st2 m4 c4 LA2 LBL2 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d4)))).
    { eapply (minvnl_reframe19U hp F d2 d4 st2 m2 m4 W c2 c4); [exact AOK| exact NL2| exact MU24| exact WM24| exact WB| exact MI4| exact ST4
        | exact VA4| exact REL4| exact WF4| reflexivity| reflexivity| exact KQ6| exact KQ4| exact KQ5| exact KQ7| exact KQ1| exact KQ2| exact KQ8
        | exact KQ9| exact (prstep_steps19U _ _ PS24)]. }
    assert (LR4 : librep m4 d4 (pws c2) LA2 LBL2).
    { apply (LR_VM m4 d2 d4 (pws c2) LA2 LBL2); [| exact KQ4| exact KQ5| exact KQ7| exact KQ6].
      eapply (lr_stack19U F st2 m2 m4 d2 (pws c2) LA2 LBL2 W ((ac_sp F + SU_V_OFF) + 648)); [exact AOK| exact LR2| exact HP2| | exact MU24| exact WB].
      eapply PA_fr_lib.arena_chain_blocks_of. exact CH2. }
    assert (MC4 : MemInvSUc librep hp F d4 st2 m4 c4).
    { apply (proj2 (MemInvSUc_NL librep hp F d4 st2 m4 c4)). exists LA2, LBL2. split; [exact NL4| exact LR4]. }
    assert (FRM4 : rw_cells psegsUS m4 (ac_sp F - 352) (fr19U loc sv)).
    { eapply rw_cells_transport; [exact FRM2| exact MU24| exact WM24|]. rewrite FSZ. unfold W. cbn [disjoint_from].
      split; [bnd| split; [bnd| exact I]]. }
    assert (PR04 : presSU F (winArmSU F) m m4).
    { eapply PA_fr_lib.presSU_trans; [exact PR02| exact (presSU_w19U F st2 (LA2 ++ LBL2) m2 m4 AOK HP2 MU24 WM24)]. }
    assert (MF4 : mf (1 + GzCloseM.GZCLOSE_TICKS_S) d d4).
    { eapply mf_plus0_19U; [exact MF2| exact (PA_model.prstep_mf _ _ PS24 PC2)| gzt; lia]. }
    assert (DI4 : dinv d4) by exact (PA_model.prstep_dinv _ _ PS24 PC2 DI2).
    assert (PC4 : d_pc d4 <= d_fe d4) by exact (PA_model.mf_pcfe _ _ _ MF4).
    assert (AF4 : arm_frame d d4) by (eapply mf_arm_frame; [exact MF4| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia]).
    assert (VR : 0 <= fst (A26D.u16D d3) < 65536) by (rewrite EV2; unfold H_u16.u16_val; exact UB).
     
    eapply (su19_w3 _ pv u m4); [exact PVR| exact U8R| |].
    -  
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
      eapply (exit19U F d d4 m m4 sv _ _ st2 2 loc); [exact FC2| lia| exists c4; exact MC4| exact FRM4| exact PR04| exact AF4].
    -  
      intros PNZ.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite (bits_eq19U _ (proj1 U8R)).
      set (bits := u mod 19 - 1) in *.
      set (value := fst (A26D.u16D d3)) in *.
      assert (BTR : -2^31 <= bits < 2^31) by (unfold bits; pose proof (Z.mod_pos_bound u 19 ltac:(lia)); lia).
      assert (VR' : -2^31 <= value < 2^31) by lia.
      destruct (InflateApi2.inflatePrime_m ist bits value) as [ist' rcv] eqn:EPR.
      cbn beta iota.
      unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbv beta.
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite KQ4; exact NTH).
      assert (PWSL4 : nthN slot (pws c4) 0 = pv) by exact PWSL.
      apply PA_fr_lib.implM_prefix'.
      rewrite <- PWSL4.
      unfold SU19_IPRIME. change AddrUS.f_inflatePrime with inflatePrime_sitePSU.P_INFLATEPRIME_SU.
      eapply evt_cut.
      { eapply (IPS F (ac_sp F - 352) d4 st2 m4 c4 slot hnv z ist bits value (fr19U loc sv));
          [ exact LR_SLOT_INF | exact LR_BLKS | exact LR_ZTINV | exact LR_HP_SOME | exact LR_HP_NZ | exact LR_ZSTRM | exact AOK
          | exact MC4 | exact FRM4
          | rewrite FSZ; bnd
          | exact SPD16
          | bnd
          | unfold inflatePrime_sitePSU.IPRIME_DEPTH_SU; bnd
          | exact DI4 | exact SLT | exact NTH4 | exact BTR | exact VR'
          | unfold SU19_RET_IP; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
          | exact FC2 ]. }
      cbv beta. intros ms5 PO5. rewrite EPR in PO5.
      destruct PO5 as (y0 & y2 & y3 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & y4 & y5 & y6 & y7 & FR5 & fc5 & m5 & -> & FC5 & RC5 & MC5 & FRM5 & PR45).
      apply evt_done.
      rewrite (ret_pc_even SU19_RET_IP) by (unfold SU19_RET_IP; cbn; lia).
      set (D5 := sd_h d4 (set_nthN slot (d_h d4) {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hnv |})) in *.
      assert (MF5 : mf (1 + GzCloseM.GZCLOSE_TICKS_S) d D5) by (eapply mf_plus0_19U; [exact MF4| exact (mf_sd_h19U _ _ _ _ MF4)| gzt; lia]).
      assert (PC5 : d_pc D5 <= d_fe D5) by exact (PA_model.mf_pcfe _ _ _ MF5).
      assert (PR05 : presSU F (winArmSU F) m m5).
      { eapply PA_fr_lib.presSU_trans; [exact PR04| eapply SU_A15_lib.presSU_mono; [| exact PR45]; intros a X; left; exact X]. }
      assert (OBD : d_out_bytes D5 + 239 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF5) as OBm. gzt. clear - OBm RM3. lia. }
       
      apply PA_fr_lib.implM_prefix'.
      eapply (su19_w4 _ rcv m5 FR5 fc5). apply evt_done.
      unfold SU19_NOTE. change AddrUS.f_dsl_note with note_siteGSU.P_DSL_NOTE_SU.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 352) D5 st2 m5 c4 ZF_inf_primeSU19 _
                  [PA_i bits; PA_i value; PA_i rcv] SU19_FMT [] (fr19U loc sv)).
        - exact AOK.
        - exact MC5.
        - exact FRM5.
        - rewrite FSZ; bnd.
        - exact SPD16.
        - bnd.
        - bnd.
        - cbn [u64s map app]. apply bytes_at_nil. exact SPDB.
        - vm_compute. reflexivity.
        - cbn [Pf_iface.args_static app].
          split; [apply SU_A15_lib.arg_i_ofSU; exact BTR|].
          split; [apply SU_A15_lib.arg_i_ofSU; exact VR'|].
          split; [apply SU_A15_lib.arg_i_ofSU; exact RC5| exact I].
        - apply zline_inf_primeSU19; [exact BTR| exact VR'| exact RC5].
        - vm_compute. reflexivity.
        - apply prime_line19U_len.
        - apply prime_line19U_bytes.
        - unfold zlength. cbn [Datatypes.length Z.of_nat]. bnd.
        - exact OBD.
        - exact FC5. }
      cbv beta. intros [] D6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & ED6 & MC6
                       & FRM6 & PR6 & MU6 & WM6).
      cbn [snd] in ED6, MC6. subst D6.
      pose proof (prime_line19U_len bits value rcv) as LL1.
      pose proof (PA_model.vnote_d_mf true (prime_line19U bits value rcv) D5 (proj2 LL1) PC5) as MFN.
      pose proof (mf_trans _ _ _ _ _ MF5 MFN ltac:(gzt; lia) ltac:(lia)) as MF6.
      rewrite (ret_pc_even SU19_RET_NOTE) by (unfold SU19_RET_NOTE; cbn; lia).
       
      apply implMD_ret.
      eapply (su19_w5 _ rcv m6 FR6 fc6); [exact RC5|].
      apply evt_done.
      rewrite snez_rc_okZ19U.
      eapply exit19U; [exact FC6| unfold ZArmsD.rc_okZ, DSL_OK, DSL_LIBERR; destruct (rcv =? Z_OK); lia| eexists; exact MC6| exact FRM6| |].
      + eapply PA_fr_lib.presSU_trans; [exact PR05| eapply SU_A15_lib.presSU_mono; [| exact PR6]; intros a X; left; exact X].
      + eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
  Qed.

   
  Theorem SU_A19_proof : SU_A19.SU_A19_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK19S BKK19S GZS_LE HPUT IPS KILL LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_SLOT_INF LR_VM LR_ZSTRM
              LR_ZTINV NOTE TW WI Z19S.
    unfold SU_A19.SU_A19_stmt.
    exact (arm_stmtSUxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 19%N
             iprime_SU BK19S BKK19S).
  Qed.
End Arm19SU.
