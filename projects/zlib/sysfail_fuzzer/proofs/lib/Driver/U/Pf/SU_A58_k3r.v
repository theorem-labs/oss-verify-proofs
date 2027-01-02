(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From Stdlib Require Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_minvT PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS GzStateP GzCallP GzCloseS GzCloseHinvP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap ZHooksS GzRunS GzRunNoWf GzCloseRunS GzCloseRunQ GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunNoWf GzCloseRunNoWf ZliftBremsS HclearListS GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslSpec.ZLiftSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCloseSU GzCallConcU GzRepsC tr_hget_SU tr_hget_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_slot_forget_SU U_slot_forget_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_proof SU_A35_note SU_A35_lib SU_A36_proof SU_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRheapLawsU SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_hset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU hget0_siteSU_proof note_siteGSU towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipMismatch Require Ubsan Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A58_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A58_case SU_A58_k0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma implMD_ret_bind58U3 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k a d) st Q ms -> implM psegsUS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H.
Qed.

Section SU58K3R.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis reject : GzipMismatch.Spec.contract
    (GzipMismatch.Ubsan.image OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC true).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawSU hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_DROP_GZ : LR_DROP_GZ_lawSU librep.
  Hypothesis Z58S : zstepS 58%N = GzCloseArmS.op_gz_close raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK58S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 58%N.
  Hypothesis BKK58S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 58%N.
  Hypothesis GZCLOSE : @GzCloseSU.gzclose_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose
    GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Hypothesis GZCLOSE_R : @GzCloseSU.gzclose_r_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose_r
    GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Hypothesis GZCLOSE_W : @GzCloseSU.gzclose_w_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose_w
    GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Hypothesis NFDS : TrampSysStmtSU.tramp_sysm_nfdsSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.

   
  #[local] Abbreviation arm58U_body :=
    (SU_A58_k0.arm58U_body zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp).

  Lemma core58U_K3R : forall (F : actxSU) (d : DS), SU_A58_case.case58U_k3r d -> arm58U_body F d.
  Proof using reject LR_FRAME LR_FRAME_S LR_HP_NZ LR_KINDS LR_VM LR_ZTINV Z58S NFDS NOTE.
    intros F d CASE. unfold SU_A58_k0.arm58U_body.
    intros st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    destruct CASE as [CV CH].
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (IMGH : AddrUS.img_hi <= ac_lo F) by (clear - ALO AR; lia).
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((58 =? 27)%N) with false. change ((28 <=? 58)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    lazymatch type of FSZ with _ -> _ /\ _ => rename FSZ into FSZab; pose proof (fun HL => proj1 (FSZab HL)) as FSZ | _ => idtac end. rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))).
    rewrite Z58S. unfold GzCloseArmS.op_gz_close.
    rewrite SU_A58_k0.S58_ENTRY_arm.
    pose proof MC as (LA & LBL & V & REL & WF & CHA & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
     
    destruct (SU_A36_proof.locals_C8_36 psegsUS m _ loc LOC) as (lx & ly & w8 & Llx & Lly & SPL).
    assert (CW : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + 128) [C8 w8]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m _ _ 1 1 SPL) as X. cbn in X. exact X. }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. unfold wz.
    eapply (ss58_s0 _ (ac_sp F - SU_DS_FRAME) w8 m); [exact MEMI| exact CW|].
    intros m0 CZ MU0 WM0 MI0. apply evt_done.
    assert (STK0 : stk psegsUS m0 (ac_lo F) (ac_sp F))
      by (eapply SU_A36_proof.stk_wmono36; [exact ST| exact WM0| exact IMGH| unfold SU_TR_FRAME in *; clear - ATR AB47; lia]).
    assert (V0 : VAT psegsUS m0 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V| exact MU0| exact WM0|].
      rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME; clear; lia. }
    assert (MC0 : MemInvSUc librep hp F d st m0 c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m0 _ c c);
        first [ exact AOK | exact MC | exact MU0 | exact WM0 | exact MI0 | exact STK0 | exact V0 | exact REL | exact WF
              | reflexivity
              | apply Z.le_refl
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *;
                 clear - ARS; lia)
              | lia
              | (match goal with |- ?G => idtac "K3R_MC0_LEFT" G end; fail 1) ]. }
    eapply implMD_bind.
    { eapply (SU_A58_k0.hget58U librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d st m0 c (Z_to_bv 64 0));
        [exact AOK| exact MC0| exact CZ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m1 & -> & -> & ED2 & EW & MC1 & PVR & RES & MU1 & WM1).
    cbn [fst snd] in ED2, EW, MC1, PVR, RES. subst d2.
    set (pcn := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    set (d2 := sd_pc d pcn) in *. set (c2 := set_pc c pcn) in *.
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    rewrite (ret_pc_even S58_RET_HGET) by (unfold S58_RET_HGET; cbn; lia).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss58_s1. apply evt_done.
    eapply (SU_A37_proof.choice_stepSU librep hp LR_FRAME LR_VM 3%N _ F d2 st m1 c2 _ (ac_sp F - SU_DS_FRAME));
      [exact AOK| exact MC1|].
    intros m2 z11 z12 z13 MC2 MU2 WM2 PR2 B1R MF2. cbv beta.
    rewrite (ret_pc_even S58_RET_U8) by (unfold S58_RET_U8; cbn; lia).
    change ((3 =? 0)%N) with false. cbv iota.
    set (c3 := set_pc c2 (u8_pc c2)) in *. set (d3 := SU_A37_proof.chd_m d2) in *.
    pose proof (vw_cur _ WF) as CUR.
    assert (PCB : d_op_off d <= pcn <= d_fe d /\ d_pc d <= pcn).
    { unfold pcn. destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [LT|GE]; [clear - CUR LT; lia| clear - CUR GE; lia]. }
    assert (B1E : SU_A37_proof.chb_m d2 = SU_A58_case.b1_58U d).
    { unfold SU_A58_case.b1_58U, SU_A37_proof.chb_m, d2, pcn. rewrite SU_A58_k0.d1E58U. reflexivity. }
    destruct (SU_A37_proof.chd_sd d2) as [x3 E3].
    assert (DF : d_h d3 = d_h d /\ d_t d3 = d_t d /\ d_blocks d3 = d_blocks d /\ d_arena d3 = d_arena d
                 /\ d_alloc_n d3 = d_alloc_n d /\ d_steps d3 = d_steps d /\ d_out_bytes d3 = d_out_bytes d).
    { unfold d3. rewrite E3. unfold d2. destruct d; cbn; repeat split. }
    destruct DF as (DH3 & DT3 & DB3 & DA3 & DN3 & DS3 & DO3).
    destruct (proj1 (MemInvSUc_NL librep hp F d3 st m2 c3) MC2) as (LA3 & LBL3 & NL3 & LR3).
    pose proof NL3 as (V3 & REL3 & WF3 & CHA3 & SCR3 & HP3 & BRK3 & AEF3 & SO3 & PAY3 & CFG3 & B13 & B23 & B33 & ERR3
                       & SOP3 & PRE3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZB3).
    lazymatch type of GZB3 with _ /\ _ => destruct GZB3 as [GZB3 ASTR3] | _ => idtac end.
    unfold wz in *.
     
    pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV. rewrite LSV in CSV.
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2|
        rewrite CSV; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; clear; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU1| exact WM1|
        rewrite CSV; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; clear; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU0| exact WM0|
        rewrite CSV; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; clear; lia]. }
    destruct (SU_A36_proof.locals_carve36 m2 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) ST3
                ltac:(unfold ARM_STACK_SU, SU_DS_FRAME in *; clear - ARS; lia) ltac:(unfold SU_DS_FRAME; clear; lia))
      as (lc2 & LC2).
    assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_lo F).
    { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). clear - R4 Hr ALO. lia. }
    assert (GT : GLOBALS_TOP <= ac_lo F) by (clear - ALO AL AR; unfold GLOBALS_TOP; lia).
    assert (PR02 : presSU F (winArmSU F) m m2).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans|].
      - eapply (SU_A36_proof.presSU_of_munch36 F (winArmSU F) _ m m0);
          [exact KB| exact GT| unfold ARM_STACK_SU in *; clear - ARS; lia| exact MU0| exact WM0|].
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros q Hq;
          unfold winArmSU, winVSU, winDSU, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; clear - Hq ARS; lia.
      - eapply (SU_A36_proof.presSU_of_munch36 F (winArmSU F) _ m0 m1);
          [exact KB| exact GT| unfold ARM_STACK_SU in *; clear - ARS; lia| exact MU1| exact WM1|].
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros q Hq;
          unfold winArmSU, winVSU, winDSU, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; clear - Hq ARS; lia.
      - eapply SU_A36_proof.presSU_monoG; [exact PR2| intros q X0; left; exact X0]. }
    assert (MF3 : mf (0 + 0) d d3).
    { apply (mf_trans 0 0 d d2 d3); [apply SU_A37_proof.mf_sd_pc; clear - PCB; lia| exact MF2| clear; lia| clear; lia]. }
    destruct w as [[slot e]|].
    2: {  
         assert (OC2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 0)]).
         { eapply (rw_cells_transport psegsUS); [exact RES| exact MU2| exact WM2|].
           cbn [disjoint_from cells_size csize]. unfold SU_V_OFF, SU_DS_FRAME; clear; lia. }
         apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
         eapply (ss58_s2 _ (ac_sp F - SU_DS_FRAME) pv (SU_A37_proof.chb_m d2) 0 m2);
           [exact PVR| exact B1R| clear; lia| exact MEMI3| exact OC2| | | | |].
         - intros _. apply evt_done. cbv iota. apply implMD_ret. apply evt_done.
           unfold arm_postSU.
           do 31 eexists. split; [reflexivity|].
           split; [exact FRM|]. split; [unfold DSL_SKIP; clear; lia|].
           split; [exists c3; exact MC2|].
           split; [exact SV2|]. split; [exact LC2|]. split; [exact PR02|].
           apply (mf_arm_frame (0 + 0) d d3 MF3). unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia.
         - intros PNZ. exfalso. apply PNZ. reflexivity.
         - intros PNZ. exfalso. apply PNZ. reflexivity.
         - intros PNZ. exfalso. apply PNZ. reflexivity.
         - intros PNZ. exfalso. apply PNZ. reflexivity. }
     
    destruct RES as (SL & EE & PNZ & HPP & (g & HPG) & HNR & OC).
    assert (HNE : h_n e <> 1).
    { unfold SU_A58_case.hn58U in CH. revert EW CH.
      destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N (SU_A58_case.b0_58U d) mod 16)%N K_GZ
                  (d_h (SU_A58_case.d1_58U d))) as [s0|]; intros EW CH; [| discriminate EW].
      injection EW as E1 E2. rewrite E2. exact CH. }
    assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
    assert (EIN : In e (d_h d)) by (rewrite EE, nthN_nth; apply nth_In; pose proof (vw_h_len _ WF) as HL; lia).
    pose proof (LR_ZTINV m d (pws c) LA LBL LR) as ZI.
    destruct ZI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM). lazymatch type of GSM with _ /\ _ => destruct GSM as [GSM _] | _ => idtac end.
    destruct (GSM e g EIN HPG) as [[_ HNG]|[MODE HNW]];
      [exfalso; apply HNE; rewrite HNG; reflexivity|].
    assert (OC2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 (h_n e))]).
    { eapply (rw_cells_transport psegsUS); [exact OC| exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize]. unfold SU_V_OFF, SU_DS_FRAME; clear; lia. }
     
    destruct (LR_KINDS m2 d3 (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
    assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite DH3, <- EE; exact HPG).
    pose proof (KG slot g SL HPG3) as HINV.
    change (pws c3) with (pws c) in HINV. rewrite <- PVE in HINV.
    destruct HINV as (GRP & GRD & GWR).
    pose proof GRP as (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (k0 & Kk & Ak & Sk) & _).
    assert (PA0 : blk_addr k0 = pv) by (rewrite Ak; reflexivity).
    assert (K0L : In k0 LBL3) by exact (LibBlkMap.bmap_In _ _ _ _ Kk).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3
                  ltac:(apply in_or_app; right; apply in_or_app; right; exact K0L)) as (KR1 & KR2 & KR3 & KR4 & KR5).
    assert (PAL : pv mod 8 = 0) by (rewrite <- PA0; clear - KR2; Z.div_mod_to_equations; lia).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (ss58_s2 _ (ac_sp F - SU_DS_FRAME) pv (SU_A37_proof.chb_m d2) (h_n e) m2);
      [exact PVR| exact B1R| exact HNR| exact MEMI3| exact OC2| | | | |].
    -  
      intros PZ. exfalso. rewrite PVE in PZ. clear - PZ PNZ. lia.
    -  
      intros _ V0'. exfalso. rewrite B1E in V0'. clear - V0' CV. lia.
    -  
      intros _ _ H1. exfalso. exact (HNE H1).
    -  
      intros _ V1 _ q11 q12.
      eapply evt_mono.
      { eapply (GzipMismatch.Ubsan.lower _ _ _ true reject)
          with (m := m2) (L := LibBlkMap.bmap (d_blocks d3) LBL3) (p := pv) (g := g).
        - apply unsigned_lit. exact PVR.
        - exact PAL.
        - rewrite MODE. unfold GzStateS.GZ_WRITE, GzStateS.GZ_READ. clear. lia.
        - exact (conj GRP (conj GRD GWR)). }
      intros ms' PO. unfold GzCloseS.gzclose_r_mis_post in PO. destruct PO as (a1' & a2' & a3' & ->).
      cbv beta.
       
      cbv iota. rewrite HPG. cbv iota.
      assert (VK1 : (Z.to_N (SU_A37_proof.chb_m d2) mod 3)%N = 1%N).
      { apply N2Z.inj. rewrite SU_A36_proof.choice_val by (clear - B1R; lia). exact V1. }
      assert (MR : (GzStateS.gz_mode g =? GzStateS.GZ_READ) = false) by (rewrite MODE; reflexivity).
      assert (HR : (h_n e =? DslZlibS.GZ_R) = false) by (rewrite HNW; reflexivity).
      rewrite VK1. cbv zeta.
      unfold GzCloseArmS.gzc_call, GzCloseArmS.gzc_closes.
      change ((1 =? 0)%N) with false. change ((1 =? 1)%N) with true. change ((1 =? 2)%N) with false.
      rewrite MR, HR. cbn [orb andb]. cbv iota.
      apply implMD_ret_bind58U3. cbv beta. apply implMD_ret_bind58U3. cbv beta.
       
      rewrite (ret_pc_even S58_RET_GZR3) by (unfold S58_RET_GZR3; cbn; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss58_r3. apply evt_done.
       
      assert (FRM2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME) ([CB 248 lc2] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m2 _ [CB 248 lc2] (map C8 sv))). split; [exact LC2|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia)
        end.
        exact SV2. }
      pose proof ROOM as (_ & _ & RM3).
      assert (OB3 : d_out_bytes d3 + 239 < 2^63) by (rewrite DO3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - RM3; lia).
      exact (SU_A58_k0.tail58U librep hp LR_FRAME LR_FRAME_S LR_VM NFDS NOTE F d d3 m sv st m2 c3 lc2 1%N (-2) 0 (0 + 0)
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc
               AOK MC2 LSV FRM2 PR02 MF3 ltac:(clear; lia) ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia) OB3 FRM
               ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia)).
    -  
      intros _ V2'. exfalso. rewrite B1E in V2'. clear - V2' CV. lia.
  Qed.
End SU58K3R.
