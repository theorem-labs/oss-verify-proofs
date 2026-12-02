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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.    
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

 
Lemma gzclose_w_run58U : forall g, GzCloseRunS.gzclose_ok g -> GzStateS.gz_mode g = GzStateS.GZ_WRITE ->
  GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_w_m hk g) (GzStateS.gz_blks g)
    (fun a kept => kept = [] /\ (GzStateS.gz_s32 (GzStateS.gz_err g) -> GzStateS.gz_s32 a)).
Proof.
  intros g OK MW. apply GzRunNoWf.gz_runS_of_runL_nowf.
  exact (GzCloseRunQ.gzclose_w_runL_q GzCloseRunNoWf.def_end_free GzCompRunNoWf.gz_comp_run_L_nowf
           GzCompRunNoWf.gz_comp_run_bufs_nowf GzCompRunNoWf.gz_zero_run_fine_nowf g OK MW).
Qed.

 
Lemma mf_zapplyS58U : forall k l ps gh (d : DS), d_pc d <= d_fe d -> d_alloc_n d <= ZHooksS.gs_tick gh <= d_alloc_n d + k ->
  mf k d (ZLiftSFacts.zapplyS l ps gh d).
Proof.
  intros k l ps gh d H1 H2. destruct d; unfold ZLiftSFacts.zapplyS; constructor; cbn in *; try reflexivity; try lia;
    try (exists []; reflexivity).
Qed.

 
Lemma gz_hinv_closeok58U : GzCloseHinvP.GZ_HINV_CLOSEOK_at psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC.
Proof.
  apply GzCloseHinvP.gz_hinv_closeok_of.
  - intros m L p g H. exact (proj1 H).
  - intros m L p g H. destruct H as [H _]. exact H.
Qed.

Section SU58K3C.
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

  

  Lemma k3c_call58U : forall (F : actxSU) (d d3 : DS) (st : PState) (m m3 : mem) (c3 : vmc) (sv : list word)
      (lc : list byte) (slot : N) (e : handle DslZlibS.zobj) (g : GzStateS.gzst)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d3 st m3 c3 -> dinv d3 ->
    (slot < 16)%N -> e = nthN slot (d_h d3) h_empty -> h_p e = Some (ZO_gz g) -> h_n e = 2 ->
    length sv = 13%nat -> rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) ([CB 248 lc] ++ map C8 sv) ->
    presSU F (winArmSU F) m m3 -> mf 0 d d3 -> arm_room d -> frm0 fc -> ExitKitUS.exit_kitSU m3 ->
    implM psegsUS (SU_A58_k0.body58U (Some (slot, e)) 2%N d3) st
      (arm_postSU librep hp F 58 d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR (Z_to_bv 64 S58_RET_GZW) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 2) (Z_to_bv 64 (nthN slot (pws c3) 0)) x11 x12 x13 x14 x15
               x16 x17 (Z_to_bv 64 (nthN slot (pws c3) 0)) x19 (Z_to_bv 64 (h_n e)) x21 x22 x23 x24 x25 x26 x27 x28 x29
               x30 x31)
          FR (Z_to_bv 64 AddrUS.f_gzclose_w) fc None m3 (seg_rom psegsUS)).
  Proof using LR_BLKS LR_DROP_GZ LR_FRAME LR_FRAME_S LR_HP_NONE LR_HP_NZ LR_KINDS LR_VM LR_ZTINV GZCLOSE_W NFDS NOTE.
    intros F d d3 st m m3 c3 sv lc slot e g x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29
           x30 x31 FR fc AOK MC3 DI3 SL EE HPG HN2 LSV FRM3 PRA3 MF3 ROOM FC XK3.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    destruct (proj1 (MemInvSUc_NL librep hp F d3 st m3 c3) MC3) as (LA3 & LBL3 & NL3 & LR3).
    pose proof NL3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & BRK3 & AEF3 & SO3 & PAY3 & CFG3 & B13 & B23 & B33 & ERR3
                       & SOP3 & PRE3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZB3).
    lazymatch type of GZB3 with _ /\ _ => destruct GZB3 as [GZB3 ASTR3] | _ => idtac end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    assert (WFC3 : vmc_wf c3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3); unfold zlength in *; try lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.arena_head_range st _ m3 _ _ _ CH3 HP3
                      ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.VAT_lengths _ _ _ V3)). }
    assert (NDID : List.NoDup (map fst (d_blocks d3))) by exact (proj2 (di_ids _ DI3)).
    destruct (LR_KINDS m3 d3 (pws c3) LA3 LBL3 LR3) as (KE & KGZI & _).
    destruct (LR_BLKS m3 d3 (pws c3) LA3 LBL3 LR3) as (PERM3 & LREL3).
    assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
    pose proof (vw_h_len _ WF3) as HL3.
    assert (EIN : In e (d_h d3)) by (rewrite EE, nthN_nth; apply nth_In; lia).
     
    pose proof (LR_ZTINV m3 d3 (pws c3) LA3 LBL3 LR3) as ZI.
    destruct ZI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM). lazymatch type of GSM with _ /\ _ => destruct GSM as [GSM _] | _ => idtac end.
    assert (GR1 : GZ_R = 1) by reflexivity.
    destruct (GSM e g EIN HPG) as [[MR HR]|[MODEW HW]]; [exfalso; rewrite HN2, GR1 in HR; discriminate HR|].
     
    pose proof (KGZI slot g SL HPG3) as HINV.
    set (pv := nthN slot (pws c3) 0) in *.
    pose proof HINV as (RI & _ & _).
    destruct RI as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & (k0 & Kk & Ak & Sk) & _ & _ & _ & _ & _ & Hr & _).
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GERR & _).
    assert (K0L : In k0 LBL3) by exact (LibBlkMap.bmap_In _ _ _ _ Kk).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; right; apply in_or_app; right; exact K0L))
      as (KR1 & KR2 & KR3 & KR4 & KR5).
    assert (PVR : 0 < pv /\ pv mod 8 = 0) by (rewrite <- Ak; clear - KR1 KR2; Z.div_mod_to_equations; lia).
    assert (NDK3 : List.NoDup (map blk_id LBL3)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as N0. rewrite !map_app in N0.
      exact (SU_A58_k0.nodup_app_r58U _ _ (SU_A58_k0.nodup_app_r58U _ _ N0)). }
    assert (NDG : List.NoDup (GzStateS.gz_blks g)).
    { pose proof (Permutation_NoDup PERM3 NDID) as NDS.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in NDS.
      pose proof (GzInHeapS.nodup_flat_map_in _ _
                    (fun e0 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e0)) _ e EIN NDS) as H.
      cbv beta in H. rewrite HPG in H. exact H. }
    assert (OKG : GzCloseRunS.gzclose_ok g) by exact (gz_hinv_closeok58U m3 _ pv g HINV NDG).
     
    unfold SU_A58_k0.body58U. cbv beta iota. rewrite HPG. cbv beta iota zeta.
    unfold GzCloseArmS.gzc_call, GzCloseArmS.gzc_closes.
    change ((2 =? 0)%N) with false. change ((2 =? 1)%N) with false. change ((2 =? 2)%N) with true.
    rewrite (proj2 (Z.eqb_eq _ _) MODEW), (proj2 (Z.eqb_eq (h_n e) GZ_W) ltac:(rewrite HN2; reflexivity)).
    cbn [orb andb]. cbv beta iota.
    destruct (gzclose_w_run58U g OKG MODEW (ZHooksS.gs0 d3) eq_refl)
      as (ra0 & gh & MR & GS32 & GCFG & EVOK & GTK & NTK & RQ & PK & KEPT).
    assert (SPR : 0 <= ac_sp F - SU_DS_FRAME < 2^64) by (unfold SU_DS_FRAME, ARM_STACK_SU in *; clear - ARS ATR AB47 AL ALO AR; lia).
     
    pose proof (mf_alloc_n _ _ _ MF3) as MA. pose proof (mf_out_bytes _ _ _ MF3) as MO.
    pose proof (mf_pc _ _ _ MF3) as MP. pose proof (mf_fe _ _ _ MF3) as MFE.
    destruct ROOM as (RM1 & RM2 & RM3).
    assert (DA3 : d_alloc_n d3 = d_alloc_n d) by (clear - MA; lia).
    assert (DO3 : d_out_bytes d3 = d_out_bytes d) by (clear - MO; lia).
    assert (PC3 : d_pc d3 <= d_fe d3) by (clear - MP MFE; lia).
    assert (TKR : d_alloc_n d3 + GzCloseM.GZCLOSE_TICKS_S < 2^31)
      by (unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; clear - DA3 RM2; lia).
    assert (ZD : 0 <= GzCloseS.GZCLOSE_STACK_S) by (unfold GzCloseS.GZCLOSE_STACK_S; clear; lia).
    assert (DLO : ac_lo F + GzCloseS.GZCLOSE_STACK_S <= ac_sp F - SU_DS_FRAME)
      by (unfold GzCloseS.GZCLOSE_STACK_S, ARM_STACK_SU in *; clear - ARS; lia).
    assert (DHI : ac_sp F - SU_DS_FRAME <= GzArmCallSU.gzarm_spU F) by (unfold GzArmCallSU.gzarm_spU; apply Z.le_refl).
    assert (SP16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0) by (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia).
    assert (TRR : 0 <= GzCloseM.GZCLOSE_TICKS_S <= ARM_TICKS_MAX) by (unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX; clear; lia).
    assert (RA2 : bv_unsigned (Z_to_bv 64 S58_RET_GZW) mod 2 = 0) by (unfold S58_RET_GZW; vm_compute; reflexivity).
    pose proof (proj2 (proj2 XK3)) as LOCK.
    assert (PVB : 0 <= pv < 2^64) by (rewrite <- Ak; clear - KR1 KR3 KR4 AR; lia).
     
    eapply implMD_bind.
    { eapply ZliftSExitP.implMD_tallP.
      - eapply GZCLOSE_W with (LB := ac_lb F ++ LA3) (LBL := LBL3) (p := pv) (lo := ac_lo F) (B := ac_ab F).
        + apply unsigned_lit. exact PVB.
        + exact PVR.
        + exact MODEW.
        + unfold GzCloseS.gzclose_pre. split; [| split].
          * exact (GzArmCallSU.minv_gz_call_pre_roomU librep hp F d3 st m3 c3 LA3 LBL3 (ac_sp F - SU_DS_FRAME)
                     GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S _ fc AOK NL3 LR3 LR_BLKS DI3 TKR ZD DLO DHI SP16 TRR
                     RA2 FC LOCK).
          * exact HINV.
          * exact (GzInHeapS.gz_in_heap_slotS d3 [] LBL3 slot g HPG3 NDID PERM3 LREL3 NDK3).
      - exact (ZliftSExitP.zliftS_exit _ ZHooksD.G0 (fun hk => GzCloseM.gzclose_w_m hk g) d3 ra0 gh st MR). }
    intros r0 d4 st4 ms4 (POST & EA & (ps & PSL & D4E) & SO4).
    cbn [fst snd] in EA, D4E, SO4.
     
    pose proof (vw_alloc_n _ WF3) as WA. try unfold zu64 in WA.
    assert (GT4 : ZHooksS.gs_tick gh = d_alloc_n d4) by (rewrite D4E; reflexivity).
    assert (TK4 : d_alloc_n d4 = d_alloc_n d3 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh))).
    { rewrite <- GT4, GTK. change (ZHooksS.gs_tick (ZHooksS.gs0 d3)) with (d_alloc_n d3).
      apply SU_A58_k0.ticks_small58U; unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; clear - WA NTK DA3 RM2; lia. }
    assert (AB4 : 0 <= d_alloc_n d4 < 2^31)
      by (rewrite TK4; unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; clear - WA NTK DA3 RM2; lia).
    assert (D4B : d_blocks d4 = LibBlkMap.brems (GzStateS.gz_blks g) (d_blocks d3)).
    { rewrite D4E.
      change (d_blocks (ZLiftSFacts.zapplyS (rev (ZHooksS.gs_log gh)) ps gh d3))
        with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.rapply (rev (ZHooksS.gs_log gh)) ps (d_blocks d3)).
      apply (ZliftBremsS.rapply_brems_kept0_log (GzStateS.gz_blks g) (d_blocks d3) (d_alloc_n d3) (ZHooksS.gs_log gh) ps NDG).
      - intros b Hb. apply (Permutation_in _ (Permutation_sym PERM3)).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks. apply in_flat_map. exists e.
        split; [exact EIN| cbv beta; rewrite HPG; exact Hb].
      - exact NDID.
      - intros x Hx. apply in_map_iff in Hx. destruct Hx as (y & <- & Hy).
        exact (proj1 (Forall_forall _ _) (proj1 (di_ids _ DI3)) y Hy).
      - clear - WA. lia.
      - exact EVOK.
      - exact PSL.
      - unfold GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *. clear - WA NTK DA3 RM2. lia.
      - exact (proj1 KEPT). }
    assert (ZX : GzArmCallSU.zlift_exitU d3 d4) by (rewrite D4E; unfold GzArmCallSU.zlift_exitU; reflexivity).
     
    unfold GzCloseS.gzclose_post_s in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m4 & LBL4
                      & EMS & GCP & KEEP4).
    assert (XG : forall a, (GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap d3 LBL3) pv g a
                            \/ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap d3 LBL3) [GzStateS.gz_self g] a) ->
                 exists b k, In b (GzStateS.gz_blks g) /\ LibBlkMap.bmap (d_blocks d3) LBL3 b = Some k
                             /\ blk_addr k <= a < blk_addr k + blk_size k).
    { assert (SI : In (GzStateS.gz_self g) (GzStateS.gz_blks g)) by (unfold GzStateS.gz_blks; cbn [app]; left; reflexivity).
      intros a [[Ha|(b & k1 & Hb & Hne & Hk & Hr)]|(b & k1 & Hb & Hk & Hr)].
      - exists (GzStateS.gz_self g), k0. split; [exact SI|]. split; [exact Kk|]. clear - Ha Ak Sk. lia.
      - exists b, k1. split; [exact Hb|]. split; [exact Hk| exact Hr].
      - exists b, k1. split; [destruct Hb as [<-|[]]; exact SI|]. split; [exact Hk| exact Hr]. }
    assert (XIN : forall a, (GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap d3 LBL3) pv g a
                             \/ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap d3 LBL3) [GzStateS.gz_self g] a) ->
                  in_block LBL3 a).
    { intros a Ha. destruct (XG a Ha) as (b & k1 & _ & Hk & Hr).
      exists k1. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
    destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d3 d4 st st4 m3 m4 c3 LA3 LBL3 LBL4 _ (ac_sp F - SU_DS_FRAME) fc'
                AOK ltac:(unfold GzArmCallSU.gzarm_spU, SU_DS_FRAME, ARM_STACK_SU in *; clear - ARS; lia) NL3 GCP XIN ZX AB4 SO4)
      as (NL4 & PR34 & AG34 & FC4 & NDB4 & IDS4).
    destruct GCP as ((MEMIp & STKp & AUXp & HPp & LBRp & RPp & SYSCp & ERRp & SCHEDp & KLp) & XPp & NDp & IDSp).
    rewrite (unsigned_lit (ac_sp F - SU_DS_FRAME)) in RPp by exact SPR.
    assert (NDK4 : List.NoDup (map blk_id LBL4)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPp) as N0. rewrite map_app in N0.
      exact (SU_A58_k0.nodup_app_r58U _ _ N0). }
    assert (LBL4E : LBL4 = LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d3) LBL3).
    { apply SU_A58_k0.lbl_after_close58U; [exact LREL3| exact NDID| exact NDK3| rewrite <- D4B; exact LBRp| exact NDK4|].
      intros kq Hkq. destruct (KEEP4 kq Hkq) as [Hq|(bq & Hbq & Hmq)];
        [left; exact Hq| right; exists bq; split; [exact Hbq| exact Hmq]]. }
    assert (RR : -2^31 <= r0 < 2^31).
    { pose proof (proj2 KEPT GERR) as X. unfold GzStateS.gz_s32 in X. rewrite EA. clear - X. lia. }
    assert (CSZ : Z.of_nat (cells_size ([CB 248 lc] ++ map C8 sv)) = 352).
    { pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV. rewrite LSV in CSV. cbn [cells_size app csize].
      clear - CSV. lia. }
    assert (FRM4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) ([CB 248 lc] ++ map C8 sv)).
    { eapply DrvAgree.rw_cells_magree; [exact AG34| exact FRM3|]. intros a Ha. cbv beta. clear - Ha. lia. }
    assert (MF34 : mf 15 d3 d4).
    { rewrite D4E. apply mf_zapplyS58U; [exact PC3|]. rewrite GT4, TK4.
      unfold GzCloseM.GZCLOSE_TICKS_S in NTK. clear - NTK. lia. }
    assert (PC4 : d_pc d4 <= d_fe d4) by (rewrite D4E; exact PC3).
    assert (OB4 : d_out_bytes d4 = d_out_bytes d) by (rewrite D4E; exact DO3).
    subst ms4.
    rewrite (ret_pc_even S58_RET_GZW) by (unfold S58_RET_GZW; cbn; lia).
     
    cbv beta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (ss58_rw _ (Z_to_bv 64 r0) (h_n e)); [rewrite HN2; clear; lia| intros _| intros NE; exfalso; exact (NE HN2)].
    eapply (SU_A58_k0.forget58U librep hp LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ F d3 d4 st st4 m3 m4 c3
              LA3 LBL3 LBL4 slot g
              (fun a => GzStateP.gzfp (GzCloseS.gzc_L LibBlkMap.bmap d3 LBL3) pv g a
                        \/ GzStateP.gz_blks_fp (GzCloseS.gzc_L LibBlkMap.bmap d3 LBL3) [GzStateS.gz_self g] a));
      [exact AOK| exact WFC3| exact LR3| exact HP3| exact NDID| exact SL| exact HPG3| exact NL4| exact ZX| exact D4B
      | (assert (GE4 : ZHooksS.gs_errno gh = DslZlibS.zt_errno (d_t d4)) by (rewrite D4E; reflexivity); rewrite <- GE4; refine (GzWrErrno.gzclose_w_m_errno ZHooksD.G0 g (ZHooksS.gs0 d3) ra0 gh _ MR); destruct (LR_ZTINV _ _ _ _ _ LR3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER3); exact ER3)
      | exact LBL4E| exact RPp| exact XG|].
    intros m5 y5 y6 y10 y13 y14 y15 y16 y17 MC5 MU5 WM5 PR45.
    apply evt_done.
     
    assert (FRM5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) ([CB 248 lc] ++ map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [exact FRM4| exact MU5| exact WM5|].
      rewrite CSZ. cbn [disjoint_from]. unfold VH_OFF, SU_V_OFF, SU_DS_FRAME. split; [clear - SL; lia| exact I]. }
    assert (PR5 : presSU F (winArmSU F) m m5)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA3| exact PR34]| exact PR45]).
    assert (MF5 : mf (0 + 15 + 0) d (sd_h d4 (forget_slot slot (d_h d4))))
      by exact (mf_trans (0 + 15) 0 d d4 _ (mf_trans 0 15 d d3 d4 MF3 MF34 ltac:(clear; lia) ltac:(clear; lia))
                  (SU_A58_k0.mf_sd_h58U d4 _ PC4) ltac:(clear; lia) ltac:(clear; lia)).
    assert (OB5 : d_out_bytes (sd_h d4 (forget_slot slot (d_h d4))) + 239 < 2^63).
    { change (d_out_bytes d4 + 239 < 2^63). rewrite OB4. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - RM3. lia. }
    eapply (SU_A58_k0.tail58U librep hp LR_FRAME LR_FRAME_S LR_VM NFDS NOTE F d (sd_h d4 (forget_slot slot (d_h d4))) m sv st4
              m5 (set_h c3 (HclearListS.hclear_list (mv_h c3) (N.to_nat slot))) lc 2%N r0 1 (0 + 15 + 0));
      [exact AOK| exact MC5| exact LSV| exact FRM5| exact PR5| exact MF5| clear; lia
      | unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia| exact OB5| exact FC4| clear; lia| exact RR| clear; lia].
  Qed.

   
  Lemma core58U_K3C : forall (F : actxSU) (d : DS), SU_A58_case.case58U_k3c d -> arm58U_body F d.
  Proof using LR_BLKS LR_DROP_GZ LR_FRAME LR_FRAME_S LR_HP_NONE LR_HP_NZ LR_KINDS LR_VM LR_ZTINV Z58S GZCLOSE_W NFDS NOTE.
    intros F d CASE. unfold SU_A58_k0.arm58U_body.
    intros st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    unfold SU_A58_case.case58U_k3c in CASE. destruct CASE as [CV CH].
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (IMGH : AddrUS.img_hi <= ac_lo F) by (clear - ALO AR; lia).
    assert (IMG2 : AddrUS.img_hi <= ac_lo F) by exact IMGH.
    pose proof ROOM as (RM1 & _ & _).
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((58 =? 27)%N) with false. change ((28 <=? 58)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    lazymatch type of FSZ with _ -> _ /\ _ => rename FSZ into FSZab; pose proof (fun HL => proj1 (FSZab HL)) as FSZ | _ => idtac end. rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(clear; lia))).
    rewrite Z58S. unfold GzCloseArmS.op_gz_close.
    rewrite SU_A58_k0.S58_ENTRY_arm.
    pose proof MC as (LA & LBL & V & REL & WF & CH0 & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    pose proof (vw_cur _ WF) as CUR.
     
    destruct (SU_A36_proof.locals_C8_36 psegsUS m _ loc LOC) as (lx & ly & w8 & Llx & Lly & SPL).
    assert (CW : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + 128) [C8 w8])
      by (pose proof (GzqRepCellsP.rw_cells_slice psegsUS m _ _ 1 1 SPL) as X; cbn in X; exact X).
    assert (L1 : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m _ _ 0 1 SPL) as X. cbn in X. try rewrite Z.add_0_r in X. exact X. }
    assert (L3 : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + 136) [CB 112 ly])
      by (pose proof (GzqRepCellsP.rw_cells_slice psegsUS m _ _ 2 1 SPL) as X; cbn in X; exact X).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. unfold wz.
    eapply (ss58_s0 _ (ac_sp F - SU_DS_FRAME) w8 m FR fc); [exact MEMI| exact CW|].
    intros m1 CZ MU1 WM1 MI1. apply evt_done.
    assert (STK1 : stk psegsUS m1 (ac_lo F) (ac_sp F))
      by (eapply SU_A36_proof.stk_wmono36; [exact ST| exact WM1| exact IMGH| unfold SU_TR_FRAME in *; clear - ATR AB47; lia]).
    assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V| exact MU1| exact WM1|].
      rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME; clear; lia. }
    assert (MC1 : MemInvSUc librep hp F d st m1 c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m1 _ c c);
        first [ exact AOK | exact MC | exact MU1 | exact WM1 | exact MI1 | exact STK1 | exact V1 | exact REL | exact WF
              | reflexivity
              | apply Z.le_refl
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *;
                 clear - ARS; lia)
              | (match goal with |- ?G => idtac "MC1_LEFT" G end; fail 1) ]. }
    eapply implMD_bind.
    { eapply (SU_A58_k0.hget58U librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d st m1 c (Z_to_bv 64 0));
        [exact AOK| exact MC1| exact CZ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & FW & MC2 & PVR & RES & MU2 & WM2).
    cbn [fst snd] in ED, FW, MC2, PVR, RES. subst d2.
    set (pcn := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    set (c2 := set_pc c pcn) in *.
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    assert (CELL2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + 128)
                      [C8 (Z_to_bv 64 (match w with Some (_, e) => h_n e | None => 0 end))]).
    { destruct w as [[slot e]|]; [destruct RES as (_ & _ & _ & _ & _ & _ & X); exact X| exact RES]. }
    assert (HNR : 0 <= match w with Some (_, e) => h_n e | None => 0 end < 2^64).
    { destruct w as [[slot e]|]; [destruct RES as (_ & _ & _ & _ & _ & X & _); exact X| clear; lia]. }
    rewrite (ret_pc_even S58_RET_HGET) by (unfold S58_RET_HGET; cbn; lia).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss58_s1. apply evt_done.
    eapply (SU_A37_proof.choice_stepSU librep hp LR_FRAME LR_VM 3%N _ F (sd_pc d pcn) st m2 c2 _ (ac_sp F - SU_DS_FRAME));
      [exact AOK| exact MC2|].
    intros m3 z11 z12 z13 MC3 MU3 WM3 PR3 B1R MF3. cbv beta.
    rewrite (ret_pc_even S58_RET_U8) by (unfold S58_RET_U8; cbn; lia).
    change ((3 =? 0)%N) with false. cbv iota.
    set (d3 := SU_A37_proof.chd_m (sd_pc d pcn)) in *.
    set (c3 := set_pc c2 (u8_pc c2)) in *.
     
    set (W2 := [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24);
                (ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 128 + 8);
                (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)]) in *.
    assert (MU13 : munch W2 m m3).
    { eapply munch_trans; [eapply munch_trans; [| exact MU2]|].
      - apply (munch_weaken [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 136)]); [| exact MU1].
        unfold sub_fp, W2. cbn [outside]. intros x (H1 & H2 & H3 & _). split; [| exact I].
        intros Hc. apply H2. clear - Hc. lia.
      - apply (munch_weaken [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)]); [| exact MU3].
        unfold sub_fp, W2. cbn [outside]. intros x (H1 & H2 & H3 & _). split; [exact H1| exact I]. }
    assert (WM13 : wmono psegsUS m m3) by (eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]]).
    assert (L1' : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
    { eapply (rw_cells_transport psegsUS); [exact L1| exact MU13| exact WM13|].
      unfold W2. cbn [disjoint_from cells_size csize]. unfold SU_V_OFF, SU_DS_FRAME. clear. lia. }
    assert (L3' : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + 136) [CB 112 ly]).
    { eapply (rw_cells_transport psegsUS); [exact L3| exact MU13| exact WM13|].
      unfold W2. cbn [disjoint_from cells_size csize]. unfold SU_V_OFF, SU_DS_FRAME. clear. lia. }
    assert (CELL3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + 128)
                      [C8 (Z_to_bv 64 (match w with Some (_, e) => h_n e | None => 0 end))]).
    { eapply (rw_cells_transport psegsUS); [exact CELL2| exact MU3| exact WM3|].
      cbn [disjoint_from cells_size csize]. unfold SU_V_OFF, SU_DS_FRAME. clear. lia. }
    assert (SV3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (SU_A37_proof.cells_size_map_C8L sv) as CSV. rewrite LSV in CSV.
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU13| exact WM13|].
      rewrite CSV. unfold W2. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF. clear. lia. }
    set (lc3 := cells_bytes [CB 128 lx; C8 (Z_to_bv 64 (match w with Some (_, e) => h_n e | None => 0 end)); CB 112 ly]).
    assert (LOC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 lc3]).
    { assert (M23 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + 128)
                      ([C8 (Z_to_bv 64 (match w with Some (_, e) => h_n e | None => 0 end))] ++ [CB 112 ly])).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m3 _ _ _)). split; [exact CELL3|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 136) by (cbn; clear; lia) end.
        exact L3'. }
      assert (M123 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME)
                       ([CB 128 lx] ++ ([C8 (Z_to_bv 64 (match w with Some (_, e) => h_n e | None => 0 end))]
                                        ++ [CB 112 ly]))).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m3 _ _ _)). split; [exact L1'|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; clear; lia) end.
        exact M23. }
      pose proof (rw_cells_merge psegsUS m3 (ac_sp F - SU_DS_FRAME) []
                    [CB 128 lx; C8 (Z_to_bv 64 (match w with Some (_, e) => h_n e | None => 0 end)); CB 112 ly] [] M123) as MG.
      exact MG. }
    assert (FRM3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) ([CB 248 lc3] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsUS m3 _ _ _)). split; [exact LOC3|].
      match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF)
                                                by (cbn; unfold SU_DS_SAVES_OFF; clear; lia) end.
      exact SV3. }
    assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_lo F).
    { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). clear - R4 Hr ALO. lia. }
    assert (GT : GLOBALS_TOP <= ac_lo F) by (clear - ALO AL AR; unfold GLOBALS_TOP; lia).
    assert (PRA3 : presSU F (winArmSU F) m m3).
    { eapply SU_A36_proof.presSU_of_munch36; [exact KB| exact GT| unfold ARM_STACK_SU in *; clear - ARS; lia| exact MU13
                                              | exact WM13|].
      unfold W2. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros q Hq;
        unfold winArmSU, winVSU, winDSU, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; clear - Hq ARS; lia. }
    assert (PCN : d_op_off d <= pcn <= d_fe d /\ d_pc d <= pcn)
      by (unfold pcn; destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [Hl|Hl]; clear - CUR RM1 Hl; lia).
    assert (MF13 : mf 0 d d3)
      by exact (mf_trans 0 0 d (sd_pc d pcn) d3 (SU_A37_proof.mf_sd_pc d pcn ltac:(clear - PCN; lia)) MF3
                  ltac:(clear; lia) ltac:(clear; lia)).
    assert (DI3 : dinv d3)
      by exact (SU_A58_k0.dinv_chd58U _ (SU_A36_proof.dinv_sd_pc36 d pcn DI ltac:(clear - PCN; lia))).
    assert (XK3 : ExitKitUS.exit_kitSU m3).
    { apply (SU_A58_k0.xk_munch58U (ac_sp F - SU_DS_FRAME - 32) W2 m m3); [| exact MU13| exact WM13| | exact XK].
      - unfold SU_DS_FRAME, ARM_STACK_SU in *. clear - IMG2 ARS. lia.
      - unfold W2. repeat constructor; cbn [fst]; unfold SU_V_OFF, SU_DS_FRAME; clear; lia. }
    pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CBK3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13
                       & IB23 & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & G233).
    lazymatch type of G233 with _ /\ _ => destruct G233 as [G233 ASTR3] | _ => idtac end.
    assert (B1E : SU_A37_proof.chb_m (sd_pc d pcn) = SU_A58_case.b1_58U d).
    { unfold SU_A37_proof.chb_m, SU_A58_case.b1_58U. rewrite SU_A58_k0.d1E58U. reflexivity. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    destruct w as [[slot e]|].
    -  
      destruct RES as (SL & EE & P0 & HPA & (g & HPG) & HNR' & _).
      cbv beta iota in CELL3, HNR.
      assert (HNE : SU_A58_case.hn58U d = h_n e).
      { unfold SU_A58_case.hn58U. clear - FW. revert FW.
        destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N (SU_A58_case.b0_58U d) mod 16)%N K_GZ
                    (d_h (SU_A58_case.d1_58U d))) as [s|]; intros FW; [| discriminate FW].
        injection FW as -> ->. reflexivity. }
      rewrite HNE in CH.
      eapply (ss58_s2 _ (ac_sp F - SU_DS_FRAME) pv (SU_A37_proof.chb_m (sd_pc d pcn)) (h_n e) m3);
        [exact PVR| exact B1R| exact HNR| exact MEMI3| exact CELL3| | | | |].
      + intros PZ. exfalso. unfold pv in PZ. cbv beta iota in PZ. clear - PZ P0. lia.
      + intros _ V0. exfalso. rewrite B1E in V0. clear - V0 CV. lia.
      + intros _ VV1. exfalso. rewrite B1E in VV1. clear - VV1 CV. lia.
      + intros _ VV1. exfalso. rewrite B1E in VV1. clear - VV1 CV. lia.
      + intros _ V2 u11 u12. apply evt_done.
        assert (VK : (Z.to_N (SU_A37_proof.chb_m (sd_pc d pcn)) mod 3)%N = 2%N).
        { apply N2Z.inj. rewrite N2Z.inj_mod by (clear; lia). rewrite Z2N.id by (clear - B1R; lia).
          change (Z.of_N 3) with 3. change (Z.of_N 2) with 2. exact V2. }
        rewrite VK.
        assert (EE3 : e = nthN slot (d_h d3) h_empty)
          by (rewrite EE; unfold d3; rewrite (proj1 (proj2 (SU_A37_proof.chd_fields _))); reflexivity).
        eapply (k3c_call58U F d d3 st m m3 c3 sv lc3 slot e g);
          [exact AOK| exact MC3| exact DI3| exact SL| exact EE3| exact HPG| exact CH| exact LSV| exact FRM3| exact PRA3
          | exact MF13| exact ROOM| exact FRM| exact XK3].
    -  
      cbv beta iota in CELL3, HNR.
      eapply (ss58_s2 _ (ac_sp F - SU_DS_FRAME) pv (SU_A37_proof.chb_m (sd_pc d pcn)) 0 m3);
        [exact PVR| exact B1R| clear; lia| exact MEMI3| exact CELL3| | | | |].
      + intros _. apply evt_done. cbv beta iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; clear; lia|].
        split; [exists c3; exact MC3|]. split; [exact SV3|]. split; [exact LOC3|].
        split; [exact PRA3| exact (mf_arm_frame 0 d d3 MF13 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia))].
      + intros PNZ. exfalso. apply PNZ. reflexivity.
      + intros PNZ. exfalso. apply PNZ. reflexivity.
      + intros PNZ. exfalso. apply PNZ. reflexivity.
      + intros PNZ. exfalso. apply PNZ. reflexivity.
  Qed.

End SU58K3C.
