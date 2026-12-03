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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface AllocationControlWalk.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V4_SUB14_walk S_V4_SUB14_proof S_V7_SUB7_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_V3_SUB1_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section SegV1S.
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

   
   
   
  Lemma V_digest_proofS : V_check_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 1.
  Proof using LR_FRAME LR_VM TW note_sitePS.
    unfold V_check_stmtS. intros F K d st m s sv x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX).
    pose proof (minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_digest _ WF) as RDG. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    assert (PB : u8ro psegsS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (PLO : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; unfold zlength in *; lia).
    unfold lregsS, slregs, KLink.wz, S_V_OFF, S_TR_FRAME in *.
    assert (OPRE : opnd_pre (ac_sp F + 480) c (to_bytes (d_prog d))).
    { unfold opnd_pre, VSIZE. rewrite to_bytes_length, E1, E2, E3, E5. unfold zlength in *. split; [exact WFC| repeat split; lia]. }
     
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconstS K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd]. unfold DSL_VOP_DIGEST. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (S_V_ENTRY 1) with S_V_DIGEST.
    replace (Z_to_bv 64 (d_fe d)) with (Z_to_bv 64 (mv_frame_end c) : word) by (rewrite E5; reflexivity).
    replace (Z_to_bv 64 (d_pc d)) with (Z_to_bv 64 (mv_pc c) : word) by (rewrite E3; reflexivity).
    eapply (tr_S1 _ (ac_sp F) (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| unfold S_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact PB| exact OPRE| exact PLO| exact ST| |].
    -  
      intros LT. rewrite E5, E3 in LT.
      replace (8 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_digest_short _ [] S_FMT_DIGEST_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_sideS line_expect_digest_short .. | exact OB | exact FRM ]. }
      close_midS (addr! (AddrPS.f_target_run + 0x6a4)) ED3.
      eapply tr_F_stubS. apply evt_done.
      split; [| rewrite ED3; apply dconstS_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. cbn [fst snd]. rewrite ED3, vnote_d_n_failS. lia.
    -  
      intros m' GE. rewrite E5, E3 in GE. cbv zeta. rewrite E5, E3. intros V' PB' MU' WM' MI' ST'.
      replace (8 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      set (uf := u64_fun (d_fe d) (to_bytes (d_prog d)) (d_pc d)) in *.
      pose proof (u64_bounds (d_fe d) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as [WR WP]. fold uf in WR, WP.
      eapply (implMD_bind_eval _ _ d (fst uf) (sd_pc d (snd uf)) st).
      { rewrite dsl_u64_eval, (u64D_fun d (vw_prog _ WF)) by lia. subst uf. reflexivity. }
      apply implM_getD. cbv beta.
      destruct (ADV F K d st m m' s sv c (snd uf) _ SP SPR DC MC ltac:(lia) ltac:(unfold S_V_OFF; exact V') MU' WM'
                  ltac:(unfold wbelow, S_V_OFF; repeat constructor; cbn; lia) ltac:(unfold S_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (snd uf)) + 239 < 2^63) by (dvcbn; lia).
      assert (DG2 : d_digest (sd_pc d (snd uf)) = mv_digest c) by (dvcbn; symmetry; exact E24).
      rewrite DG2.
      set (ok := fst uf =? mv_digest c).
      pose proof (hex16_length (fst uf)) as LN1. pose proof (hex16_length (mv_digest c)) as LN2.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      rewrite <- E24 in RDG.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (snd uf)) st m' s sv FMT_expect_digest _ [PA_lu (fst uf); PA_lu (mv_digest c); PA_s (pass_fail ok)] S_FMT_DIGEST []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite (unsigned_lit (fst uf)) by lia; rewrite (unsigned_lit (mv_digest c)) by lia;
            split; [lia| split; [lia| split; [unfold pf_strS; destruct ok; vm_compute; reflexivity| exact I]]]
          | unfold pass_fail; apply line_expect_digest; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LN1, LN2, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, S_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midS (addr! (AddrPS.f_target_run + 0xa94)) ED3.
      eapply (tr_ret_allocS _ (ac_sp F) (fst uf) (mv_digest c)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconstS_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presS_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failS. dvcbn. lia.
  Qed.
End SegV1S.
