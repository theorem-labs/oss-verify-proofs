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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V3_SUB1_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Ltac close_midWG ra ED3 :=
  cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
  destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
  cbn [snd] in *; rewrite (ret_pc_even ra) by (unfold SU_R_SHORT, SU_R_WG, SU_FAIL_TAIL; cbn; lia); apply implMD_ret.

Section SegV1SU.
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

   
   
   
  Lemma V_digest_proofSU : V_check_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 1.
  Proof using LR_FRAME LR_VM TW note_sitePSU.
    unfold V_check_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_digest _ WF) as RDG. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof (rd_ok_entrySU hp F d m c S4 S5 S6 S3 B1 B5 B6 B3 B2 ltac:(unfold SU_V_OFF in V; exact V) REL WF WFC MEMI PAY ST) as RD.
    unfold lregsSU, slregsSU, KLink.wz, SU_V_OFF, SU_TR_FRAME in *.
     
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv rep m r st' ms' /\ dconstSU K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (FIN F K s sv rep m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd]. unfold DSL_VOP_DIGEST. cbn [Z.eqb Pos.eqb].
    apply implM_prefix'. change (SU_V_ENTRY 1) with SU_V_DIGEST.
    set (want := u32_at4SU (to_bytes (d_prog d)) (mv_pc c) + 4294967296 * u32_at4SU (to_bytes (d_prog d)) (mv_pc c + 4)).
    pose proof (u32_at4SU_range (to_bytes (d_prog d)) (mv_pc c)) as WR1. pose proof (u32_at4SU_range (to_bytes (d_prog d)) (mv_pc c + 4)) as WR2.
    assert (WR : 0 <= want < 2^64) by (subst want; lia).
    eapply (tr_S1SU _ (ac_sp F) rep (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| unfold SU_TR_FRAME; lia| rewrite E1, E2; unfold zlength in *; lia| exact RD| |]; fold want.
    -  
      intros LT. rewrite E5, E3 in LT.
      replace (8 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_digest_short _ [] SU_FMT_DIGEST_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC | note_sideSU line_expect_digest_short .. | exact OB | exact FRM ]. }
      close_midWG SU_R_SHORT ED3.
      eapply tr_F_stubSU. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. lia.
    -  
      intros m' GE RD' MU' WM'. rewrite E5, E3 in GE.
      replace (8 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d want (sd_pc d (d_pc d + 8)) st).
      { rewrite dsl_u64_evalU, (u64DU_in d (vw_prog _ WF)) by lia. subst want. rewrite E3. reflexivity. }
      apply implMD_getD. cbv beta.
      destruct RD' as (V' & _ & MI' & _ & _ & ST').
      destruct (ADV F K d st m m' s sv c (d_pc d + 8) _ SP SPR DC MC ltac:(lia) ltac:(unfold SU_V_OFF; rewrite <- E3; exact V') MU' WM'
                  ltac:(unfold wbelow, rdWSU, SU_V_OFF; repeat constructor; cbn; lia) ltac:(unfold rdWSU, SU_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 8)) + 239 < 2^63) by (dvcbn; lia).
      assert (DG2 : d_digest (sd_pc d (d_pc d + 8)) = mv_digest c) by (dvcbn; symmetry; exact E24).
      rewrite DG2.
      set (ok := want =? mv_digest c).
      pose proof (hex16_lengthU want) as LN1. pose proof (hex16_lengthU (mv_digest c)) as LN2.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      rewrite <- E24 in RDG.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 8)) st m' s sv FMT_expect_digest _ [PA_lu want; PA_lu (mv_digest c); PA_s (pass_fail ok)] SU_FMT_DIGEST []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; rewrite (unsigned_lit want) by lia; rewrite (unsigned_lit (mv_digest c)) by lia;
            split; [lia| split; [lia| split; [unfold pf_strSU; destruct ok; vm_compute; reflexivity| exact I]]]
          | unfold pass_fail; apply line_expect_digest; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LN1, LN2, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, SU_BAND_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_midWG SU_R_WG ED3.
      eapply (tr_ret_wgSU _ (ac_sp F) rep want (mv_digest c)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconstSU_vnote_d; exact DC2].
      do 22 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presSU_trans; [exact PR2| eassumption]|].
      cbn [fst snd]. rewrite ED3, vnote_d_n_failSU. dvcbn. lia.
  Qed.
End SegV1SU.
