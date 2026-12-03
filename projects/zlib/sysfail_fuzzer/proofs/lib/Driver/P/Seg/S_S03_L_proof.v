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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DriverD DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_Vchk_lib.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import H_frame_hdr2 S_S03_L_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S03_L.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma hbyte_fetchZS : forall prog p, Forall (fun b => 0 <= b < 256) prog -> 0 <= p ->
  hbyte (zlength prog) (to_bytes prog) p = fetchZ prog p.
Proof.
  intros prog p FB Hp. unfold hbyte, fetchZ. destruct (Z.ltb_spec p (zlength prog)); [| reflexivity].
  rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

Lemma fetchZ_sndS : forall prog p, p <= snd (fetchZ prog p) <= Z.max p (zlength prog).
Proof. intros prog p. unfold fetchZ. destruct (Z.ltb_spec p (zlength prog)); cbn; lia. Qed.

Lemma frame_hdr_fun_hdrZS : forall prog pc, Forall (fun b => 0 <= b < 256) prog -> 0 <= pc ->
  frame_hdr_fun (zlength prog) (to_bytes prog) pc = hdrZ prog pc.
Proof.
  intros prog pc FB Hpc. unfold frame_hdr_fun, hdrZ.
  rewrite (hbyte_fetchZS prog pc) by assumption. pose proof (fetchZ_sndS prog pc) as R1. destruct (fetchZ prog pc) as [raw p1]. cbn in R1.
  rewrite (hbyte_fetchZS prog p1) by (try assumption; lia). pose proof (fetchZ_sndS prog p1) as R2. destruct (fetchZ prog p1) as [lenb p2]. cbn in R2.
  destruct (lenb =? 255).
  - rewrite (hbyte_fetchZS prog p2) by (try assumption; lia). pose proof (fetchZ_sndS prog p2) as R3. destruct (fetchZ prog p2) as [lo p3]. cbn in R3.
    rewrite (hbyte_fetchZS prog p3) by (try assumption; lia). destruct (fetchZ prog p3) as [hi p4]. reflexivity.
  - reflexivity.
Qed.

Section S03LPfS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Hypothesis LRF : LR_FRAME_lawS librep.
  Hypothesis LRV : LR_VM_lawS librep.
  #[local] Abbreviation MINV := (MemInvS librep hp).

   
  Lemma l0_preS : forall F K (d : DS) st m c LA LBL,
    spctx_okS F K -> dconstS K d ->
    VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegsS m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegsS m (mv_prog c) (to_bytes (d_prog d)) /\ hdr_pre (ac_sp F + 480) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c.
  Proof using.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (S_Vchk_lib.minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP)
      as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as BUD.
    unfold S_V_OFF, S_TR_FRAME in *. split; [| split; [| split]].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold hdr_pre. rewrite E1, E2, E3. unfold VSIZE, zlength in *. rewrite to_bytes_length.
      split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia| lia].
    - rewrite E1, E2. unfold zlength in *. lia.
    - rewrite E10, E11. lia.
  Qed.

  Lemma frag_L0x_proofS : frag_L0x_stmtS librep hp.
  Proof using.
    unfold frag_L0x_stmtS.
    intros F K d st m s sv x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc SP MI DC EXH.
    destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SC & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX).
    pose proof (S_Vchk_lib.minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP)
      as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_preS F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    unfold lregsS, wz, S_V_OFF in *.
    eapply (tr_LHS _ (ac_sp F) c (to_bytes (d_prog d)) m FR fc);
      [lia| unfold S_TR_FRAME in *; lia| exact V| exact PB| exact MEMI| exact PRE| exact BUD| | |].
    - intros _. apply evt_done. rewrite E10, E11. reflexivity.
    - intros m' y12 y13 y14 y15 y16 y17 BLT. exfalso. rewrite E10, E11 in BLT. lia.
    - intros m' y12 y13 y14 y15 y16 y17 BLT. exfalso. rewrite E10, E11 in BLT. lia.
  Qed.

  Lemma frag_L0_proofS : frag_L0_stmtS librep hp.
  Proof using LRF LRV.
    unfold frag_L0_stmtS.
    intros F K d st m s sv x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc SP MI SPR DC LIVE VR.
    destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SC & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX).
    pose proof (S_Vchk_lib.minv_machineS hp F K d st m c LA LBL SP DC V REL WF CH HP)
      as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_preS F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. pose proof SP as (_ & _ & _ & _ & _ & FB1 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as VB.
    unfold loop_live in LIVE. apply andb_prop in LIVE. destruct LIVE as [L1 L2]. apply Z.ltb_lt in L1. apply Z.ltb_lt in L2.
    pose proof (frame_hdr_fun_hdrZS (d_prog d) (d_pc d) ltac:(rewrite DP; exact FB1) ltac:(lia)) as HF.
    unfold l0_d, hdr_d.
    destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    pose proof (frame_hdr_fun_bounds (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as HB.
    unfold hdr_raw, hdr_pc, hdr_fe in HB. rewrite HF in HB. destruct HB as (HB1 & HB2 & HB3).
    assert (HFV : frame_hdr_fun (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = (raw, pc', fe')) by (rewrite E2, E3, HF; first [reflexivity| exact EH]).
    unfold lregsS, wz, S_V_OFF in *.
     
    assert (COMMON : forall m', VAT psegsS m' (ac_sp F + 480) (l0_vmcS c (to_bytes (d_prog d))) ->
               munch (lh_fpS (ac_sp F)) m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
               MINV F (sd_budget (sd_nbits (sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe') 0)
                                 (d_budget (sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe') + 1)) st m'
               /\ sprivS F s sv m' /\ presS F (winSpS F) m m').
    { intros m' V' MU WM MI'.
      pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
      unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
      assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| unfold lh_fpS; cbn; lia]).
      assert (WB : wbelow (lh_fpS (ac_sp F)) (ac_lo F) (ac_sp F + 480 + 648)) by (unfold lh_fpS, wbelow; repeat constructor; cbn; lia).
      assert (WBF : wbelow (lh_fpS (ac_sp F)) (ac_lo F) (ac_sp F + 1232)) by (unfold lh_fpS, wbelow; repeat constructor; cbn; lia).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F)
                       (sd_budget (sd_nbits (sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe') 0)
                                  (d_budget (sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe') + 1))
                       (l0_vmcS c (to_bytes (d_prog d)))).
      { pose proof REL as RL. unfold l0_vmcS, hdr_post_vmc, hdr_pc, hdr_fe. rewrite HFV.
        unfold vm_rel, set_hdr in RL |- *. dvcbn_in RL. dvcbn.
        repeat match type of RL with _ /\ _ => destruct RL as [? RL] end.
        repeat split; try assumption; try reflexivity; try congruence. }
      assert (WF2 : vm_wf (sd_budget (sd_nbits (sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe') 0)
                                     (d_budget (sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe') + 1)))
        by (destruct WF; constructor; dvcbn; try assumption; lia).
      split; [| split].
      - exists (l0_vmcS c (to_bytes (d_prog d))).
        eapply (minvc_step librep hp LRF LRV F d _ st m m' (lh_fpS (ac_sp F)) c (l0_vmcS c (to_bytes (d_prog d))));
          try first [exact AOK| exact MC| exact MU| exact WM| exact WB| exact MI'| exact ST'| exact V'| exact REL2| exact WF2];
          dvcbn; first [reflexivity | apply Z.le_refl | lia].
      - eapply sprivS_frame;
          [exact SPR| exact MU| exact WM| unfold lh_fpS, disjoint_from, S_V_OFF; repeat (first [apply Forall_nil| apply Forall_cons]); cbn; lia|].
        eapply wbelow_disjoint; [exact WB| unfold S_SAVES_OFF, S_TR_FRAME; lia].
      - eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| exact WBF]. }
    eapply (tr_LHS _ (ac_sp F) c (to_bytes (d_prog d)) m FR fc);
      [lia| unfold S_TR_FRAME in *; lia| exact V| exact PB| exact MEMI| exact PRE| exact BUD| | |].
    - intros EXH. exfalso. rewrite E10, E11 in EXH. lia.
    - intros m' y12 y13 y14 y15 y16 y17 BLT E255 V' PB' MU WM MI'.
      unfold hdr_raw in E255. rewrite HFV in E255. cbn in E255. subst raw.
      destruct (COMMON m' V' MU WM MI') as (MI2 & SPR2 & PR2).
      apply evt_done. exists y12, y13, y14, y15, y16, y17, m'.
      split; [rewrite E11; unfold S03L_HDR_RA; reflexivity|]. split; [lia|]. split; [exact MI2|]. split; [exact SPR2| exact PR2].
    - intros m' y12 y13 y14 y15 y16 y17 BLT N255 V' PB' MU WM MI'.
      unfold hdr_raw in N255 |- *. rewrite HFV in N255 |- *. cbn in N255 |- *.
      destruct (COMMON m' V' MU WM MI') as (MI2 & SPR2 & PR2).
      apply evt_done. exists y12, y13, y14, y15, y16, y17, m'.
      split; [rewrite E11, (proj2 (Z.eqb_neq _ _) N255); unfold S03L_HDR_RA; reflexivity|].
      split; [lia|]. split; [exact MI2|]. split; [exact SPR2| exact PR2].
  Qed.

   
  Theorem S_S03_L_proof : frag_L0x_stmtS librep hp /\ frag_L0_stmtS librep hp.
  Proof using LRF LRV. split; [exact frag_L0x_proofS| exact frag_L0_proofS]. Qed.
End S03LPfS.
