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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DriverD DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_Vchk_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S05_J.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma vat_lpfJ : forall m vA v, VAT psegsUS m vA v ->
  rw_cells psegsUS m (vA + 8) [C8 (Z_to_bv 64 (mv_prog_len v))] /\ rw_cells psegsUS m (vA + 16) [C8 (Z_to_bv 64 (mv_pc v))] /\
  rw_cells psegsUS m (vA + 32) [C8 (Z_to_bv 64 (mv_frame_end v))].
Proof.
  intros m vA v H. unfold VAT, vcells, vcells_lo in H. cbn [app] in H.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H) as [_ H1]. cbn [cells_size csize Nat.add] in H1.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H1) as [P8 H2]. cbn [cells_size csize Nat.add] in H2.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H2) as [P16 H3]. cbn [cells_size csize Nat.add] in H3.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H3) as [_ H4]. cbn [cells_size csize Nat.add] in H4.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H4) as [P32 _].
  replace (vA + Z.of_nat 8) with (vA + 8) in P8 by lia.
  replace (vA + Z.of_nat 8 + Z.of_nat 8) with (vA + 16) in P16 by lia.
  replace (vA + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (vA + 32) in P32 by lia.
  split; [exact P8|]. split; [exact P16| exact P32].
Qed.

 
Lemma vat_set_pcJ : forall m m' vA v x, VAT psegsUS m vA v -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' (vA + 16) [C8 (Z_to_bv 64 x)] -> VAT psegsUS m' vA (set_pc v x).
Proof.
  intros m m' vA v x H MU WM PC.
  unfold VAT, vcells, vcells_lo in *. cbn [app] in *.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_; _] _) H) as [H01 Hr]. cbn [cells_size csize Nat.add] in Hr.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) Hr) as [_ Hrest]. cbn [cells_size csize Nat.add] in Hrest.
  apply (proj2 (rw_cells_app psegsUS _ _ [_; _] _)). split.
  - destruct v; cbn in *. eapply rw_cells_transport; [exact H01| exact MU| exact WM|]. cbn. lia.
  - cbn [cells_size csize Nat.add]. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split.
    + replace (vA + Z.of_nat 16) with (vA + 16) by lia. destruct v; exact PC.
    + cbn [cells_size csize Nat.add]. destruct v; cbn in *.
      eapply rw_cells_transport; [exact Hrest| exact MU| exact WM|]. cbn. lia.
Qed.

 
Lemma fj_walkSU : forall (Q : machine_state -> Prop) (SPF rep plen fe pc0 : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> SPF mod 16 = 0 -> mem_inv psegsUS m ->
  0 <= plen < 2^63 -> 0 <= fe < 2^63 ->
  rw_cells psegsUS m (SPF + 440) [C8 (Z_to_bv 64 plen)] -> rw_cells psegsUS m (SPF + 448) [C8 (Z_to_bv 64 pc0)] ->
  rw_cells psegsUS m (SPF + 464) [C8 (Z_to_bv 64 fe)] ->
  (forall m', munch [(SPF + 448, SPF + 456)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SPF + 448) [C8 (Z_to_bv 64 fe)] ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 plen) (Z_to_bv 64 fe) x12 x13 x14 x15 x16 x17 x20 x25 x27
                         x28 x29 x30 x31)
                    FR (Z_to_bv 64 (if fe <? plen then SU_LOOP_HEAD else SU_TD_HEAD)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  FR (Z_to_bv 64 SU_JOIN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP16 MI PLR FER CL CP CF K.
  unfold slregsSU, SU_JOIN in *.
  pose proof (munch_refl [(SPF + 448, SPF + 456)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with
    | C1 : rw_cells psegsUS mx (SPF + 448) _, MI1 : mem_inv psegsUS mx, MU1 : munch _ m mx, WM1 : wmono psegsUS m mx |- _ =>
        specialize (K mx MU1 WM1 MI1 C1)
    end
  end.
  unfold slregsSU, SU_LOOP_HEAD, SU_TD_HEAD in K.
  destruct (Z.ltb_spec fe plen) as [LT|GE].
  - br_t B. try clear B. exact K.
  - br_f B. try clear B.   zstep. exact K.
Qed.

Section FragJProofSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation MINV := (MemInvSU librep hp).

  Hypothesis LRF : LR_FRAME_lawSU librep.
  Hypothesis LRV : LR_VM_lawSU librep.

  

  Lemma minv_vcellJ : forall F K (d d' : DS) st m m' s sv c c' W,
    spctx_okSU F K -> sprivSU F s sv m -> dconstSU K d -> MemInvSUc librep hp F d st m c ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_sp F + SU_V_OFF) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' ->
    MINV F d' st m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m'.
  Proof using LRF LRV.
    intros F K d d' st m m' s sv c c' W SP SPR DC MC V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST MU WM WB MI'.
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & _).
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *.
    assert (ST' : stk psegsUS m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. eapply wbelow_disjoint; [exact WB| lia]. }
    assert (WBF : wbelow W (ac_lo F) (ac_sp F + 1184)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    assert (WB' : wbelow W (ac_lo F) (ac_sp F + 432 + 648)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    split; [| split].
    - exists c'. eapply (minvc_step librep hp LRF LRV F d d' st m m' W c c' AOK MC MU WM WB' MI' ST' V' REL' WF'
                          EAR EHV EA EH ET EB EP EC ES EN).
      first [exact EST | (rewrite EST; apply Z.le_refl)].
    - eapply sprivSU_frame; [exact SPR| exact MU| exact WM| |].
      + eapply wbelow_disjoint; [exact WB| unfold SU_V_OFF; lia].
      + eapply wbelow_disjoint; [exact WB| unfold SU_SAVES_OFF, SU_TR_FRAME; lia].
    - eapply (presSU_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold SU_TR_FRAME; exact WBF].
  Qed.

  Theorem frag_J_proofSU : frag_J_stmtSU librep hp.
  Proof using LRF LRV.
    unfold frag_J_stmtSU.
    intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc SP MI SPR DC.
    destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP)
      as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as RL. unfold vm_rel in RL.
    pose proof (vat_lpfJ _ _ _ V) as (CL & CP & CF).
    assert (EPL : mv_prog_len c = zlength (d_prog d)) by (repeat match type of RL with _ /\ _ => destruct RL as [? RL] end;
                                                          first [assumption | congruence | lia]).
    assert (EFE : mv_frame_end c = d_fe d) by (pose proof REL as RL2; unfold vm_rel in RL2;
                                               repeat match type of RL2 with _ /\ _ => destruct RL2 as [? RL2] end;
                                               first [assumption | congruence | lia]).
    rewrite EPL in CL. rewrite EFE in CF.
    pose proof (vw_cur _ WF) as (CUR1 & CUR2 & CUR3).
    pose proof (vw_prog_len _ WF) as PLEN.
    unfold lregsSU, KLink.wz, SU_V_OFF in *.
    replace (ac_sp F + 432 + 8) with (ac_sp F + 440) in CL by lia.
    replace (ac_sp F + 432 + 16) with (ac_sp F + 448) in CP by lia.
    replace (ac_sp F + 432 + 32) with (ac_sp F + 464) in CF by lia.
    eapply (fj_walkSU _ (ac_sp F) rep (zlength (d_prog d)) (d_fe d) (mv_pc c) m FR fc).
    all: first [ exact MEMI | exact CL | exact CP | exact CF
               | (unfold SU_TR_FRAME in *; lia)
               | lia
               | idtac ].
    intros m1 MU1 WM1 MI1 CP1.
    apply evt_done.
    set (d1 := sd_pc d (d_fe d)).
    assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (d_fe d))).
    { subst d1. pose proof REL as RL3. unfold vm_rel, set_pc in RL3 |- *. dvcbn_in RL3. dvcbn.
      repeat match type of RL3 with _ /\ _ => destruct RL3 as [? RL3] end. repeat split; try assumption; try reflexivity; try congruence. }
    assert (WF1 : vm_wf d1) by (subst d1; destruct WF; constructor; dvcbn; try assumption; try lia).
    assert (V1 : VAT psegsUS m1 (ac_sp F + 432) (set_pc c (d_fe d))).
    { eapply vat_set_pcJ; [exact V| | exact WM1| ].
      - replace (ac_sp F + 432 + 16) with (ac_sp F + 448) by lia. replace (ac_sp F + 432 + 24) with (ac_sp F + 456) by lia. exact MU1.
      - replace (ac_sp F + 432 + 16) with (ac_sp F + 448) by lia. exact CP1. }
    destruct (minv_vcellJ F K d d1 st m m1 s sv c (set_pc c (d_fe d)) _ SP SPR DC MC
                ltac:(unfold SU_V_OFF; exact V1) REL1 WF1 eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl MU1 WM1
                ltac:(unfold wbelow, SU_V_OFF; repeat constructor; cbn; lia) MI1) as (MINV1 & SPR1 & PR1).
    exists m1. split; [reflexivity|]. split; [exact MINV1|]. split; [exact SPR1| exact PR1].
  Qed.
End FragJProofSU.
