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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S05_J.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Local Ltac unf := unfold slregs, S_JOIN, S_LOOP_HEAD, S_UNREACHED in *.

 
Lemma tr_JS : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 -> VAT psegsS m (SPF + 480) v -> vmc_wf v -> mem_inv psegsS m ->
  (forall (m' : word -> option byte), mv_frame_end v < mv_prog_len v ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_frame_end v)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_prog_len v))
                              x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_LOOP_HEAD) fc None m' (seg_rom psegsS))) ->
  (forall (m' : word -> option byte), mv_prog_len v <= mv_frame_end v ->
     VAT psegsS m' (SPF + 480) (set_pc v (mv_frame_end v)) -> munch [(SPF + 496, SPF + 504)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_prog_len v))
                              x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_UNREACHED) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_JOIN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB V WF MI K1 K2. unfold S_TR_FRAME in SPB. unf.
  pose proof (munch_refl [(SPF + 496, SPF + 504)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (wf_prog_len v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  vat_open V.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_frame_end v) (mv_prog_len v)) as [LT|GE].
  - try replace (mv_frame_end v <? mv_prog_len v) with true by (symmetry; apply Z.ltb_lt; exact LT). cbn [Z.b2z].
    zstep. br_t Br. clear Br.
    eapply K1; [exact LT| vat_close; exact V| exact MU| exact WM| exact MI].
  - try replace (mv_frame_end v <? mv_prog_len v) with false by (symmetry; apply Z.ltb_ge; exact GE). cbn [Z.b2z].
    zstep. br_f Br. clear Br. zstep.
    eapply K2; [exact GE| vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

Section FJProofS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LRF : LR_FRAME_lawS librep.
  Hypothesis LRV : LR_VM_lawS librep.

  Theorem frag_J_proof : frag_J_stmtS librep hp.
  Proof using LRF LRV.
    unfold frag_J_stmtS.
    intros F K d st m s sv x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc SP MI SPR DC.
    destruct MI as (c & HMC).
    pose proof HMC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                       & SYS & SB & MEMI & ST & REST).
    pose proof (proj1 SP) as SA.
    pose proof SA as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in CE, ALO, AAB.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia. exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    lazymatch goal with |- evt _ ?Q _ => set (POST := Q) end.
     
    assert (KK : forall m' (flag pcx : Z),
      VAT psegsS m' (ac_sp F + 480) (set_pc c (mv_frame_end c)) -> munch [(ac_sp F + 496, ac_sp F + 504)] m m' ->
      wmono psegsS m m' -> mem_inv psegsS m' ->
      flag = (if d_fe d <? zlength (d_prog d) then 1 else 0) ->
      pcx = (if d_fe d <? zlength (d_prog d) then S_LOOP_HEAD else S_UNREACHED) ->
      evt psegsS POST
        (MS (slregs (ac_sp F) x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 (Z_to_bv 64 flag) (Z_to_bv 64 (mv_frame_end c))
                    (Z_to_bv 64 (mv_prog_len c)) x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
            FR (Z_to_bv 64 pcx) fc None m' (seg_rom psegsS))).
    { intros m' flag pcx V' MU WM MI' -> ->. apply evt_done. unfold POST. exists m'. rewrite E2, E5.
      split; [unfold lregsS, wz; reflexivity|].
      assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; split; [lia| exact I]]).
      split; [| split].
      - exists (set_pc c (mv_frame_end c)).
        eapply (PA_fr_lib.minvc_step librep hp LRF LRV F d (sd_pc d (d_fe d)) st m m' [(ac_sp F + 496, ac_sp F + 504)] c
                  (set_pc c (mv_frame_end c)));
          try first [exact SA| exact HMC| exact MU| exact WM| exact MI'| exact ST'| reflexivity| apply Z.le_refl].
        + constructor; [cbn; unfold S_V_OFF; lia| constructor].
        + unfold S_V_OFF. exact V'.
        + vm_rel_from REL.
        + destruct WF; constructor; dvcbn; try assumption; try lia.
      - refine (sprivS_frame F s sv m m' _ SPR MU WM _ _); unfold S_V_OFF, S_SAVES_OFF, S_TR_FRAME; cbn; (split; [clear; lia| exact I]).
      - eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| exact CE| exact MU| exact WM|].
        constructor; [cbn; unfold S_TR_FRAME; clear - ALO; lia| constructor]. }
    unfold lregsS, wz.
    eapply (tr_JS _ (ac_sp F) c m FR fc x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20
              x25 x26 x28 x29 x30 x31);
      [clear - AL CE ALO; lia| unfold S_TR_FRAME; clear - AAB AB47; lia| exact V| exact WFC| exact MEMI| |].
    - intros m' LT V' MU WM MI'. rewrite E2, E5 in LT.
      eapply KK; [exact V'| exact MU| exact WM| exact MI'| |]; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity.
    - intros m' GE V' MU WM MI'. rewrite E2, E5 in GE.
      eapply KK; [exact V'| exact MU| exact WM| exact MI'| |]; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity.
  Qed.
End FJProofS.
