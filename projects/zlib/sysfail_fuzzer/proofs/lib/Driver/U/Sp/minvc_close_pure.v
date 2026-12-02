(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_minv PA_minvR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma cs_CB4096 : forall (j : list byte), Z.of_nat (cells_size [CB 4096 j]) = 4096. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_CB8192 : forall (j : list byte), Z.of_nat (cells_size [CB 8192 j]) = 8192. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_CB16384 : forall (j : list byte), Z.of_nat (cells_size [CB 16384 j]) = 16384. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_CB32768 : forall (j : list byte), Z.of_nat (cells_size [CB 32768 j]) = 32768. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_C1 : forall (w : bv 8), Z.of_nat (cells_size [C1 w]) = 1. Proof. intros w. reflexivity. Qed.
Lemma cs_C4C4 : forall (w1 w2 : word), Z.of_nat (cells_size [C4 w1; C4 w2]) = 8. Proof. intros. reflexivity. Qed.
Lemma cs_C8 : forall (w : word), Z.of_nat (cells_size [C8 w]) = 8. Proof. intros. reflexivity. Qed.
Lemma cs_C8x4 : forall (w1 w2 w3 w4 : word), Z.of_nat (cells_size [C8 w1; C8 w2; C8 w3; C8 w4]) = 32. Proof. intros. reflexivity. Qed.

Section MinvPure.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.

   
  Ltac img_range := rewrite ?cs_C1, ?cs_C4C4, ?cs_C8, ?cs_C8x4;
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.

   
  Lemma minvc_close_pure : forall F (d : DS) st m m' (c : vmc) LA LBL,
     
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m) ->    
    suactx_ok F ->
     
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (fun _ => False) m m' ->
    RHEAP st (ac_lb F ++ LA ++ LBL) m' -> rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> rauxv_ok m' (ac_ab F) ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    MemInvSUc librep hp F d st m' c /\ presSU F (fun _ => False) m m'.
   
  Proof.
    intros F d st m m' c LA LBL V REL WF CH SCR HP CB LR AEF SO PAY CFG IB1 IB2 IB3 UP UR SYS SB G23 AOK PR HP' ERR' AUX' MI' ST'.
     
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU in *.
     
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR| exact V| left; unfold SU_V_OFF, SU_DS_FRAME; lia| intros a _ X; exact X]. }
     
    assert (AEF' : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d).
    { destruct AEF as (E1 & E2 & E3 & (rest & LRS & E4)). split; [| split; [| split]].
      - eapply rpres_rw_cells; [exact PR| exact E1| right; left; img_range| intros a _ X; exact X].
      - eapply rpres_rw_cells; [exact PR| exact E2| right; left; img_range| intros a _ X; exact X].
      - eapply rpres_rw_cells; [exact PR| exact E3| right; left; img_range| intros a _ X; exact X].
      - exists rest. split; [exact LRS|]. eapply rpres_rw_cells; [exact PR| exact E4| right; left| intros a _ X; exact X].
        rewrite cs_CB4096. unfold PAEF_EXT, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia. }
     
    assert (SCR' : scratch_ok m' d LA).
    { destruct SCR as (O1 & O2 & O3 & O4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SPC & C1 & C2 & C3).
      split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (INL : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b (ac_lb F ++ LA ++ LBL)).
      { intros b Hb. apply in_or_app. right. apply in_or_app. left. rewrite ELA. apply in_or_app. right. exact Hb. }
      split; [eapply rpres_rw_cells; [exact PR| exact SPC| right; left; img_range| intros a _ X; exact X]|].
      split; [eapply rpres_rw_cells; [exact PR| exact C1| right; right; exists (p1, A1, 8208); split; [apply INL; cbn; tauto|]
                                      | intros a _ X; exact X];
              rewrite cs_CB8192; change (blk_addr (p1, A1, 8208)) with A1; change (blk_size (p1, A1, 8208)) with 8208; lia|].
      split; [eapply rpres_rw_cells; [exact PR| exact C2| right; right; exists (p2, A2, 16400); split; [apply INL; cbn; tauto|]
                                      | intros a _ X; exact X];
              rewrite cs_CB16384; change (blk_addr (p2, A2, 16400)) with A2; change (blk_size (p2, A2, 16400)) with 16400; lia|].
      eapply rpres_rw_cells; [exact PR| exact C3| right; right; exists (p3, A3, 32784); split; [apply INL; cbn; tauto|]
                             | intros a _ X; exact X];
      rewrite cs_CB32768; change (blk_addr (p3, A3, 32784)) with A3; change (blk_size (p3, A3, 32784)) with 32784; lia. }
    split.
    - eapply (minvc_close_lib librep hp LR_FRAME_S LR_VM F d d st st m m' [] c c LA LBL);
        [ exact V | exact REL | exact WF | exact CH | exact HP | exact LR | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact SYS | exact SB | exact G23 | exact AOK
        | eapply rpres_weaken; [exact PR| lia| intros b Hb; exact Hb| intros a X; destruct X]
        | intros iv Hiv; destruct Hiv
        | exact MI' | exact ST' | reflexivity | exact HP' | exact CB | exact AEF' | exact ERR' | exact AUX' | exact SCR'
        | exact V' | exact REL | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity ].    
    - intros a Ha HC. apply PR; [exact Ha| | intros X; exact X].
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + left. lia.    
      + right. right. destruct HC as (b & Hb & Hr). exists b. split; [apply in_or_app; left; exact Hb| exact Hr].
      + right. left. unfold PRELRO_LO, GLOBALS_TOP in HC. split; [lia| intros R; apply NU; right; left; exact R].
  Qed.
End MinvPure.
