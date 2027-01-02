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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv SerBadS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_ser_vm_proof.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_ser_vm_badS.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma sprivS_after_badS {rc : runConstT} : forall F s sv m m',
  sprivS F s sv m -> presS F (fun a => winVS F a \/ winTRS F a) m m' -> sprivS F s sv m'.
Proof.
  intros F s sv m m' ((scr & SC) & B & (line & LN) & SV) PR.
  assert (CL : forall a, (ac_sp F <= a < ac_sp F + S_V_OFF \/ ac_sp F + S_SAVES_OFF <= a < ac_sp F + S_TR_FRAME) ->
                 pclientS F (fun a => winVS F a \/ winTRS F a) a).
  { intros a Ha. left. unfold S_DS_FRAME, S_V_OFF, S_SAVES_OFF, S_TR_FRAME in *. split; [lia|].
    intros [H|H]; unfold winVS, winTRS, S_V_OFF in H; lia. }
  split; [| split; [| split]].
  - exists scr. eapply rw_cells_presS; [exact PR| exact SC|]. intros a Ha. apply CL. cbn [cells_size csize] in Ha. left. unfold S_V_OFF. lia.
  - unfold SCONSTS in *. eapply rw_cells_presS; [exact PR| exact B|]. intros a Ha. rewrite const_cellsS_size in Ha. apply CL. left.
    unfold S_BAND_OFF, S_V_OFF in *. lia.
  - exists line. eapply rw_cells_presS; [exact PR| exact LN|]. intros a Ha. apply CL. cbn [cells_size csize] in Ha. left.
    unfold S_S_OFF, S_V_OFF in *. lia.
  - eapply rw_cells_presS; [exact PR| exact SV|]. intros a Ha. apply CL. right.
    unfold sv_cellsS, saves_cells in Ha. cbn [cells_size csize] in Ha. unfold S_SAVES_OFF, S_TR_FRAME in *. lia.
Qed.

Section SerVmBadProofS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp     : option DslZlibS.zobj -> Z -> Prop.

  Theorem ser_vm_bad_of : ser_vm_bad_of_stmt librep hp.
  Proof.
    unfold ser_vm_bad_of_stmt, ser_vm_bad_stmtS. intros H F K d st m s sv c k
      ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      SP MC SPR KR KN HRA HA0 FRM.
    eapply evt_mono.
    { exact (H F d st c k ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (proj1 SP) MC KR KN eq_refl eq_refl eq_refl HRA HA0 FRM). }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI' & PR).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI'|]. split.
    - exact (sprivS_after_badS F s sv m m' SPR PR).
    - eapply presS_mono; [| exact PR]. intros a [Ha|Ha];
        unfold winSpS, winFS, winVS, winTRS, S_V_OFF, S_TR_FRAME in *; [left| right]; lia.
  Qed.
End SerVmBadProofS.
