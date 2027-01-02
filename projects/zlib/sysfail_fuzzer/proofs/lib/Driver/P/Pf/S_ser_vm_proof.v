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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_ser_vmS.      
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma rw_cells_presS : forall F (W : Z -> Prop) m m' A cs,
  presS F W m m' -> rw_cells psegsS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> pclientS F W a) -> rw_cells psegsS m' A cs.
Proof.
  intros F W m m' A cs HP [[Hwf (Ha & Hl & Hb)] (Wa & Wn & Hw)] HC.
  pose proof (cells_bytes_length _ Hwf) as LB.
  split; [split; [exact Hwf|]|].
  - split; [lia|]. split; [lia|]. intros i Hi.
    destruct (HP (A + Z.of_nat i) ltac:(lia) (HC (A + Z.of_nat i) ltac:(lia))) as [E _].
    unfold mrd. rewrite E. apply Hb. exact Hi.
  - split; [lia|]. split; [lia|]. intros i Hi.
    destruct (HP (A + i) ltac:(lia) (HC (A + i) ltac:(lia))) as [_ E]. apply E. apply Hw. exact Hi.
Qed.

 
Lemma sprivS_after_serS {rc : runConstT} : forall F s sv m m' stream,
  sprivS F s sv m -> PS_cellsNS m' F stream ->
  presS F (fun a => winVS F a \/ (ac_sp F + S_S_OFF <= a < ac_sp F + S_S_OFF + 20) \/ winTRS F a) m m' ->
  sprivS F s sv m'.
Proof.
  intros F s sv m m' stream ((scr & SC) & B & (line & LN) & SV) PSN PR.
  assert (CL : forall a, (ac_sp F <= a < ac_sp F + S_S_OFF \/ ac_sp F + S_S_OFF + 20 <= a < ac_sp F + S_V_OFF
                          \/ ac_sp F + S_SAVES_OFF <= a < ac_sp F + S_TR_FRAME) ->
                 pclientS F (fun a => winVS F a \/ (ac_sp F + S_S_OFF <= a < ac_sp F + S_S_OFF + 20) \/ winTRS F a) a).
  { intros a Ha. left. unfold S_DS_FRAME, S_S_OFF, S_V_OFF, S_SAVES_OFF, S_TR_FRAME in *. split; [lia|].
    intros [H|[H|H]]; unfold winVS, winTRS, S_V_OFF in H; lia. }
  split; [| split; [| split]].
  - exists scr. eapply rw_cells_presS; [exact PR| exact SC|]. intros a Ha. apply CL. cbn [cells_size csize] in Ha. left. unfold S_S_OFF. lia.
  - unfold SCONSTS in *. eapply rw_cells_presS; [exact PR| exact B|]. intros a Ha. rewrite const_cellsS_size in Ha. apply CL. left.
    unfold S_BAND_OFF, S_S_OFF in *. lia.
  - pose proof LN as ((LW & _) & _). cbn [cells_wf cell_wf] in LW. destruct LW as [LL _].
    assert (L2 : rw_cells psegsS m (ac_sp F + S_S_OFF) ([CB 20 (firstn 20 line)] ++ [CB 220 (skipn 20 line)])).
    { eapply rw_cells_recast; [exact LN| | |].
      - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, LL. repeat split.
      - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
      - reflexivity. }
    apply Stdio_pure.rw_cells_app in L2. destruct L2 as [_ T]. cbn [cells_size csize] in T. change (Z.of_nat (20 + 0)) with 20 in T.
    assert (T' : rw_cells psegsS m' (ac_sp F + S_S_OFF + 20) [CB 220 (skipn 20 line)]).
    { eapply rw_cells_presS; [exact PR| exact T|]. intros a Ha. apply CL. cbn [cells_size csize] in Ha. right; left.
      unfold S_S_OFF, S_V_OFF in *. lia. }
    unfold PS_cellsNS in PSN. cbv zeta in PSN.
    set (ps := [C8 (wz (fnv64 (firstn (Z.to_nat 4194304) stream))); C8 (wz (zlength (firstn (Z.to_nat 4194304) stream)));
                C4 (wz (if zlength stream <=? 4194304 then 0 else 1))]) in PSN.
    assert (J : rw_cells psegsS m' (ac_sp F + S_S_OFF) (ps ++ [CB 220 (skipn 20 line)])).
    { apply Stdio_pure.rw_cells_app. split; [exact PSN|]. subst ps. cbn [cells_size csize]. change (Z.of_nat (8 + (8 + (4 + 0)))) with 20. exact T'. }
    exists (cells_bytes ps ++ skipn 20 line).
    eapply rw_cells_recast; [exact J| | |].
    + cbn [cells_wf cell_wf]. split; [| exact I]. rewrite length_app, length_skipn, LL.
      rewrite (cells_bytes_length ps) by (subst ps; cbn; tauto). subst ps. reflexivity.
    + rewrite cells_bytes_app. cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
    + subst ps. reflexivity.
  - eapply rw_cells_presS; [exact PR| exact SV|]. intros a Ha. apply CL. right; right.
    unfold sv_cellsS, saves_cells in Ha. cbn [cells_size csize] in Ha. unfold S_SAVES_OFF, S_TR_FRAME in *. lia.
Qed.

Section SerVmProofS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp     : option DslZlibS.zobj -> Z -> Prop.

  Theorem ser_vm_of : ser_vm_of_stmt librep hp.
  Proof.
    unfold ser_vm_of_stmt, ser_vm_stmtS. intros kind streamf H F K d st m s sv c i o n stream
      ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      SP MC SPR DI PS0 HI HE HS HRA HA0 HA1 HA2 HA3 FRM.
    eapply evt_mono.
    { exact (H F d st c i o n stream ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (proj1 SP) MC DI PS0 HI HE HS eq_refl eq_refl eq_refl HRA
               HA0 HA1 HA2 HA3 FRM). }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI' & PSN & PR).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI'|]. split; [exact PSN|]. split.
    - exact (sprivS_after_serS F s sv m m' stream SPR PSN PR).
    - eapply presS_mono; [| exact PR]. intros a [Ha|[Ha|Ha]];
        unfold winSpS, winFS, winVS, winTRS, S_V_OFF, S_S_OFF, S_TR_FRAME in *; [left| left| right]; lia.
  Qed.
End SerVmProofS.
