(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import U_op_name_SU.
Import ListNotations.
Open Scope Z_scope.

 
Local Ltac op_case :=
  unfold SU_DSL_OP_NAME;
  lazymatch goal with |- context [Z.of_N ?e] => let w := eval vm_compute in (Z.of_N e) in change (Z.of_N e) with w end;
  zstep; zstep; zstep; zstep; let K := fresh "K" in br_f K; clear K;
  zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  apply evt_done; unfold U_dsl_op_name_SU_post; do 2 eexists;
  split; [reflexivity|];
  split; [vm_compute; congruence|];
  split; [apply ro_bytes_b_sound; vm_compute; reflexivity| vm_compute; reflexivity].    

Lemma U_dsl_op_name_SU_proof : U_dsl_op_name_SU_stmt.
Proof.
  unfold U_dsl_op_name_SU_stmt. intros until x31. intros OPR MI.
  assert (Hk : exists k, (k <= 30)%nat /\ op = (28 + N.of_nat k)%N)
    by (exists (N.to_nat (op - 28)); split; [lia | rewrite N2Nat.id; lia]).
  destruct Hk as (k & Hk & ->).
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  destruct k as [|k]; [op_case|].    
  lia.
Qed.
