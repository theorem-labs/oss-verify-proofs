(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import op_name_siteS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Local Ltac opcase :=
  lazymatch goal with |- context [(28 + N.of_nat ?k)%N] =>
    let v := eval vm_compute in (28 + N.of_nat k)%N in change (28 + N.of_nat k)%N with v end;
  lazymatch goal with |- context [Z.of_N ?n] => let z := eval vm_compute in (Z.of_N n) in change (Z.of_N n) with z end;
  zstep; zstep; zstep; zstep; let Br := fresh "Br" in br_f Br; clear Br;
  zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  apply evt_done; unfold P_dsl_op_name_S_post; do 2 eexists;
  split; [reflexivity|]; split; [lia|]; split; [apply ro_bytes_b_sound; vm_compute; reflexivity| vm_compute; reflexivity].

Theorem P_dsl_op_name_S : P_dsl_op_name_S_stmt.
Proof.
  unfold P_dsl_op_name_S_stmt. intros until x31. intros OP MI. unfold S_DSL_OP_NAME.
  assert (E : exists k : nat, (k <= 30)%nat /\ op = (28 + N.of_nat k)%N) by (exists (N.to_nat (op - 28)); lia).
  destruct E as (k & Hk & ->). clear OP.
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase|].    
  destruct k as [|k]; [opcase| lia].    
Qed.
