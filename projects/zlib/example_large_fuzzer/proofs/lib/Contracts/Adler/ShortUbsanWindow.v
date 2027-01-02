(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Image.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Z_adler32.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Adler Require Import Event Short.
Import ListNotations.
Local Open Scope Z_scope.

Abbreviation ADLER32_FRAME := Z_adler32.ADLER32_FRAME.

Definition abi : layout :=
  {| area := fun lo top w => lo <= bv_unsigned w < top;
     admissible := fun mem lo top data =>
       mem_inv usegs mem /\ stk usegs mem lo top /\ lo <= top - ADLER32_FRAME /\
       0 <= data < 2^32 /\ data <> 1;
     execute := fun s => msteps usegs (start usegs Z_ADLER32 s);
     post := fun s v =>
       let 'Regs ra gp tp _ _ _ s0 s1 _ _ _ _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ F fc := r s in
       adler32_postU ra (sp s) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc v (lo s) (m s) |}.

Theorem verified : contract (image abi).
Proof.
  apply lift; [frame_short|].
  intros [[ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc] stack low ram seed n]
    [A [Inv [St [Depth [N Ne]]]]].
  exact (Z_adler32.adler32_null_spec low seed n ra stack gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ram A N Ne Inv St Depth).
Qed.

Theorem adler32_null_spec : ltac:(let t := type of Z_adler32.adler32_null_spec in exact t).
Proof.
  intros low seed n ra stack gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc ram A N Ne Inv St Depth.
  set (s := Build_request (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    stack low ram seed n).
  exact (lower abi verified s (conj A (conj Inv (conj St (conj Depth (conj N Ne)))))).
Qed.
