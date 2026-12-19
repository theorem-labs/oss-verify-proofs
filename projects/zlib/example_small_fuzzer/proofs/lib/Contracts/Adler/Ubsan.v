(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_adler32.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Adler Require Import Event Short.
Import ListNotations.
Local Open Scope Z_scope.

Abbreviation ADLER32_FRAME := Z_adler32.ADLER32_FRAME.

Definition abi : layout :=
  {| image_rom := seg_rom usegs; area := fun lo top w => lo <= bv_unsigned w < top;
     admissible := fun mem lo top data =>
       mem_inv usegs mem /\ stk usegs mem lo top /\ lo <= top - ADLER32_FRAME /\
       match data with
       | One p c => 0 < p /\ p + 1 <= lo
       | Reset n => 0 <= n < 2^32 /\ n <> 1
       end;
     execute := fun s => msteps usegs (start usegs Z_ADLER32 s);
     post := fun s v =>
       let 'Regs ra gp tp _ _ _ s0 s1 _ _ _ _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ F fc := r s in
       adler32_postU ra (sp s) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc v (lo s) (m s) |}.

Theorem verified : contract (image abi).
Proof.
  apply lift; [frame_short|].
  intros [[ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc] stack low ram seed [p c|n]]
    [[A [Inv [St [Depth H]]]] Live].
  - destruct H as [B D]. destruct Live as [[By Range] _]. pose proof (Forall_inv Range) as C.
    match goal with |- context [query ?s] => rewrite (singleton s p c eq_refl B) end.
    exact (Z_adler32.adler32_len1_spec low seed p c ra stack gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ram A B D C By Inv St Depth).
  - destruct H as [N Ne].
    exact (Z_adler32.adler32_null_spec low seed n ra stack gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ram A N Ne Inv St Depth).
Qed.

Theorem adler32_len1_spec : ltac:(let t := type of Z_adler32.adler32_len1_spec in exact t).
Proof.
  intros low seed p c ra stack gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc ram A B D C By Inv St Depth.
  set (s := Build_request (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    stack low ram seed (One p c)).
  pose proof (lower abi verified s (conj (conj A (conj Inv (conj St (conj Depth (conj B D)))))
    (conj (conj By (one_range c C)) I))
    (separate_stack (query s) low (bv_unsigned stack) (fun _ => or_introl D))) as K.
  rewrite (singleton s p c eq_refl B) in K. exact K.
Qed.

Theorem adler32_null_spec : ltac:(let t := type of Z_adler32.adler32_null_spec in exact t).
Proof.
  intros low seed n ra stack gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc ram A N Ne Inv St Depth.
  set (s := Build_request (Regs ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    stack low ram seed (Reset n)).
  refine (lower abi verified s (conj (conj A (conj Inv (conj St (conj Depth (conj N Ne))))) (empty_input _ _)) _).
  apply separate_stack. intro Bad. change (1 <= 0) in Bad. lia.
Qed.
