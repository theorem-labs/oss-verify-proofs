                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_adler32.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dkit Z_ukit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_adler32: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_ADLER32 : Z := 0x1b03c.
Definition Z_ADLER32_Z : Z := 0x1ab0c.
Definition ADLER32_FRAME : Z := 128.

Definition adler32_postU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp).

Ltac br_norm K := zify_cond K; rewrite ?unsigned_lit in K by lia.
Ltac br_true := let K := fresh "K" in if_cases K; br_norm K; [clear K | exfalso; lia].
Ltac br_false := let K := fresh "K" in if_cases K; br_norm K; [exfalso; lia | clear K].

Lemma adler32_null_spec : forall (lo adler len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 <= adler < 2^64 -> 0 <= len < 2^32 -> len <> 1 -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - ADLER32_FRAME ->
  evt usegs (adler32_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz adler) (wz 0) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ADLER32) fc None m (seg_rom usegs)).
Proof.
  intros lo adler len ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m HA HL HN MI ST LO.
  unfold ADLER32_FRAME in LO. unfold Z_ADLER32.
  do 3 zstep. rewrite (Z.mod_small len 4294967296) by lia.
  carve_frame 128%nat ST.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WMo.
  do 14 zs.
  do 4 zs. zs. br_true.
  zs. br_true.
  do 14 zs.
  zs.
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. unfold adler32_postU. do 15 eexists.
  split; [reflexivity|].
  split; [eassumption|].
  split; [eassumption|].
  split; [eassumption|].
  eassumption.
Qed.
