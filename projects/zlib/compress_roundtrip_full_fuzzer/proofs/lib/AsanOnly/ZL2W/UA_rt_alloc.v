(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_rt_alloc — G-W units (ASan 1.3.1 image): rt_zalloc at         (14 instructions) and rt_zfree at
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
              (2) (          ,           ).  The same code as the plain image's (U_rt_zalloc / U_rt_zfree) at other
      addresses; ASan instruments no access here.  malloc        , free        ; the NULL arm calls         then
      abort.  Segments cut at the call to malloc, as in U_rt_zalloc. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_zalloc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition rta_zalloc_ret1 : Z := 0x85234.

Definition rta_zalloc_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' : word) (jk : list byte) (m' : mem),
                 ms' = MS (mkR (wz rta_zalloc_ret1) (wz (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1
                               (wz (U_rt_zalloc.rt_zalloc_n a1 a2)) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                               s11 t3 t4 t5 t6)
                          F (wz rta_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 16) [CB 8 jk; C8 ra]
                 /\ stk psegs m' lo (bv_unsigned sp - 16)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_zalloc_entry) fc None m (seg_rom psegs)).

Definition rta_zalloc_s2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) [CB 8 jk; C8 rax] ->
    bv_unsigned p <> 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 16)) gp tp t0 t1 t2 s0 s1 p
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 16))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_zalloc_ret1) fc None m (seg_rom psegs)).

Definition rta_zfree_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz rta_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_zfree_entry) fc None m (seg_rom psegs)).

Theorem rta_zalloc_s1_proof : rta_zalloc_s1_stmt.
Proof.
  unfold rta_zalloc_s1_stmt, rta_zalloc_entry, rta_zalloc_ret1, rta_malloc. intros until lo.
  intros ST LO MI.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 16%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  pose proof (bv_unsigned_in_range 64 a1) as R1. pose proof (bv_unsigned_in_range 64 a2) as R2.
  rewrite (U_rt_zalloc.zalloc_arith (bv_unsigned a1) (bv_unsigned a2)) by lia.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem rta_zalloc_s2_proof : rta_zalloc_s2_stmt.
Proof.
  unfold rta_zalloc_s2_stmt, rta_zalloc_ret1. intros until lo.
  intros ST LO FR HP MI.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp + 16).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

Theorem rta_zfree_proof : rta_zfree_stmt.
Proof.
  unfold rta_zfree_stmt, rta_zfree_entry, rta_free. intros until m.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.
