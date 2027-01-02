(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (the UBSan bridge): the UBSan twin of           's                    md5                                   the same instructions at the UBSan image's addresses (                ). NEW file. *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(** * ZL2W.UU_rt_zalloc — G-W unit (UBSan 1.3.1 image): rt_zalloc(opaque, items, size) at        , 13 instructions
      (          ,           ).  zlib's zalloc: malloc(n ? n : 1) with n = items * size, abort on NULL.

    The compiler drops the overflow check (two 32-bit factors cannot overflow 64 bits): it shifts both arguments
    left by 32 and takes the high half of their product, so only the low 32 bits of a1 / a2 count.

    Stated in two segments cut at the call to malloc (       ), as U_run_end is: entry to malloc's entry, and
    malloc's return to rt_zalloc's return.  The NULL arm jumps to abort (       ); segment 2's premise excludes it. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition rt_zalloc_entry0 : Z := (symaddr Symbols.Ubsan.s_rt_zalloc).
Definition rt_zalloc_ret1 : Z := (symaddr (Symbols.Ubsan.s_rt_zalloc + 0x20)%Z).   (* after jal malloc *)
Definition rt_malloc_entry : Z := (symaddr Symbols.Ubsan.s_default_malloc).

(** the size rt_zalloc asks malloc for: items * size over the low 32 bits of each, or 1 when that is 0 *)
Definition rt_zalloc_n (a1 a2 : word) : Z :=
  let n := (bv_unsigned a1 mod 2 ^ 32) * (bv_unsigned a2 mod 2 ^ 32) in if n =? 0 then 1 else n.

(** what the image computes in a0: the high half of (a2 << 32) * (a1 << 32), plus 1 when that is 0 *)
Lemma zalloc_arith : forall x y : Z, 0 <= x -> 0 <= y ->
  Z.shiftr (Z.shiftl y 32 mod 18446744073709551616 * (Z.shiftl x 32 mod 18446744073709551616)) 64 +
  Z.b2z (Z.shiftr (Z.shiftl y 32 mod 18446744073709551616 * (Z.shiftl x 32 mod 18446744073709551616)) 64
           mod 18446744073709551616 <? 1)
  = (let n := (x mod 2 ^ 32) * (y mod 2 ^ 32) in if n =? 0 then 1 else n).
Proof.
  intros x y Hx Hy.
  change 18446744073709551616 with (2 ^ 32 * 2 ^ 32).
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite !Z.mul_mod_distr_r by lia.
  pose proof (Z.mod_pos_bound x (2 ^ 32) ltac:(lia)) as Hi.
  pose proof (Z.mod_pos_bound y (2 ^ 32) ltac:(lia)) as Hs.
  replace (y mod 2 ^ 32 * 2 ^ 32 * (x mod 2 ^ 32 * 2 ^ 32)) with ((x mod 2 ^ 32 * (y mod 2 ^ 32)) * 2 ^ 64) by ring.
  rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by (apply Z.pow_nonzero; lia).
  cbv zeta.
  rewrite (Z.mod_small (x mod 2 ^ 32 * (y mod 2 ^ 32)) (2 ^ 32 * 2 ^ 32)) by nia.
  destruct (Z.eqb_spec (x mod 2 ^ 32 * (y mod 2 ^ 32)) 0) as [E|E].
  - rewrite E. reflexivity.
  - replace (x mod 2 ^ 32 * (y mod 2 ^ 32) <? 1) with false by (symmetry; apply Z.ltb_ge; nia).
    cbn [Z.b2z]. lia.
Qed.

Definition rt_zalloc_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' : word) (jk : list byte) (m' : mem),
                 ms' = MS (mkR (wz rt_zalloc_ret1) (wz (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1
                               (wz (rt_zalloc_n a1 a2)) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz rt_malloc_entry) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 16) [CB 8 jk; C8 ra]
                 /\ stk psegs m' lo (bv_unsigned sp - 16)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rt_zalloc_entry0) fc None m (seg_rom psegs)).

(** Segment 2: malloc returned [p], not NULL; the frame is released and rt_zalloc returns [p]. *)
Definition rt_zalloc_s2_stmt : Prop :=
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
          F (wz rt_zalloc_ret1) fc None m (seg_rom psegs)).

Theorem rt_zalloc_s1_proof : rt_zalloc_s1_stmt.
Proof.
  unfold rt_zalloc_s1_stmt, rt_zalloc_entry0, rt_zalloc_ret1, rt_malloc_entry. intros until lo.
  intros ST LO MI.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 16%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  pose proof (bv_unsigned_in_range 64 a1) as R1. pose proof (bv_unsigned_in_range 64 a2) as R2.
  rewrite (zalloc_arith (bv_unsigned a1) (bv_unsigned a2)) by lia.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Theorem rt_zalloc_s2_proof : rt_zalloc_s2_stmt.
Proof.
  unfold rt_zalloc_s2_stmt, rt_zalloc_ret1. intros until lo.
  intros ST LO FR HP MI.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp + 16).
  apply evt_done. split; [reflexivity | exact ST].
Qed.
