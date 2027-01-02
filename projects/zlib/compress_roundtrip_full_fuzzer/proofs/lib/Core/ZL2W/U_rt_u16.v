(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.U_rt_u16 — G-W unit (plain 1.3.1 image): rt_u16 reads the next two input bytes, little-endian, a missing
      byte reading 0, and advances the cursor past what it read (          ,           ).  RtLoop's [rd16]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).

(** the value read: the bytes present (at most two), little-endian *)
Definition u16_of (bs : list byte) : Z :=
  match bs with
  | [] => 0
  | [b0] => bv_unsigned b0
  | b0 :: b1 :: _ => bv_unsigned b0 + 256 * bv_unsigned b1
  end.

(** rt_cur { const uint8_t *p; size_t n; } at the cursor's address; bs = the min(n, 2) bytes at p *)
Definition rt_u16_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n : Z) (bs : list byte),
    rw_cells psegs m (bv_unsigned a0) [C8 (Z_to_bv 64 p); C8 (Z_to_bv 64 n)] ->
    ro_cells psegs m p (map C1 bs) ->
    length bs = Z.to_nat (Z.min n 2) ->
    0 <= p -> p + 2 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    (bv_unsigned a0 + 16 <= p \/ p + 2 <= bv_unsigned a0) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (u16_of bs)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned a0, bv_unsigned a0 + 16)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ rw_cells psegs m' (bv_unsigned a0)
                      [C8 (Z_to_bv 64 (p + Z.min n 2)); C8 (Z_to_bv 64 (n - Z.min n 2))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 rt_u16_entry) fc None m (seg_rom psegs)).

Theorem rt_u16_proof : rt_u16_stmt.
Proof.
  unfold rt_u16_stmt, rt_u16_entry. intros until bs. intros CUR DAT LEN Hp Hp2 Hn DISJ MI.
  pose proof (rw_cells_bound _ _ _ _ CUR) as CB. cbn [cells_size csize Nat.add] in CB.
  set (C := bv_unsigned a0) in *.
  replace a0 with (Z_to_bv 64 C) by (unfold C; rewrite Z_to_bv_bv_unsigned; reflexivity).
  pose proof (munch_refl [(C, C + 16)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep.
  zstep. if_cases K0; zify_cond K0.
  - (* n = 0: nothing read, the cursor unchanged *)
    subst n. destruct bs as [|b0 bs1]; [|cbn in LEN; lia].
    zstep. zstep. zstep. zstep. zstep.
    replace (p + Z.min 0 2) with p by lia. replace (0 - Z.min 0 2) with 0 by lia.
    finish.
  - (* at least one byte *)
    destruct bs as [|b0 [|b1 [|b2 bs3]]]; cbn [length] in LEN; [lia | | | lia]; cbn [map] in DAT.
    + (* n = 1: one byte *)
      assert (N1 : n = 1) by lia.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      if_cases K1; zify_cond K1; [|lia].
      zstep. zstep. zstep. zstep.
      replace (p + Z.min n 2) with (p + 1) by lia. replace (n - Z.min n 2) with (n + -1) by lia.
      cbn [u16_of].
      finish.
    + (* n >= 2: two bytes *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      if_cases K1; zify_cond K1; [lia|].
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      replace (p + Z.min n 2) with (p + 2) by lia. replace (n - Z.min n 2) with (n + -2) by lia.
      cbn [u16_of].
      assert (R0 : 0 <= bv_unsigned b0 < 256)
        by (pose proof (bv_unsigned_in_range 8 b0) as R; unfold bv_modulus in R; cbn in R; lia).
      assert (R1 : 0 <= bv_unsigned b1 < 256)
        by (pose proof (bv_unsigned_in_range 8 b1) as R; unfold bv_modulus in R; cbn in R; lia).
      assert (EV : Z.lor (Z.shiftl (bv_unsigned b1) 8 mod 18446744073709551616) (bv_unsigned b0)
                   = bv_unsigned b0 + 256 * bv_unsigned b1).
      { rewrite Z.mod_small by (rewrite Z.shiftl_mul_pow2 by lia; lia). rewrite Z.lor_comm.
        apply lor_shiftl8_add; lia. }
      rewrite EV.
      finish.
Qed.

(** The value is RtLoop's [rd16] on the input left at the cursor: [bs] is its first min(n, 2) bytes. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop.

Lemma u16_of_rd16 : forall bs rest, (length bs = 2%nat \/ rest = []) -> (length bs <= 2)%nat ->
  RtLoop.rd16 (map (fun b => bv_unsigned b) bs ++ rest) = (u16_of bs, rest).
Proof.
  intros bs rest H L. destruct bs as [|b0 [|b1 [|b2 bs]]]; cbn [length] in L; try lia.
  - destruct H as [H|H]; [discriminate|subst]. reflexivity.
  - destruct H as [H|H]; [discriminate|subst]. cbn. f_equal. lia.
  - reflexivity.
Qed.
