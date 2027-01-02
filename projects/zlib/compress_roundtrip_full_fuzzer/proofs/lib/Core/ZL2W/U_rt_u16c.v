(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.U_rt_u16c — rt_u16's walk restated for callers: the cursor's address is a Z parameter [cur], held in a0
      as [wz cur], so a caller's footprints and cells name it directly and `call` finds it by unification
      (          ,           ).  A corollary of U_rt_u16.rt_u16_proof, which stays as it is (       's known-answer
      pilot reads it). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.U_rt_u16.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma rt_u16c_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (cur p n : Z) (bs : list byte),
    0 <= cur -> cur + 16 <= 2 ^ 64 ->
    rw_cells psegs m cur [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) ->
    length bs = Z.to_nat (Z.min n 2) ->
    0 <= p -> p + 2 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    (cur + 16 <= p \/ p + 2 <= cur) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (u16_of bs)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(cur, cur + 16)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ rw_cells psegs m' cur [C8 (Z_to_bv 64 (p + Z.min n 2)); C8 (Z_to_bv 64 (n - Z.min n 2))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz cur) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 rt_u16_entry) fc None m (seg_rom psegs)).
Proof.
  intros until bs. intros Hc0 Hc1 CUR DAT LEN Hp Hp2 Hn DISJ MI.
  pose proof (rt_u16_proof ra sp gp tp t0 t1 t2 s0 s1 (wz cur) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m p n bs) as H.
  rewrite (unsigned_lit cur) in H by lia.
  exact (H CUR DAT LEN Hp Hp2 Hn DISJ MI).
Qed.
