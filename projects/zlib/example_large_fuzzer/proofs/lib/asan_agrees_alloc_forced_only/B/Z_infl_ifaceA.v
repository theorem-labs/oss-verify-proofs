(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inftrees ItableModel RefInflateSafeTY.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZA_env ZA_ienv Z_iimgA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation ity_code := P.Z_infl_iface.ity_code.
Notation it_bits_get := P.Z_infl_iface.it_bits_get.
Notation it_bits_set := P.Z_infl_iface.it_bits_set.
Notation it_result := P.Z_infl_iface.it_result.

Definition ZA_INFLATE_TABLE : Z := 0xa51bc.   (* 1.4 B inflate_table's entry (`addi sp,sp,-256`; the jal at 0x9f9b4).  The B side's earlier text already held 0xa51d4, and the 1.3.1 -> 1.4 move moved it a SECOND time as if it were a 1.3.1 inflate_table pc (0xa51d4 -> 0xa5964) *)

Definition ZA_ITAB_STACK : Z := 272 + RT_STACK.
Definition ZA_ITAB_COST : Z := 1.

Definition itab_W (L : ilay) (lo sp : Z) : list (Z * Z) := [(lo, sp); (il_As L, il_As L + ZI_SIZE)].

Section Stmts.
Variable RT : rt_sig.

Definition inflate_table_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : ilay) (s : inflate_state) (ty : codetype) (dsel : bool) (lens_ofs codes lo : Z),
  fdfs_only PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (ity_code ty) -> a1 = wz (il_As L + 168 + 2 * lens_ofs) -> a2 = wz codes -> a3 = wz (il_As L + 160) ->
  a4 = wz (il_As L + (if dsel then 140 else 136)) -> a5 = wz (il_As L + 808) ->
  IST haII bsegs m L s ->
  ienvA RT Σ m L s (bv_unsigned sp) lo -> lo + ZA_ITAB_STACK <= bv_unsigned sp -> ZA_ITAB_COST <= rt_credit RT Σ ->
  ilay_below L s lo (bv_unsigned sp) ->
  0 <= lens_ofs -> 0 <= codes -> lens_ofs + codes <= 320 -> 0 <= is_next s <= 1444 -> 0 <= it_bits_get dsel s <= 15 ->
  it_safe ty (is_lens s) lens_ofs codes (is_codes s) (is_next s) (it_bits_get dsel s) (is_work s) = true ->
  ((ty = LENS -> codes <= 286) /\ (ty = CODES -> codes <= 19) /\ (ty <> DISTS -> 1 <= it_bits_get dsel s <= 15)) ->
  ATY s -> (forall i, 0 <= i < codes -> arr_get (is_lens s) (lens_ofs + i) <= 15) ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INFLATE_TABLE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (itab_W L lo (bv_unsigned sp)) ZA_ITAB_COST m
            (fun v m' => ReturnFrame.table (IST haII bsegs m' L) v (it_result ty dsel lens_ofs codes s))).
End Stmts.
