(* reloc-zl14c a9132c09f5f04a11058237f47d3584fc *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Zg_defl_path Zl_defl_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Zl_dparams_path.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe DeflateParams.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZA_env Z_dimgA Z_trees_iface Z_defl_iface Zg_defl_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation dparams_path := B.Zl_dparams_path.dparams_path.
Notation dparams_lv := B.Zl_dparams_path.dparams_lv.

Definition ZLA_DEFLATEPARAMS : Z := 0x87a70.
Definition ZLA_DEFLATE : Z := 0x8814c.
Definition ZA_DPARAMS_STACK : Z := 112 + ZA_DEFL_STACK.

Section Stmts.
Variable RT : rt_sig.

Definition deflateParams_in_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (d : deflate_state) (level strategy : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz level -> a2 = wz strategy -> tp = wz TP_A ->
  DREP haI bsegs m L d -> din bsegs m L inp -> dout bsegs m L rest0 (ds_strm d) ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_DPARAMS_STACK <= bv_unsigned sp -> ZA_DEFL_COSTG d <= rt_credit RT Σ ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  ds_sym_end d = 49149 -> 0 <= ds_lookahead d -> 0 <= cs_avail_in (ds_strm d) ->
  dparams_path inp level strategy (deflateParams_core d level strategy) d ->
  (length (cs_out_rev (ds_strm (fst (deflateParams_core d level strategy)))) <= length rest0)%nat ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZLA_DEFLATEPARAMS m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp)) (ZA_DEFL_COSTG d) m
            (fun v m' => v = wz (snd (deflateParams_core d level strategy) mod 2^64)
                         /\ DREP haI bsegs m' L (fst (deflateParams_core d level strategy))
                         /\ dout bsegs m' L rest0 (ds_strm (fst (deflateParams_core d level strategy))))).
End Stmts.
