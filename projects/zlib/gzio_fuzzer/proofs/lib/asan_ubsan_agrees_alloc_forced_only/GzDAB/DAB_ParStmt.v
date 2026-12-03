(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_defl_iface.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 56 of its 73 lines of code are new or changed and 56 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_ParStmt.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model Z_defl_path Zg_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZA_env Z_dimgA Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_defl_ifaceA Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Stmt4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition ZA_DEFLATEPARAMS : Z := 0x9d9c8.
Definition ZA_DPARAMS_STACK : Z := 112 + ZA_DEFL_STACK.
(** deflateParams' forced flag: its deflate(strm, Z_BLOCK)'s ([DAA_ParModel.deflateParams_core]), when it runs it *)
Definition dparams_forced (s : deflate_state) (level strategy : Z) : Z :=
  if deflateStateCheck s then 0
  else if (dp_level level <? 0) || (9 <? dp_level level) || (strategy <? 0) || (Z_FIXED <? strategy) then 0
  else if dparams_flushes s (dp_level level) strategy then defl_forced_core s Z_BLOCK else 0.
Definition ZA_DPARAMS_COSTG (d : deflate_state) (level strategy : Z) : Z := za_wpre d (dparams_forced d level strategy).

(** The level change at [X] (after any flush), for a valid [level] and [strategy] (the plain [dparams_lv]) *)
Definition dparams_lvA (level strategy : Z) (R : deflate_state * Z) (X : deflate_state) : Prop :=
  0 <= ds_level X <= 9 /\ 0 <= ds_matches X < 2^31
  /\ (ds_level X = level -> R = (set_strategy X strategy, 0))
  /\ (ds_level X <> level ->
      (ds_level X = 0 -> ds_matches X <> 0 ->
         ds_w_size X = 32768 /\ ds_hash_size X = 32768
         /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head X) i < 65536)
         /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev X) i < 65536))
      /\ R = (set_strategy (dparams_set_level X level) strategy, 0)).

(** The path: the plain [dparams_path4] with deflate's path [defl_pathgA4] at flush 5 *)
Definition dparams_pathA4 (inp : list Z) (level strategy : Z) (R : deflate_state * Z) (d : deflate_state) : Prop :=
  (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666)
  /\ 0 <= ds_level d <= 9 /\ 0 <= ds_strategy d < 2^31 /\ - 2 <= ds_last_flush d <= 5
  /\ - 2^31 <= level < 2^31 /\ - 2^31 <= strategy < 2^31
  /\ (dp_valid level strategy ->
      (dparams_flushes d (dp_level level) strategy = true ->
       let X1 := fst (deflate_core d 5) in
       defl_pathgA4 inp 5 (deflate_core d 5) d
       /\ 0 <= cs_avail_in (ds_strm X1) < 2^31 /\ 0 <= ds_strstart X1 < 2^32 /\ 0 <= ds_lookahead X1 < 2^32
       /\ - 2^62 <= ds_block_start X1 < 2^62
       /\ (length (cs_out_rev (ds_strm X1)) <= length (cs_out_rev (ds_strm (fst R))))%nat
       /\ - 5 <= snd (deflate_core d 5) <= 1
       /\ (snd (deflate_core d 5) = -2 -> R = (X1, -2))
       /\ (snd (deflate_core d 5) <> -2 ->
           (cs_avail_in (ds_strm X1) <> 0 \/ (ds_strstart X1 - ds_block_start X1) + ds_lookahead X1 <> 0) -> R = (X1, -5))
       /\ (snd (deflate_core d 5) <> -2 -> cs_avail_in (ds_strm X1) = 0 -> (ds_strstart X1 - ds_block_start X1) + ds_lookahead X1 = 0 ->
           dparams_lvA (dp_level level) strategy R X1))
      /\ (dparams_flushes d (dp_level level) strategy = false -> dparams_lvA (dp_level level) strategy R d)).

Section Stmt.
Variable RT : rt_sig.

Definition deflateParams_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (d : deflate_state) (level strategy : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz level -> a2 = wz strategy -> tp = wz TP_A ->
  DREP haI bsegs m L d -> din bsegs m L inp -> dout bsegs m L rest0 (ds_strm d) ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_DPARAMS_STACK <= bv_unsigned sp -> ZA_DPARAMS_COSTG d level strategy <= rt_credit RT Σ ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  ds_sym_end d = 49149 -> 0 <= ds_lookahead d -> 0 <= cs_avail_in (ds_strm d) ->
  0 <= ds_sym_next d -> 0 <= ds_match_available d ->
  dparams_pathA4 inp level strategy (deflateParams_core d level strategy) d ->
  (* gzio (io_in): input pending means an input to read (deflate(Z_BLOCK)'s entry test) *)
  (cs_avail_in (ds_strm d) <> 0 -> 0 < zlength inp) ->
  (length (cs_out_rev (ds_strm (fst (deflateParams_core d level strategy)))) <= length rest0)%nat ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATEPARAMS m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp))
            (za_wpost d (fst (deflateParams_core d level strategy)) (dparams_forced d level strategy)) m
            (fun v m' => v = wz (snd (deflateParams_core d level strategy) mod 2^64)
                         /\ DREP haI bsegs m' L (fst (deflateParams_core d level strategy))
                         /\ dout bsegs m' L rest0 (ds_strm (fst (deflateParams_core d level strategy))))).
End Stmt.
