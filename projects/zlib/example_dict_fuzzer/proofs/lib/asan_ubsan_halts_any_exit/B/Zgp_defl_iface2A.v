(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zgp_defl_path2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe Trees SendModel FillWinModel RefDeflFastM RefDeflFast6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZAp_env Zp_dimgA Zp_trees_iface Zp_defl_iface Zg_fast_fe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Export Zgp_defl_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation defl_pathg2 := OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Zgp_defl_path2.defl_pathg2.

Definition ZA_DEFLATE_FAST : Z := 0x8fa10.

Definition ZA_FAST_STACK : Z := 1536 + RT_STACK.

Definition ZA_FAST_COSTG (L : dlay) (d : deflate_state) : Z := za_slow_costg L (ds_lookahead d) (cs_avail_in (ds_strm d)).

Lemma ZA_FAST_COSTG_eq : forall L d, ZA_FAST_COSTG L d = ZA_DEFL_COSTG L d.
Proof. reflexivity. Qed.

Section Stmts2.
Variable RT : rt_sig.

Definition deflate_fast_cpsG : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> a1 = wz flush -> tp = wz TP_A ->
  DREP haI bsegs m L d -> din bsegs m L inp -> din_tie inp d -> dout bsegs m L rest0 (ds_strm d) ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_FAST_STACK <= bv_unsigned sp -> ZA_FAST_COSTG L d <= rt_credit RT Σ ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  fast_safe d flush -> fbs_ok (lz_fuel d) d flush -> fast_fe d flush -> 0 <= flush <= 5 ->
  ds_w_size d = dl_ws L -> ds_hash_size d = dl_hs L -> ds_lit_bufsize d = dl_lb L -> ds_sym_end d = 3 * (dl_lb L - 1) -> ds_wrap d <> 2 ->
  cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_fast d flush)))) <= length rest0)%nat ->
  - 2 <= ds_wrap d <= 2 ->
  ds_wrap d <> 0 ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE_FAST m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp)) (ZA_FAST_COSTG L d) m
            (fun v m' => v = ReturnFrame.status bs_code (deflate_fast d flush) /\
               ReturnFrame.block (fun next => DREP haI bsegs m' L next)
                 (fun next => dout bsegs m' L rest0 (ds_strm next)) None (deflate_fast d flush))).

Definition deflate_in_cpsG2 : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz flush -> tp = wz TP_A ->
  DREP haI bsegs m L d -> din bsegs m L inp -> dout bsegs m L rest0 (ds_strm d) ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_DEFL_STACK <= bv_unsigned sp -> ZA_DEFL_COSTG L d <= rt_credit RT Σ ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK) -> ds_sym_end d = 3 * (dl_lb L - 1) -> 0 <= ds_lookahead d ->
  defl_pathg2 inp flush (deflate_core d flush) (dl_ws L) (dl_hs L) (dl_lb L) d ->
  (length (cs_out_rev (ds_strm (fst (deflate_core d flush)))) <= length rest0)%nat ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp)) (ZA_DEFL_COSTG L d) m
            (fun v m' => v = wz (snd (deflate_core d flush) mod 2^64)
                         /\ DREP haI bsegs m' L (fst (deflate_core d flush)) /\ dout bsegs m' L rest0 (ds_strm (fst (deflate_core d flush))))).

End Stmts2.
