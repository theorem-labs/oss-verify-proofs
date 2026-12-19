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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe Trees SendModel FillWinModel RefDeflFastM RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZAp_env Zp_dimgA Zp_trees_iface Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Export Zg_adler32_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition za_slow_costg (L : dlay) (la ai : Z) : Z := 3 * ((3 * dl_lb L + 3 * (la + ai)) / (3 * (dl_lb L - 1))) + 6.
Definition ZA_SLOW_COSTG (L : dlay) (d : deflate_state) : Z := za_slow_costg L (ds_lookahead d) (cs_avail_in (ds_strm d)).
Definition ZA_DEFL_COSTG (L : dlay) (d : deflate_state) : Z := za_slow_costg L (ds_lookahead d) (cs_avail_in (ds_strm d)).

Section Stmts.
Variable RT : rt_sig.

Definition fill_window_cpsG : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (d : deflate_state) (inp : list Z) (nout lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DREP haI bsegs m L d -> din bsegs m L inp -> din_tie inp d ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_FW_STACK <= bv_unsigned sp -> ZA_FW_COST <= rt_credit RT Σ ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) nout lo -> (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp)) ->
  fw_wf (dl_ws L) (dl_hs L) d -> ds_wrap d <> 2 -> cs_avail_in (ds_strm d) < 2^31 ->
  - 2 ^ 62 <= ds_block_start d < 2 ^ 62 ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_FILL_WINDOW m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (fw_W L lo (bv_unsigned sp)) ZA_FW_COST m
            (fun _ m' => ReturnFrame.window (fun next => DREP haI bsegs m' L next) None (fill_window d))).

Definition deflate_slow_cpsG : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> a1 = wz flush -> tp = wz TP_A ->
  DREP haI bsegs m L d -> din bsegs m L inp -> din_tie inp d -> dout bsegs m L rest0 (ds_strm d) ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_SLOW_STACK <= bv_unsigned sp -> ZA_SLOW_COSTG L d <= rt_credit RT Σ ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  slow_safe d flush -> 0 <= flush <= 5 ->
  ds_w_size d = dl_ws L -> ds_hash_size d = dl_hs L -> ds_lit_bufsize d = dl_lb L -> ds_sym_end d = 3 * (dl_lb L - 1) -> ds_wrap d <> 2 ->
  cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_slow d flush)))) <= length rest0)%nat ->
  sbs_ok (lz_fuel d) d flush -> slow_fe d flush ->
  - 2 <= ds_wrap d <= 2 ->
  ds_wrap d <> 0 ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE_SLOW m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp)) (ZA_SLOW_COSTG L d) m
            (fun v m' => v = ReturnFrame.status bs_code (deflate_slow d flush) /\
               ReturnFrame.block (fun next => DREP haI bsegs m' L next)
                 (fun next => dout bsegs m' L rest0 (ds_strm next)) None (deflate_slow d flush))).

End Stmts.
