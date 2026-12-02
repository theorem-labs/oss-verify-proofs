(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep Zgp_dinit_model2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zgp_dinit_iface2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zp_dimgA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZGp_drep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Notation eff_level := P.Zgp_dinit_iface2.eff_level.
Notation eff_wbits := P.Zgp_dinit_iface2.eff_wbits.
Notation dinit2_L := P.Zgp_dinit_iface2.dinit2_L.

Definition ZA_DEFLATEINIT2_ : Z := 0x85a5c.

Definition ZA_DINIT2G_COST (wb ml : Z) : Z :=
  mcost 5968 + mcost (2 * Z.shiftl 1 wb) + mcost (2 * Z.shiftl 1 wb) + mcost (2 * Z.shiftl 1 (ml + 7)) + mcost (Z.shiftl 1 (ml + 6) * 4) + 16.

Section ApiG2.
Variable RT : rt_sig.

Definition deflateInit2_cpsG2 (lva wba ml st V : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wint lva -> a2 = wint 8 -> a3 = wint wba -> a4 = wint ml -> a5 = wint st -> a6 = wz V -> a7 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> LIB_A m ->
  ro_cells bsegs m V [C1 (Z_to_bv 8 49)] -> acc bsegs m V 1 ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZA_DINIT2G_COST (eff_wbits wba) ml <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_DEFLATEINIT2_ m)))
    (fun c => exists (Σ' : rts RT) (As Aw Ap Ah Ab : Z) (G : N -> Z -> Z),
       let L := dinit2_L S As Aw Ap Ah Ab (eff_wbits wba) ml in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ rw_cells bsegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
         /\ DREPq haI bsegs m' L (dinit2G_of G (eff_wbits wba) ml (eff_level lva) st) zsG) c
       /\ rt_live RT Σ' = dchunks L ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_credit RT Σ - ZA_DINIT2G_COST (eff_wbits wba) ml <= rt_credit RT Σ').

End ApiG2.
