(* SPDX-License-Identifier: MIT *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Stream Require Private Buffers Segment.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zf_zriAF_frame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate ZApiInst ZSyncRel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit Zlib_iface Zh_kit ZA_kit ZA_env ZA_ienv Z_zriAF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section Stmts.
Variable RT : rt_sig.

Definition inflateInit_cpsF : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz A_ZVERSION -> a2 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  (exists ras, In (ZA_IINIT_RA :: ras) SITE_TRACES /\ za_chain m sp s0 ras) ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> ZA_IINIT_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflateInit_ m)))
    (fun c => exists (Σ' : rts RT) (As : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ Buffers.start (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1 p2))
             (Private.shadow in_live zr_iAF zr_iAF_frame S (i_chunks None As) zi_init) m' ni ai no ao) c
       /\ rt_live RT Σ' = i_chunks None As ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_credit RT Σ - ZA_IINIT_COST <= rt_credit RT Σ').
End Stmts.
