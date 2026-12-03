(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface Deflate ZApiInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).
Local Transparent the_zapi.

Theorem compressBound_proofA : compressBound_stmtA.
Proof.
  unfold compressBound_stmtA. intros until n. intros Hn -> MI. unfold e_compressBound.
  do 11 zstep.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  intros Hb.
  assert (RB : 0 <= n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13 < 18446744073709551616)
    by (rewrite !Z.shiftr_div_pow2 by lia; lia).
  rewrite (Z.mod_small _ _ RB).
  replace (n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13 <? n) with false
    by (symmetry; apply Z.ltb_ge; rewrite !Z.shiftr_div_pow2 by lia; lia).
  change ((0 + - Z.b2z false) mod 18446744073709551616) with 0. rewrite Z.lor_0_l.
  cbn [z_bound the_zapi zinst]. unfold compressBound_m, sat_bound64.
  rewrite wrap64_id by (rewrite !Z.shiftr_div_pow2 by lia; lia).
  replace (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 <? n) with false
    by (symmetry; apply Z.ltb_ge; rewrite !Z.shiftr_div_pow2 by lia; lia).
  f_equal; lia.
Qed.
