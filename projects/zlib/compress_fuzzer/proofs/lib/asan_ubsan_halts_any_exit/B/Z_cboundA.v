(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/I_amemcpyw2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 24 of its 38 lines of code are new or changed and 138 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface Deflate ZApiInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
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
  (* c43, 1.4 compressBound (0x85858): srl a1,12; srl a2,14; srl a3,25; add; add; add; addi 13;
     sltu a0,a1,a0 (bound < n); neg; or; ret: the saturating bound | -(bound <u n); the model is sat_bound64 *)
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
