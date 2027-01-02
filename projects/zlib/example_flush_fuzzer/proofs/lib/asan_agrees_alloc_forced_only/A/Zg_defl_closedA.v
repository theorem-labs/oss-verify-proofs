(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Adler Require Asan.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs Zlib_iface ZA_kit Z_trees_iface Z_defl_iface Z_trees_closedA Z_flushpendA2
  Zg_adler32_ifaceA Zg_defl_ifaceA Zg_stoA Zg_fwA Zg_slowA Zg_deflA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CLOSED.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.
Let MCPY : memcpy_icontract RT e_asan_memcpy := rc_asan_memcpy RT RC.
Let MSET : memset_icontract RT e_asan_memset := rc_asan_memset RT RC.

Theorem tr_stored_block_closedG : tr_stored_block_cpsAg RT.
Proof. exact (tr_stored_block_closedA RT RC). Qed.

Theorem deflate_stored_closedG : deflate_stored_cpsA RT.
Proof. exact (deflate_stored_proofA RT AF tr_stored_block_closedG (tr_flush_bits_closedA RT RC) MCPY Asan.adler32_gA). Qed.

Theorem fill_window_closedG : fill_window_cpsG RT.
Proof. exact (fill_window_proofG RT AF MCPY MSET Asan.adler32_gA). Qed.

Theorem deflate_slow_closedG : deflate_slow_cpsG RT.
Proof. exact (deflate_slow_proofG RT AF fill_window_closedG (tr_flush_block_closedA RT RC) (tr_flush_bits_closedA RT RC) MCPY). Qed.

Theorem flush_pending_closedG : flush_pending_cpsA RT.
Proof. exact (flush_pending_proofA RT AF (tr_flush_bits_closedA RT RC) MCPY). Qed.

End CLOSED.
