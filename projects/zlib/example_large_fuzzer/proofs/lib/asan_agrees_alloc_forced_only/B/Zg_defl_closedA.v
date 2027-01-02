(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported from A/Zg_defl_closedA.v to the ASan + UBSan build. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit Z_trees_iface Z_defl_iface Z_trees_closedA Z_flushpendA2
  Zg_adler32_ifaceA Zg_adler32A Zg_defl_ifaceA Zg_readbufA Zg_fwA Zg_slowA Zg_stoA Zg_deflA Zg_deflLA.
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

Theorem flush_pending_closedG : flush_pending_cpsA RT.
Proof. exact (flush_pending_proofA RT AF (tr_flush_bits_closedA RT RC) MCPY). Qed.

Theorem fill_window_closedG : fill_window_cpsG RT.
Proof. exact (fill_window_proofG RT AF MCPY MSET adler32_gA). Qed.

Theorem read_buf_out_closedG : read_buf_out_cpsB RT.
Proof. exact (read_buf_out_proofB RT AF adler32_gA MCPY). Qed.

Theorem read_buf_win_closedG : read_buf_win_cpsB RT.
Proof. exact (read_buf_win_proofB RT AF adler32_gA MCPY). Qed.

Theorem deflate_stored_closedG : deflate_stored_cpsA RT.
Proof. exact (deflate_stored_proofB RT AF tr_stored_block_closedG flush_pending_closedG MCPY read_buf_out_closedG read_buf_win_closedG). Qed.

Theorem deflate_slow_closedG : deflate_slow_cpsG RT.
Proof. exact (deflate_slow_proofG RT AF fill_window_closedG (tr_flush_block_closedA RT RC) flush_pending_closedG). Qed.

(* large B: deflate() over large's own 1.4 defl_pathg (B/Zg_deflLA), as A/Zg_defl_closedA.v does for large A *)
Theorem deflate_in_closedG : deflate_in_cpsG RT.
Proof. exact (deflate_in_proofG RT AF flush_pending_closedG deflate_stored_closedG deflate_slow_closedG). Qed.

Theorem defl_general_closedA : fill_window_cpsG RT /\ deflate_stored_cpsA RT /\ deflate_slow_cpsG RT /\ deflate_in_cpsG RT.
Proof. exact (conj fill_window_closedG (conj deflate_stored_closedG (conj deflate_slow_closedG deflate_in_closedG))). Qed.

End CLOSED.
