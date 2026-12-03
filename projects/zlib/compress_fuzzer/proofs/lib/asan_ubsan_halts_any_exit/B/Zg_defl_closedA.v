(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_lift.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 24 of its 30 lines of code are new or changed and 496 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit Z_trees_iface Z_defl_iface Z_trees_closedA Z_flushpendA2
  Zg_adler32_ifaceA Zg_adler32A Zg_defl_ifaceA Zg_readbufA Zg_fwA Zg_slowA Zg_stoA Zg_deflA.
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

End CLOSED.
