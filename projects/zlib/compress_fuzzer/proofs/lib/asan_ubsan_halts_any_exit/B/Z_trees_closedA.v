(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the string-end bounds below USTACK_TOP). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 16 of its 18 lines of code are new or changed and 277 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface Z_trees_iface Z_defl_iface Z_trbtA_iface Z_trfbitsA Z_trinitA Z_trbtA23 Z_trfbA1 Z_trfbA_asm Z_trstoA1 Z_trstoA2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section CLOSED.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.
Let MCPY : memcpy_icontract RT e_asan_memcpy := rc_asan_memcpy RT RC.
Let SM1 : stack_malloc_contract RT 1 := rc_stack_malloc_1 RT RC.

Theorem tr_init_closedA : tr_init_cpsA RT.
Proof. exact (tr_init_proofA RT AF (init_block_proofA RT AF)). Qed.

Theorem tr_flush_bits_closedA : tr_flush_bits_stmtA RT.
Proof. exact (tr_flush_bits_specA RT AF). Qed.

Theorem tr_stored_block_closedA : tr_stored_block_cpsA RT.
Proof. exact (tr_stored_block_proofA RT AF MCPY). Qed.

Theorem tr_flush_block_closedA : tr_flush_block_cpsE RT.
Proof. exact (tr_flush_block_proofA RT AF SM1 tr_stored_block_closedA). Qed.

End CLOSED.
