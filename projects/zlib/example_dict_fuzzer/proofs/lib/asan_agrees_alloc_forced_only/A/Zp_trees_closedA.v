(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface Zp_trees_iface Zp_trbtA_iface Zp_trfbitsA Zp_trinitA Zp_trbtA23 Zp_trfbA1 Zp_trfbA_asm Zp_trstoA1 Zp_trstoA2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section CLOSED.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.
Let MCPY : memcpy_icontract RT e_asan_memcpy := rc_asan_memcpy RT RC.
Let MSET : memset_icontract RT e_asan_memset := rc_asan_memset RT RC.
Let SM1 : stack_malloc_contract RT 1 := rc_stack_malloc_1 RT RC.

Theorem tr_init_closedA : tr_init_cpsA RT.
Proof. exact (tr_init_proofA RT AF (init_block_proofA RT AF MSET)). Qed.

Theorem tr_flush_bits_closedA : tr_flush_bits_stmtA RT.
Proof. exact (tr_flush_bits_specA RT AF). Qed.

Theorem tr_stored_block_closedA : tr_stored_block_cpsA RT.
Proof. exact (tr_stored_block_proofA RT AF MCPY). Qed.

Theorem tr_flush_block_closedA : tr_flush_block_cpsA RT.
Proof. exact (tr_flush_block_proofA RT AF SM1 MSET tr_stored_block_closedA). Qed.

End CLOSED.
