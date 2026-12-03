(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import RT_iface Z_trees_iface Z_defl_iface Z_trbtA_iface Z_trfbitsA Z_trinitA Z_trbtA23 Z_trfbA1 Z_trfbA_asm Z_trstoA1 Z_trstoA2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_trees_closedA () := "C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trinitAAinit_block_proofAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trinitA>tr_init_proofAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:Z_trfbitsACtr_flush_bits_specAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trbtA23Abuild_tree_proofAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9Z_trstoA2Ftr_stored_block_proofAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_trfbA_asmEtr_flush_block_proofAc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Z_trees_closedAGtr_stored_block_closedA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section CLOSED.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.
Let MCPY : memcpy_icontract RT e_asan_memcpy := rc_asan_memcpy RT RC.
Let SM1 : stack_malloc_contract RT 1 := rc_stack_malloc_1 RT RC.

Theorem tr_init_closedA : tr_init_cpsA RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_trees_closedA ()) ["CLOSED"] "p;2p;3g0000j21Tg001]j30Tp,2RTR0p,2AFR1110130o"). Qed.

Theorem tr_flush_bits_closedA : tr_flush_bits_stmtA RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_trees_closedA ()) ["CLOSED"] "p;2g003Gj20Tp,2RTp,2AF'0o"). Qed.

Theorem init_block_closedA : init_block_cpsA RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_trees_closedA ()) ["CLOSED"] "p;2g0000j20Tp,2RTp,2AF'0o"). Qed.

Theorem build_tree_closedA : build_tree_cpsA RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_trees_closedA ()) ["CLOSED"] "p;3g0057j30Tp,2RTp,2AFp,3SM130o"). Qed.

Theorem tr_stored_block_closedA : tr_stored_block_cpsA RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_trees_closedA ()) ["CLOSED"] "p;3g006dj30Tp,2RTp,2AFp,4MCPY30o"). Qed.

Theorem tr_flush_block_closedA : tr_flush_block_cpsE RT.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_trees_closedA ()) ["CLOSED"] "p;4g008Vj40Tp,2RTp,2AFp,3SM1g00:IC0o"). Qed.

End CLOSED.
