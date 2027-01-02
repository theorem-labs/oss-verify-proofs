(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2027-01: the licence lines above are added from the deleted file
   projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Z_trees_closed.v,
   SHA-256 f28f2bb5e3db6192234dd96bd3b88d00a2497723803b53892343bfa2d0baaab2, with the same code but for load lines. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Z_trees_iface Z_tr_bt_iface Z_tr_bits Z_tr_init Z_tr_fb11 Z_tr_bt19.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition tr_init_closed : tr_init_stmt := tr_init_spec.
Definition tr_flush_bits_closed : tr_flush_bits_stmt := tr_flush_bits_spec.
Definition tr_flush_block_closed : build_tree_stmt -> tr_flush_block_stmt := tr_flush_block_spec.

Theorem trees_closed : build_tree_stmt -> tr_init_stmt /\ tr_flush_bits_stmt /\ tr_flush_block_stmt.
Proof. intros BT. split; [exact tr_init_spec|]. split; [exact tr_flush_bits_spec| exact (tr_flush_block_spec BT)]. Qed.

(* [comment removed for export] *)
Definition build_tree_closed : build_tree_stmt := build_tree_spec.
Definition tr_flush_block_final : tr_flush_block_stmt := tr_flush_block_closed build_tree_spec.
Theorem trees_closed_final : tr_init_stmt /\ tr_flush_bits_stmt /\ tr_flush_block_stmt.
Proof. exact (trees_closed build_tree_closed). Qed.
