(* SPDX-License-Identifier: MIT *)
(** * GzDA.Rl_closed: row 6 closed with the kit's fill_window, _tr_flush_block and _tr_flush_bits *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_trees_iface Zg_defl_iface Zg_defl_closed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Stmt Rl_top.

Theorem deflate_rle_g : deflate_rle_stmtg.
Proof. exact (deflate_rle_specg fill_window_g tr_flush_block_g tr_flush_bits_g). Qed.
