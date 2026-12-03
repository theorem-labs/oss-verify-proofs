(* SPDX-License-Identifier: MIT *)
(** * GzDA.Hf_closed: row 5 closed with the kit's fill_window, _tr_flush_block and _tr_flush_bits *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_trees_iface Zg_defl_iface Zg_defl_closed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Stmt Hf_top.

Theorem deflate_huff_g : deflate_huff_stmtg.
Proof. exact (deflate_huff_specg fill_window_g tr_flush_block_g tr_flush_bits_g). Qed.
