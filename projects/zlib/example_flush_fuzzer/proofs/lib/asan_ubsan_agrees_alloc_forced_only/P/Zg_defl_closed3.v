(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_trees_iface Z_defl_iface
     Zg_adler32_iface Zg_defl_iface Zg_defl_iface2 Zg_defl_closed Zg_fast Zg_defl2 Zg_defl_closed2 Zg_defl_iface3 Zg_defl3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem deflate_in_g3 : deflate_in_stmtg3.
Proof. exact (deflate_in_specg3 deflate_stored_g deflate_fast_g deflate_slow_g tr_flush_bits_g tr_stored_block_g). Qed.
