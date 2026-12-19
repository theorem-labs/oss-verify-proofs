(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_closed.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)


From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.Contracts.Adler Require SourceAsan.
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_trees_iface Z_defl_iface Z_tr_stored Z_trees_closed
     Zg_adler32_iface Zg_defl_iface Zg_sto Zg_fw Zg_slow Zg_defl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma tr_stored_block_g : tr_stored_block_stmt.
Proof. exact tr_stored_block_spec. Qed.

Lemma tr_flush_bits_g : tr_flush_bits_stmt.
Proof. exact (proj1 (proj2 trees_closed_final)). Qed.

Lemma tr_flush_block_g : tr_flush_block_stmt.
Proof. exact (proj2 (proj2 trees_closed_final)). Qed.

Theorem fill_window_g : fill_window_stmtg.
Proof. exact (fill_window_specg SourceAsan.adler32_g). Qed.

Theorem deflate_stored_g : deflate_stored_stmt.
Proof. exact (deflate_stored_spec tr_stored_block_g tr_flush_bits_g SourceAsan.adler32_g). Qed.

Theorem deflate_slow_g : deflate_slow_stmtg.
Proof. exact (deflate_slow_specg fill_window_g tr_flush_block_g tr_flush_bits_g). Qed.

