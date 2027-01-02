(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; some files that nothing here uses are no longer loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_trees_iface Zp_defl_iface Zp_tr_fbubsan Zp_trees_closed
     Zg_adler32_iface Zgp_defl_iface Zg_fast_fe Zgp_defl_iface2 Zgp_fw Zgp_slow Zgp_fast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Zg_adler32.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma adler32_g : adler32_stmt.
Proof. exact Zg_adler32.adler32_g. Qed.

Lemma tr_flush_bits_g : tr_flush_bits_stmt.
Proof. exact tr_flush_bits_closed. Qed.

Lemma tr_flush_block_gE : tr_flush_block_stmtE.
Proof.
  unfold tr_flush_block_stmtE. intros until m. intros DR MI RC STK LO AL BEL BI FBS FE.
  apply (tr_flush_block_finalU L s buf len last lo); try assumption. exact (flush_ubsan_facts s last FE buf len).
Qed.

Theorem fill_window_g : fill_window_stmtg.
Proof. exact (fill_window_specg adler32_g). Qed.

Theorem deflate_slow_g : deflate_slow_stmtg.
Proof. exact (deflate_slow_specg fill_window_g tr_flush_block_gE tr_flush_bits_g). Qed.

Theorem deflate_fast_g : deflate_fast_stmtg.
Proof. exact (deflate_fast_specg fill_window_g tr_flush_block_gE tr_flush_bits_g). Qed.
