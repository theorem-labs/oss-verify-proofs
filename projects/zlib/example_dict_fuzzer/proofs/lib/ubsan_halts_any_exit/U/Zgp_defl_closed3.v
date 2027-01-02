(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_trees_iface Zp_defl_iface Zp_trees_closed
     Zg_adler32_iface Zgp_defl_iface Zg_fast_fe Zgp_hr_fe Zgp_defl_iface2 Zgp_defl_iface3 Zgp_fw Zgp_slow Zgp_fast Zgp_huff Zgp_rle Zgp_defl3 Zgp_defl_closed2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem deflate_huff_g : deflate_huff_stmtg.
Proof. exact (deflate_huff_specg fill_window_g tr_flush_block_gE tr_flush_bits_g). Qed.

Theorem deflate_rle_g : deflate_rle_stmtg.
Proof. exact (deflate_rle_specg fill_window_g tr_flush_block_gE tr_flush_bits_g). Qed.

Theorem deflate_in_g3 : deflate_in_stmtg3.
Proof. exact (deflate_in_specg3 deflate_fast_g deflate_slow_g deflate_huff_g deflate_rle_g tr_flush_bits_g). Qed.
