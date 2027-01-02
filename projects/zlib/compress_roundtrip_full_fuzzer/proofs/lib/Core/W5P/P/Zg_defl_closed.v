(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5-carry r2 (unit-d): P/Zg_defl_closed.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_tr_stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_trees_closed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_sto.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_fw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_slow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma tr_stored_block_g : tr_stored_block_stmt.
Proof. exact tr_stored_block_spec. Qed.

Lemma tr_flush_bits_g : tr_flush_bits_stmt.
Proof. exact (proj1 (proj2 trees_closed_final)). Qed.

Lemma tr_flush_block_g : tr_flush_block_stmt.
Proof. exact (proj2 (proj2 trees_closed_final)). Qed.

Theorem fill_window_g : fill_window_stmtg.
Proof. exact (fill_window_specg adler32_g). Qed.

Theorem deflate_stored_g : deflate_stored_stmt.
Proof. exact (deflate_stored_spec tr_stored_block_g tr_flush_bits_g adler32_g). Qed.

Theorem deflate_slow_g : deflate_slow_stmtg.
Proof. exact (deflate_slow_specg fill_window_g tr_flush_block_g tr_flush_bits_g). Qed.

