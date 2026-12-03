(* w5-carry r2 (unit-d): P/Zg_defl_closed.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_tr_stored.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_trees_closed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_adler32_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_sto.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_fw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_slow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_defl.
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

