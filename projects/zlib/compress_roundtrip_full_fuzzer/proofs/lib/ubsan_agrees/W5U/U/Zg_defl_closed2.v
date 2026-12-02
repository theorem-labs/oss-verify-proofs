(* w5u-carry (       ): U/Zg_defl_closed2.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_adler32_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_fast_fe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_defl_iface2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_defl_closed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_defl2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
Ltac2 kr_t_Zg_defl_closed2 () := "C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Zg_fastBdeflate_fast_specgC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U>Zg_defl_closed=fill_window_gC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U>Zg_defl_closedAtr_flush_block_gEC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U>Zg_defl_closed?tr_flush_bits_gC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U8Zg_defl2Adeflate_in_specg2C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U>Zg_defl_closed@deflate_stored_gc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U?Zg_defl_closed2>deflate_fast_gC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U>Zg_defl_closed>deflate_slow_g".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem deflate_fast_g : deflate_fast_stmtg.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_closed2 ()) [] "p;3g0000j30Tg001Yg003Dg005330o"). Qed.

Theorem deflate_in_g2 : deflate_in_stmtg2.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_defl_closed2 ()) [] "p;4g006`j40Tg008Ig00:7g00;dg0053C0o"). Qed.
