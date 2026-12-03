(** * ZL2D6.Dp6_closedG — row D6 closed at every deflateInit2 geometry: deflate() at every flush 0..5, strategy 0..4
    and wrapper (raw, zlib, gzip), [Dp6_stmtG.deflate_in_stmtG] with every callee closed
    (                       ; live ZL2D6.Hf_closed / Rl_closed / Dp6_closed in one file)

    The callees, all at G: deflate_stored / deflate_fast / deflate_slow from the W5G at G kit ([Zg_stoG],
    [Zg_geomTops.deflate_fast_closedG] / [deflate_slow_closedG], mmap-port's geometry tops with the wrap-2 edits);
    fill_window ([Zg_fwG] over adler32), _tr_flush_block ([Z_tr_fb11G] under [Z_tr_bt19G]'s build_tree) and
    _tr_flush_bits ([Z_tr_bitsG]) from mmap-port's frozen kit; deflate_huff / deflate_rle from [Hf_topG] / [Rl_topG];
    _tr_stored_block ([Z_tr_storedG]); _tr_align ([DA_TrAlignG]).  NEW. *)

From Stdlib Require Import ZArith.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zg_adler32_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Zg_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5G.P.Z_defl_ifaceGw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_tr_bitsG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_tr_bt19G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_tr_fb11G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_tr_storedG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5G.P.Zg_fwG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5G.P.Zg_stoG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5G.P.Zg_geomTops.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Hf_stmtG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Rl_stmtG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Hf_topG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Rl_topG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D3.Fl_stmtG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D3.DA_TrAlignG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Dp6_stmtG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2D6.Dp6_topG.

Theorem deflate_huff_gG : deflate_huff_stmtgG.
Proof. exact (deflate_huff_specgG (fill_window_specgG adler32_g) (tr_flush_block_specG build_tree_specG) tr_flush_bits_specG). Qed.

Theorem deflate_rle_gG : deflate_rle_stmtgG.
Proof. exact (deflate_rle_specgG (fill_window_specgG adler32_g) (tr_flush_block_specG build_tree_specG) tr_flush_bits_specG). Qed.

Theorem deflate_stored_gG : deflate_stored_stmtG.
Proof. exact (deflate_stored_specG tr_stored_block_specG tr_flush_bits_specG adler32_g). Qed.

(** deflate() at every geometry, every flush, strategy and wrapper, closed *)
Theorem deflate_in_gG : deflate_in_stmtG.
Proof.
  exact (deflate_in_specG deflate_stored_gG deflate_fast_closedG deflate_slow_closedG tr_flush_bits_specG
           deflate_huff_gG deflate_rle_gG tr_align_gG).
Qed.
