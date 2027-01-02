(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D6.Dp6_closedGU - deflate() at the UBSan RT image at every deflateInit2 geometry, every flush, strategy and
    wrapper, with every callee given: the U twin of plain                     (            ), written BY HAND because
    the U callee proofs carry other names (                  , M0J (b)).  The callees, all at G at U:
    - deflate_stored: W5H/U/Zg_stoG.deflate_stored_specG over W5V/U Z_tr_storedG / Z_tr_bitsG and adler32;
    - deflate_fast / deflate_slow: W5H/U/Zg_geomTops.deflate_fast_closedG / deflate_slow_closedG;
    - deflate_huff / deflate_rle: W5V/U Hf_topG / Rl_topG over W5H/U/Zg_fwG.fill_window_specgG and
      W5H/U/Zg_geomTops.tr_flush_block_closedEG;
    - _tr_flush_bits: W5V/U/Z_tr_bitsG; _tr_align: W5V/U/DA_TrAlignG.
    Every proof here is a closed application (Qed); the units are in the callee texts.  NEW. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Zg_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Z_tr_bitsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Z_tr_storedG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.DA_TrAlignG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5H.U.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5H.U.Zg_fwG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5H.U.Zg_stoG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5H.U.Zg_geomTops.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Hf_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Rl_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Hf_topG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Rl_topG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Dp6_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5V.U.Dp6_topG.


Theorem deflate_huff_gG :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Hf_stmtG.deflate_huff_stmtgG.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Hf_topG.deflate_huff_specgG
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5H.U.Zg_fwG.fill_window_specgG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Zg_adler32.adler32_g)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5H.U.Zg_geomTops.tr_flush_block_closedEG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Z_tr_bitsG.tr_flush_bits_specG). Qed.

Theorem deflate_rle_gG :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Rl_stmtG.deflate_rle_stmtgG.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Rl_topG.deflate_rle_specgG
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5H.U.Zg_fwG.fill_window_specgG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Zg_adler32.adler32_g)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5H.U.Zg_geomTops.tr_flush_block_closedEG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Z_tr_bitsG.tr_flush_bits_specG). Qed.

Theorem deflate_stored_gG : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5H.U.Z_defl_ifaceGw.deflate_stored_stmtG.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5H.U.Zg_stoG.deflate_stored_specG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Z_tr_storedG.tr_stored_block_specG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Z_tr_bitsG.tr_flush_bits_specG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Zg_adler32.adler32_g). Qed.

(** deflate() at every geometry, every flush, strategy and wrapper, closed over the U callees *)
Theorem deflate_in_gG : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Dp6_stmtG.deflate_in_stmtG.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Dp6_topG.deflate_in_specG
    deflate_stored_gG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5H.U.Zg_geomTops.deflate_fast_closedG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5H.U.Zg_geomTops.deflate_slow_closedG
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.Z_tr_bitsG.tr_flush_bits_specG
           deflate_huff_gG deflate_rle_gG
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5V.U.DA_TrAlignG.tr_align_gG).
Qed.
