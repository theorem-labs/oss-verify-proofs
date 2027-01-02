(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_geomTops.v md5                                 ; module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(** * W5R.P.Zg_geomTops — the deflate_slow and deflate_fast machine walks at every deflateInit2 geometry, CLOSED
      (mmap-port           ; geometry pin, the assembly).         's 26 accepted geometry units (GEO-LEDGER-0526,
      184d7881) give every premise of [deflate_slow_specgG_of] / [deflate_fast_specgG_of] (the two _dist premises close
      by their [_of] lemmas); the three callee contracts come from the frozen kit: fill_window ([Zg_fwG] over
      adler32), _tr_flush_block ([Z_tr_fb11G] under [Z_tr_bt19G]'s build_tree) and _tr_flush_bits ([Z_tr_bitsG]).
      No premise is left.  NEW. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_bitsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_bt19G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_fb11G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_fwG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_slow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.ZGS_slowW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_fast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.ZGS_fastW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slow_litG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slow_litTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5G.P.Zg_slow_fillG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slow_miscG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slow_fbAG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slow_fbBG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slow_fbCG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_slow_fbDG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slow_dist1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slow_hashG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slow_dist2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slowG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_slow_distG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5G.P.Zg_slowG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_fast_tailG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_fast_litG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_fast_fbAG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_fast_fbBG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_fast_fbCG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5G.P.Zg_fast_fillG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_fast_dist1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_fast_dist2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_fast_hashG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_fast_insG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Zg_fast_distG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5G.P.Zg_fastG.


Definition slow_distG_c : slow_dist_stmtG :=
  Z_slow_distG.slow_distG_of Z_slow_dist1G.slow_tdist1G Z_slow_dist2G.slow_tdist2G
    Z_slow_dist2G.slow_insG Z_slow_dist2G.slow_dexitG.

Definition fast_distG_c : fast_dist_stmtG :=
  Zg_fast_distG.fast_distG_of Zg_fast_dist1G.fast_tdist1G Zg_fast_dist2G.fast_tdist2G
    Zg_fast_insG.fast_noinsG Zg_fast_insG.fast_insbrG.

Definition deflate_slow_specG_c : deflate_slow_specG_stmt :=
  Zg_slowG.deflate_slow_specgG_of
    Z_slow_litG.slow_tlitG Z_slow_litTG.slow_tlitTG Zg_slow_fillG.slow_fillgG
    Z_slow_miscG.slow_availG Z_slow_miscG.slow_ltailG Z_slow_miscG.slow_aexitG Z_slow_miscG.slow_fin14G
    Z_slow_miscG.slow_decideG
    Z_slow_fbAG.slow_fbAG Z_slow_fbBG.slow_fbBG Z_slow_fbCG.slow_fbCG Zg_slow_fbDG.slow_fbDG
    Z_slow_hashG.slow_hashG Z_slow_hashG.slow_lmG slow_distG_c Z_slowG.slow_tail1G.

Definition deflate_fast_specG_c : deflate_fast_specG_stmt :=
  Zg_fastG.deflate_fast_specgG_of
    Zg_fast_fbAG.fast_fbAG Zg_fast_fbBG.fast_fbBG Zg_fast_fbCG.fast_fbCG Zg_fast_fillG.fast_fillG
    Zg_fast_hashG.fast_hashG Zg_fast_hashG.fast_mtestG Zg_fast_hashG.fast_lmG Zg_fast_litG.fast_litG
    Zg_fast_tailG.fast_aexitG Zg_fast_tailG.fast_tail1G Zg_fast_tailG.fast_symCG Zg_fast_tailG.fast_finB14G
    Zg_fast_tailG.fast_finCG fast_distG_c.

(** The two machine walks at every geometry, closed over the frozen kit's callee contracts. *)
Definition deflate_slow_closedG : deflate_slow_stmtgG :=
  deflate_slow_specG_c (fill_window_specgG adler32_g) (tr_flush_block_specG build_tree_specG) tr_flush_bits_specG.

Definition deflate_fast_closedG : deflate_fast_stmtgG :=
  deflate_fast_specG_c (fill_window_specgG adler32_g) (tr_flush_block_specG build_tree_specG) tr_flush_bits_specG.
