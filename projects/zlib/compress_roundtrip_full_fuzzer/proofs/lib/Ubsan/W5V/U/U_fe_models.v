(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.U_fe_models — the U-only path facts of deflate_huff / deflate_rle, GzUW's (                  , roots step 2;
                 my HR_fe is DROPPED for GzUW's UW_Hf_fe / UW_Rl_fe).

    [huff_fe] / [rle_fe] (fb_entry at every flush site, the twins of U deflate_fast's [fast_fe]) are GzUW.UW_Hf_fe /
    GzUW.UW_Rl_fe, pure (Z + GzDA only), Exported as they are.  [bs_rng] / [hbs_ok] / [rbs_ok] (block_start in range at
    every trip and fill, the twins of [fbs_ok] / [sbs_ok]) are pure Fixpoints that live in GzUW.UW_DA_Stmt, an image
    file whose statements would shadow mine: Required WITHOUT Import and named by notations, so they are the same
    constants GzUW's discharges prove ([UW_Br_hrbs.hbs_ok_intro], [UW_Rl_safe.rbs_ok_intro], [UW_Hf_feI]).  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Ubsan.GzUW.UW_Hf_fe Ubsan.GzUW.UW_Rl_fe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.GzUW.UW_DA_Stmt.

Notation bs_rng := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.GzUW.UW_DA_Stmt.bs_rng.
Notation hbs_ok := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.GzUW.UW_DA_Stmt.hbs_ok.
Notation rbs_ok := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.GzUW.UW_DA_Stmt.rbs_ok.
