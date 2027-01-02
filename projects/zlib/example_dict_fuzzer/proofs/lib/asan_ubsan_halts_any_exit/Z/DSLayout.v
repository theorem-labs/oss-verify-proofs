(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Record ds_ptrs : Type := DSP { p_strm : Z; p_window : Z; p_prev : Z; p_head : Z; p_pending_buf : Z }.

Definition dsl_SIZE : Z := 5952.

Definition dsl_vals (SL SD SB : Z) (ds : deflate_state) (p : ds_ptrs) (S : Z) : list Z := [
  p_strm p  ;
  ds_status ds  ;
  p_pending_buf p  ;
  ds_pending_buf_size ds  ;
  p_pending_buf p + ds_pending_out ds  ;
  ds_pending ds  ;
  ds_wrap ds  ;
  ds_gzhead ds  ;
  ds_gzindex ds  ;
  ds_method ds  ;
  ds_last_flush ds  ;
  ds_w_size ds  ;
  ds_w_bits ds  ;
  ds_w_mask ds  ;
  p_window p  ;
  ds_window_size ds  ;
  p_prev p  ;
  p_head p  ;
  ds_ins_h ds  ;
  ds_hash_size ds  ;
  ds_hash_bits ds  ;
  ds_hash_mask ds  ;
  ds_hash_shift ds  ;
  ds_block_start ds  ;
  ds_match_length ds  ;
  ds_prev_match ds  ;
  ds_match_available ds  ;
  ds_strstart ds  ;
  ds_match_start ds  ;
  ds_lookahead ds  ;
  ds_prev_length ds  ;
  ds_max_chain_length ds  ;
  ds_max_lazy_match ds  ;
  ds_level ds  ;
  ds_strategy ds  ;
  ds_good_match ds  ;
  ds_nice_match ds  ;
  S + 212  ;
  ds_l_max_code ds  ;
  SL  ;
  S + 2504  ;
  ds_d_max_code ds  ;
  SD  ;
  S + 2748  ;
  ds_bl_max_code ds  ;
  SB  ;
  ds_heap_len ds  ;
  ds_heap_max ds  ;
  p_pending_buf p + ds_lit_bufsize ds  ;
  ds_lit_bufsize ds  ;
  ds_sym_next ds  ;
  ds_sym_end ds  ;
  ds_opt_len ds  ;
  ds_static_len ds  ;
  ds_matches ds  ;
  ds_insert ds  ;
  ds_bi_buf ds  ;
  ds_bi_valid ds  ;
  ds_high_water ds  ].

Section WithImage.
Variables SL SD SB : Z.
End WithImage.
