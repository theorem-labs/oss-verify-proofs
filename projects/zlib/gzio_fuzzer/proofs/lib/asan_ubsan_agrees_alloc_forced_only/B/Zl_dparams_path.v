(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_defl_iface.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 33 lines of code are new or changed and 42 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zl_dparams_path.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe DeflateParams.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_path Zg_defl_path.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition dparams_lv (level strategy : Z) (R : deflate_state * Z) (X : deflate_state) : Prop :=
  0 <= ds_level X <= 9 /\ 0 <= ds_matches X < 2^31
  /\ (ds_level X = level -> R = (set_strategy X strategy, 0))
  /\ (ds_level X <> level ->
      (ds_level X = 0 -> ds_matches X <> 0 ->
         ds_w_size X = 32768 /\ ds_hash_size X = 32768
         /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head X) i < 65536)
         /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev X) i < 65536))
      /\ R = (set_strategy (dparams_set_level X level) strategy, 0)).

Definition dparams_path (inp : list Z) (level strategy : Z) (R : deflate_state * Z) (d : deflate_state) : Prop :=
  (ds_status d = 42 \/ ds_status d = 113 \/ ds_status d = 666)
  /\ 0 <= ds_level d <= 9 /\ 0 <= ds_strategy d < 2^31 /\ - 2 <= ds_last_flush d <= 5
  /\ 0 <= level <= 9 /\ 0 <= strategy <= 1
  /\ (dparams_flushes d level strategy = true ->
      let X1 := fst (deflate_core d 5) in
      defl_pathg inp 5 (deflate_core d 5) d
      /\ 0 <= cs_avail_in (ds_strm X1) < 2^31 /\ 0 <= ds_strstart X1 < 2^32 /\ 0 <= ds_lookahead X1 < 2^32
      /\ - 2^62 <= ds_block_start X1 < 2^62
      /\ (length (cs_out_rev (ds_strm X1)) <= length (cs_out_rev (ds_strm (fst R))))%nat
      /\ - 5 <= snd (deflate_core d 5) <= 1
      /\ (snd (deflate_core d 5) = -2 -> R = (X1, -2))
      /\ (snd (deflate_core d 5) <> -2 ->
          (cs_avail_in (ds_strm X1) <> 0 \/ (ds_strstart X1 - ds_block_start X1) + ds_lookahead X1 <> 0) -> R = (X1, -5))
      /\ (snd (deflate_core d 5) <> -2 -> cs_avail_in (ds_strm X1) = 0 -> (ds_strstart X1 - ds_block_start X1) + ds_lookahead X1 = 0 ->
          dparams_lv level strategy R X1))
  /\ (dparams_flushes d level strategy = false -> dparams_lv level strategy R d).

