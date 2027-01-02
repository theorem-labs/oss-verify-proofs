(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZApiC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition Z_FULL_FLUSH : Z := 3.

(* flush's harness skips inputs of size <= 3 or > kMaxSize (1 MiB). *)
Definition ZF_MIN : Z := 4.
Definition ZF_MAX : Z := 1048576.

Record zapiF : Type := mkZapiF {
  DSF : Type;
  ISF : Type;
  zf_bound : Z -> Z;                                          (* compressBound *)

  zf_dstate : Z; zf_dwin : Z; zf_dprev : Z; zf_dhead : Z; zf_dpend : Z; zf_isize : Z; zf_wsize : Z;

  df_init : DSF;                                              (* deflateInit (strm, Z_DEFAULT_COMPRESSION) *)
  df_total_in : DSF -> Z;
  df_total_out : DSF -> Z;
  df_deflate : list Z -> DSF -> Z -> Z -> Z -> DSF * Z * Z * list Z * Z;
    (* input buffer, state, avail_in, avail_out, flush -> state, avail_in left, avail_out left, bytes written, rc *)
  df_end : DSF -> Z;

  if_init : ISF;                                              (* inflateInit (strm) *)
  if_total_in : ISF -> Z;
  if_total_out : ISF -> Z;
  if_wants_window : list Z -> ISF -> Z -> Z -> Z -> bool;     (* buffer, state, avail_in, avail_out, flush *)
  if_inflate : list Z -> ISF -> Z -> Z -> bool -> Z -> ISF * Z * Z * list Z * Z;
    (* buffer, state, avail_in, avail_out, window allocation succeeds, flush -> state, ai left, ao left, bytes, rc *)
  if_sync : list Z -> ISF -> Z -> ISF * Z * Z;                (* buffer, state, avail_in -> state, ai left, rc *)

  if_end : ISF -> Z
}.
