(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDA.Br_qzd: the definitions of gz's between-call invariant [QZ] and [dinvq := dinv /\ QZ]

    Moved out of [GzDA.Br_qz] (which [Require Export]s this file) so that the K3 arm lemmas and               's
    composition into [Br_qz.deflate_core_QZ] can import them from below.  [QZ] is submission 20's ZLS / PRI / PQ
    (its Z/DeflateParamsDD), widened from stored <-> slow to all five modes; see [Br_qz]'s header. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeL1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.Br_pat.
Local Open Scope Z_scope.

(** submission 20's PQ, for every mode: a pending symbol or literal means strstart is past block_start *)
Definition PQ (s : deflate_state) : Prop :=
  (ds_match_available s = 0 /\ ds_sym_next s = 0) \/ 1 <= ds_strstart s - ds_block_start s.

(** submission 20's PRI: a stream not yet deflated (last_flush = -2, as deflateReset leaves it) is fresh *)
Definition PRI (s : deflate_state) : Prop :=
  ds_lookahead s = 0 /\ ds_strstart s = 0 /\ ds_block_start s = 0 /\ ds_sym_next s = 0 /\ ds_match_available s = 0
  /\ ds_match_length s = MIN_MATCH - 1.

Record QZ (s : deflate_state) : Prop := {
  qz_st : dmode s = 0 ->
    ds_prev_length s < MIN_MATCH /\ ds_match_length s < MIN_MATCH
    /\ (ds_matches s = 0 -> CHAIN s (ds_strstart s - 1) (ds_strstart s - 1))
    /\ (ds_matches s = 1 -> CHAIN s (ds_strstart s + ds_w_size s - 1) (ds_strstart s + ds_w_size s - 1));
  qz_hr : dmode s = 1 \/ dmode s = 2 -> ds_prev_length s < MIN_MATCH /\ ds_match_length s < MIN_MATCH;
  qz_sl : dmode s = 4 -> ds_lookahead s = 0 -> ds_prev_length s < MIN_MATCH /\ ds_match_length s < MIN_MATCH;
  qz_pq : PQ s;
  qz_pri : ds_last_flush s = -2 -> PRI s }.

(** the instance's invariant once K1-K3 land *)
Definition dinvq (s : deflate_state) : Prop := dinv s /\ QZ s.
