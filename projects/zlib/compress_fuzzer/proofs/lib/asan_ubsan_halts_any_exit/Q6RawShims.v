(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Inflate.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** HEAD at wrap 0: [inflate.c:589-592]. *)
Lemma zr_raw_head : forall c q,
  h_wrap (s_hdr (q_st q)) = 0 ->
  inf_HEAD c q = inf_TYPEDO c (qmode q M_TYPEDO).
Proof.
  intros c q HW. unfold inf_HEAD. rewrite HW. reflexivity.
Qed.

(** CHECK at wrap 0: the [:1188] wrap test. *)
Lemma zr_raw_check : forall q,
  h_wrap (s_hdr (q_st q)) = 0 ->
  inf_CHECK q = inf_LENGTH (qmode q M_LENGTH).
Proof.
  intros q HW. unfold inf_CHECK. rewrite HW. reflexivity.
Qed.

(** LENGTH at wrap 0: the [:1209] guard is false. *)
Lemma zr_raw_length : forall q,
  h_wrap (s_hdr (q_st q)) = 0 ->
  inf_LENGTH q = inf_DONE (qmode q M_DONE).
Proof.
  intros q HW. unfold inf_LENGTH. rewrite HW. reflexivity.
Qed.

Print Assumptions zr_raw_head.
Print Assumptions zr_raw_check.
Print Assumptions zr_raw_length.
