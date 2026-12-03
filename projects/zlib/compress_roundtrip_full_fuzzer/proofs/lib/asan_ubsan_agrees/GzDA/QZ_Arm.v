(** * GzDA.QZ_Arm: K3's per-arm target shape

    [QZ_ARM m f]: a block function [f], called in mode [m] on a state deflate_core can pass it ([BFPRE], gzio's
    sizes, last_flush already set to flush), keeps [QZ], and leaves no pending symbol when it reports block_done.
    (                         ,           (a): the three size premises are dropped; no arm read them, so K3 holds
    at every deflateInit2 geometry.)
    The arms: [stored_QZ], [huff_QZ], [rle_QZ] (gz-deflate-arms), [fast_QZ], [slow_QZ] (              ); the
    composition into [Br_qz.deflate_core_QZ] is               's. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe RefDeflSafeI1 RefDeflSafeI4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzDA Require Import Br_qzd.
Local Open Scope Z_scope.

Definition QZ_ARM (m : Z) (f : deflate_state -> Z -> deflate_state * block_state) : Prop :=
  forall c0 s flush, BFPRE c0 s flush -> dmode s = m -> QZ s -> ds_last_flush s <> -2 ->
    QZ (fst (f s flush)) /\ (snd (f s flush) = block_done -> ds_sym_next (fst (f s flush)) = 0).
