(* SPDX-License-Identifier: MIT *)
(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.GtHuffFixed — THE FIXED LEG,
      DISCHARGED.

    [ZrHuffFixedLeg] (Q6HuffResidue's premise-carrying residue)
    holds outright: the canonical composition (ZReproQ6S) applied to the
    mountain theorem (GtLenFastLeg.zr_len_fast_leg_holds).  With the
    walk of ZReproQ6W and the fixed-table assemblies, the raw
    face's residue reduces to the DYNAMIC leg alone.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  Q6HuffResidue ZReproQ6S GtLenFastLeg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import GtHuffFixed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import GtLenFastLeg14 Q6HuffResidue14 ZReproQ6S14.

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Theorem zr_huff_fixed_holds14 : ZrHuffFixedLeg14.
Proof.
  exact (zr_fixed_canonical14 zr_len_fast_leg_holds14).
Qed.

