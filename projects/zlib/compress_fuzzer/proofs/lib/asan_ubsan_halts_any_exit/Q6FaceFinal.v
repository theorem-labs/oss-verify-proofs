(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZRepro Q6HuffResidue Q6RawFace Q6GzipFace Q6ZlibFace
  ZrRawAsm ZrGzipAsm ZrZlibAsm GtHuffFixed.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Theorem zr_raw_face_final : ZrHuffDynLeg -> ZRepro_Inflater_raw.
Proof.
  intro HDyn.
  apply zr_raw_face_from_core.
  exact (zr_raw_core_final zr_huff_fixed_holds HDyn).
Qed.

Theorem zr_gzip_face_final : ZrHuffDynLeg -> ZRepro_Inflater_gzip.
Proof.
  intro HDyn.
  apply zr_gzip_face_from_core.
  exact (zr_gzip_core_final zr_huff_fixed_holds HDyn).
Qed.

Theorem zr_zlib_face_final : ZrHuffDynLeg -> ZRepro_Inflater_zlib.
Proof.
  intro HDyn.
  apply zr_zlib_face_from_core.
  exact (zr_zlib_core_final zr_huff_fixed_holds HDyn).
Qed.

Print Assumptions zr_raw_face_final.
Print Assumptions zr_gzip_face_final.
Print Assumptions zr_zlib_face_final.
