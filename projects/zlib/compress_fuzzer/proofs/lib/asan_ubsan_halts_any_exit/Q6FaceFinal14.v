(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZRepro Q6HuffResidue Q6RawFace Q6GzipFace Q6ZlibFace
  ZrRawAsm ZrGzipAsm ZrZlibAsm GtHuffFixed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import Q6FaceFinal.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import GtHuffFixed14 Q6HuffResidue14 Q6ZlibFace14 ZRepro14T ZrZlibAsm14.

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.



Theorem zr_zlib_face_final14 : ZrHuffDynLeg14 -> ZRepro_Inflater_zlib14.
Proof.
  intro HDyn.
  apply zr_zlib_face_from_core14.
  exact (zr_zlib_core_final14 zr_huff_fixed_holds14 HDyn).
Qed.

