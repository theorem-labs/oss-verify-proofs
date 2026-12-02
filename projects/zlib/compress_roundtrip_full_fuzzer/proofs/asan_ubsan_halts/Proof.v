(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts], from a theorem of the proof library of the [asan_ubsan_agrees] row
    ([ZL2W.RtBothRowAsm.halts_allowed_zlib_compress_roundtrip_full_fuzzer_halts_both], lib/asan_ubsan_agrees: under
    the forced-only allocation environment and the standard budget, every run of the round trip's ASan+UBSan build
    on a valid input halts with exit code 0 or 2, with no premise).  The library states that theorem over its own
    name for the memory image; the alias text in its World folder makes it the repository's image of the ASan+UBSan
    build, which [world_asan_ubsan_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.compress_roundtrip_full_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World Require
  Tgt_compress_roundtrip_full_fuzzer_both.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtBothRowAsm.

Lemma world_asan_ubsan_is_images :
  mkImage Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments
    Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs
  = Images.asan_ubsan.
Proof. reflexivity. Qed.

Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof.
  unfold Statements.asan_ubsan_halts. rewrite <- world_asan_ubsan_is_images.
  exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtBothRowAsm.halts_allowed_zlib_compress_roundtrip_full_fuzzer_halts_both.
Qed.
