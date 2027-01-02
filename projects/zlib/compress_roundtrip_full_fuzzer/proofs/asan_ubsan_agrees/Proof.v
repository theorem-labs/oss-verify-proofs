(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_agrees], from a theorem of this target's proof library
    ([ZL2W.RtBothRTRowAsm.strong_universal_error_free_compress_roundtrip_full_fuzzer_both], lib/AsanUbsan: under the
    forced-only allocation environment and the sanitizer budgets, the round trip's plain build and its ASan+UBSan
    build agree on every valid input, with no premise). The library states that theorem over its own names for the two
    memory images; the alias texts in lib/ubsan_halts/World and lib/AsanUbsan/World make them the repository's images
    of the plain and ASan+UBSan builds, which [world_plain_is_images] and [world_asan_ubsan_is_images] below check by
    computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.compress_roundtrip_full_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro
  AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtBothRTRowAsm.

Lemma world_plain_is_images :
  mkImage Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
    Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs
  = Images.plain.
Proof. reflexivity. Qed.

Lemma world_asan_ubsan_is_images :
  mkImage Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments
    Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs
  = Images.asan_ubsan.
Proof. reflexivity. Qed.

Theorem asan_ubsan_agrees_holds : Statements.asan_ubsan_agrees.
Proof.
  unfold Statements.asan_ubsan_agrees. rewrite <- world_plain_is_images, <- world_asan_ubsan_is_images.
  exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtBothRTRowAsm.strong_universal_error_free_compress_roundtrip_full_fuzzer_both.
Qed.
