(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_agrees], from a theorem of this target's proof library
    ([ZL2W.RtAsanRTRowAsm.strong_universal_error_free_compress_roundtrip_full_fuzzer_asan], lib/AsanOnly: under the
    forced-only allocation environment and the sanitizer budgets, the round trip's plain build and its ASan build
    agree on every valid input, with no premise). The library states that theorem over its own names for the two
    memory images; the alias texts in lib/ubsan_halts/World and lib/Asan/World make them the repository's images of
    the plain and ASan builds, which [world_plain_is_images] and [world_asan_is_images] below check by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.compress_roundtrip_full_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtAsanRTRowAsm.

Lemma world_plain_is_images :
  mkImage Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
    Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs
  = Images.plain.
Proof. reflexivity. Qed.

Lemma world_asan_is_images :
  mkImage Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments
    Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs
  = Images.asan.
Proof. reflexivity. Qed.

Theorem asan_agrees_holds : Statements.asan_agrees.
Proof.
  unfold Statements.asan_agrees. rewrite <- world_plain_is_images, <- world_asan_is_images.
  exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtAsanRTRowAsm.strong_universal_error_free_compress_roundtrip_full_fuzzer_asan.
Qed.
