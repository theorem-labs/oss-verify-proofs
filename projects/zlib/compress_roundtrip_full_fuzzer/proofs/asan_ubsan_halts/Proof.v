(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts], from a theorem of this target's proof library
    ([ZL2W.RtBothRowAsm.halts_allowed_zlib_compress_roundtrip_full_fuzzer_halts_both], lib/AsanUbsan: under the
    forced-only allocation environment and the standard budget, every run of the round trip's ASan+UBSan build on a
    valid input halts with exit code 0 or 2, with no premise). The library states that theorem over its own name for
    the memory image; the alias text in lib/AsanUbsan/World makes it the repository's image of the ASan+UBSan build,
    which [world_asan_ubsan_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.compress_roundtrip_full_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtBothRowAsm.

Lemma world_asan_ubsan_is_images :
  mkImage Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments
    Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs
  = Images.asan_ubsan.
Proof. reflexivity. Qed.

Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof.
  unfold Statements.asan_ubsan_halts. rewrite <- world_asan_ubsan_is_images.
  exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtBothRowAsm.halts_allowed_zlib_compress_roundtrip_full_fuzzer_halts_both.
Qed.
