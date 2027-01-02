(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts], from a theorem of this target's proof library
    ([ZL2W.RtAsanRowAsm.halts_allowed_zlib_compress_roundtrip_full_fuzzer_halts_asan], lib/AsanOnly: under the
    forced-only allocation environment and the standard budget, every run of the round trip's ASan build on a valid
    input halts with exit code 0 or 2, with no premise). The library states that theorem over its own name for the
    memory image; the alias text in lib/Asan/World makes it the repository's image of the ASan build, which
    [world_asan_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.compress_roundtrip_full_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtAsanRowAsm.

Lemma world_asan_is_images :
  mkImage Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments
    Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs
  = Images.asan.
Proof. reflexivity. Qed.

Theorem asan_halts_holds : Statements.asan_halts.
Proof.
  unfold Statements.asan_halts. rewrite <- world_asan_is_images.
  exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtAsanRowAsm.halts_allowed_zlib_compress_roundtrip_full_fuzzer_halts_asan.
Qed.
