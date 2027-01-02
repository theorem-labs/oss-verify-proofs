(* SPDX-License-Identifier: MIT *)
(** [Statements.plain_halts], from a theorem of this target's proof library
    ([ZL2W.RtHalts14C.halts_plain_row14_exits02_p], lib/NoAsan: the round trip's plain build exits with status 0 or 2
    on every valid input within the standard budget, with no premise). The library states that theorem over its own
    names for the memory image; the alias text in lib/ubsan_halts/World makes them the repository's image of the plain
    build, which [world_plain_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.compress_roundtrip_full_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2W.RtHalts14C.

Lemma world_plain_is_images :
  mkImage Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
    Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs
  = Images.plain.
Proof. reflexivity. Qed.

Theorem plain_halts_holds : Statements.plain_halts.
Proof.
  unfold Statements.plain_halts. rewrite <- world_plain_is_images.
  exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2W.RtHalts14C.halts_plain_row14_exits02_p.
Qed.
