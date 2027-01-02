(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts], from a theorem of this target's proof library
    ([ZL2W.RtHalts14U.halts_ubsan_row14_exits02_p], lib/UbsanHalts: the round trip's UBSan build exits with status 0
    or 2 on every valid input within the standard budget, with no premise). The library states that theorem over its
    own names for the memory image; the alias text in lib/ubsan_halts/World makes them the repository's image of the
    UBSan build, which [world_ubsan_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.compress_roundtrip_full_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanHalts.ZL2W.RtHalts14U.

Lemma world_ubsan_is_images :
  mkImage Tgt_compress_roundtrip_full_fuzzer_ubsan.M.loaded_segments
    Tgt_compress_roundtrip_full_fuzzer_ubsan.M.init_pc Tgt_compress_roundtrip_full_fuzzer_ubsan.M.phdrs
  = Images.ubsan.
Proof. reflexivity. Qed.

Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof.
  unfold Statements.ubsan_halts. rewrite <- world_ubsan_is_images.
  exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanHalts.ZL2W.RtHalts14U.halts_ubsan_row14_exits02_p.
Qed.
