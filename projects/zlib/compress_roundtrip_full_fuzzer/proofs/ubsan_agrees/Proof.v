(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_agrees], from a theorem of this target's proof library ([ZL2W.RtURowInst.ubsan_rt_row14],
    lib/Ubsan: under the forced-only allocation environment and the standard budgets, the round trip's plain build and
    its UBSan build agree on every valid input, with no premise). The library states that theorem over its own names
    for the two memory images; the alias texts in lib/ubsan_halts/World make them the repository's images of the plain
    and UBSan builds, which [world_plain_is_images] and [world_ubsan_is_images] below check by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.compress_roundtrip_full_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro
  ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtURowInst.

Lemma world_plain_is_images :
  mkImage Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
    Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs
  = Images.plain.
Proof. reflexivity. Qed.

Lemma world_ubsan_is_images :
  mkImage Tgt_compress_roundtrip_full_fuzzer_ubsan.M.loaded_segments
    Tgt_compress_roundtrip_full_fuzzer_ubsan.M.init_pc Tgt_compress_roundtrip_full_fuzzer_ubsan.M.phdrs
  = Images.ubsan.
Proof. reflexivity. Qed.

Theorem ubsan_agrees_holds : Statements.ubsan_agrees.
Proof.
  unfold Statements.ubsan_agrees. rewrite <- world_plain_is_images, <- world_ubsan_is_images.
  exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtURowInst.ubsan_rt_row14.
Qed.
