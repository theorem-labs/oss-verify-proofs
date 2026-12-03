(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts], from a theorem of this proof library (the halting theorem of [asan_halts_any_exit] with its
    exit set narrowed to [Exits.ok_or_refused], lib/asan_halts).  The library states that theorem over
    its own names for the memory images; the alias texts in the World folder of lib/asan_halts_any_exit make each
    of them the repository's image of the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.compress_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Tgt_compress_fuzzer_asan.
Require OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts.HaltsOkrAsan.

Lemma world_asan_is_images :
  mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs = Images.asan.
Proof. reflexivity. Qed.

Theorem asan_halts_holds : Statements.asan_halts.
Proof.
  unfold Statements.asan_halts. rewrite <- world_asan_is_images.
  exact ((OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts.HaltsOkrAsan.halts_asan_okr_fo)).
Qed.
