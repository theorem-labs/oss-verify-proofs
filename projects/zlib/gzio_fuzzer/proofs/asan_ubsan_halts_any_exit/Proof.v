(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts_any_exit], from a theorem of this proof library.  The library states that theorem over
    its own names for the memory images; the alias texts in its World folder make each of them the
    repository's image of the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.gzio_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Tgt_gzio_fuzzer_both.
Require OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT.GzHaltsRowB.

Lemma world_asan_ubsan_is_images :
  mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs = Images.asan_ubsan.
Proof. reflexivity. Qed.

Theorem asan_ubsan_halts_any_exit_holds : Statements.asan_ubsan_halts_any_exit.
Proof.
  unfold Statements.asan_ubsan_halts_any_exit. rewrite <- world_asan_ubsan_is_images.
  exact ((OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT.GzHaltsRowB.gzio_halts_both)).
Qed.
