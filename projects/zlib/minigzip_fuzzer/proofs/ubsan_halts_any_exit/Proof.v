(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts_any_exit], from a theorem of this proof library.  The library states that theorem over
    its own names for the memory images; the alias texts in its World folder make each of them the
    repository's image of the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.minigzip_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Tgt_minigzip_fuzzer_ubsan.
Require OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.HaltsTopU.

Lemma world_ubsan_is_images :
  mkImage Tgt_minigzip_fuzzer_ubsan.M.loaded_segments Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs = Images.ubsan.
Proof. reflexivity. Qed.

Theorem ubsan_halts_any_exit_holds : Statements.ubsan_halts_any_exit.
Proof.
  unfold Statements.ubsan_halts_any_exit. rewrite <- world_ubsan_is_images.
  exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.HaltsTopU.mg_halts_ubsan_row.
Qed.
