(* SPDX-License-Identifier: MIT *)
(** [Statements.plain_halts_any_exit], from a theorem of this proof library.  The library states that theorem over
    its own names for the memory images; the alias texts in its World folder make each of them the
    repository's image of the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.minigzip_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Src_zlib_minigzip_fuzzer_repro.
Require OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.HaltsTopP.

Lemma world_plain_is_images :
  mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc Src_zlib_minigzip_fuzzer_repro.M.phdrs = Images.plain.
Proof. reflexivity. Qed.

Theorem plain_halts_any_exit_holds : Statements.plain_halts_any_exit.
Proof.
  unfold Statements.plain_halts_any_exit. rewrite <- world_plain_is_images.
  exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.HaltsTopP.mg_halts_plain_row.
Qed.
