(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts], from a theorem of this proof library.  The library states that theorem over its own
    names for the memory images; the alias texts in the World folder of the halts library make each of them the
    repository's image of the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.minigzip_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Tgt_minigzip_fuzzer_ubsan.
Require OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts.HaltsTopUOkr.

Lemma world_ubsan_is_images :
  mkImage Tgt_minigzip_fuzzer_ubsan.M.loaded_segments Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs = Images.ubsan.
Proof. reflexivity. Qed.

Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof.
  unfold Statements.ubsan_halts. rewrite <- world_ubsan_is_images.
  exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts.HaltsTopUOkr.mg_halts_ubsan_okr_row.
Qed.
