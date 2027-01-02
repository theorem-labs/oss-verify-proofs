(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_agrees], from a theorem of this proof library.  The library states that theorem over its own
    names for the memory images; the alias texts in the World folder of the halts library make each of them the
    repository's image of the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.minigzip_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Src_zlib_minigzip_fuzzer_repro Tgt_minigzip_fuzzer_ubsan.
Require OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEqU.MgEqTopU6.

Lemma world_plain_is_images :
  mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc Src_zlib_minigzip_fuzzer_repro.M.phdrs = Images.plain.
Proof. reflexivity. Qed.

Lemma world_ubsan_is_images :
  mkImage Tgt_minigzip_fuzzer_ubsan.M.loaded_segments Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs = Images.ubsan.
Proof. reflexivity. Qed.

Theorem ubsan_agrees_holds : Statements.ubsan_agrees.
Proof.
  unfold Statements.ubsan_agrees. rewrite <- world_plain_is_images, <- world_ubsan_is_images.
  exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEqU.MgEqTopU6.mg_ubsan_equiv_row.
Qed.
