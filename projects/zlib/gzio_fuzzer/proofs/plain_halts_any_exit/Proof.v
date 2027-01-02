(* SPDX-License-Identifier: MIT *)
(** [Statements.plain_halts_any_exit], from a theorem of this proof library.  The library states that theorem over
    its own names for the memory images; the alias texts in its World folder make each of them the
    repository's image of the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.gzio_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.World Require Src_zlib_gzio_fuzzer_repro.
Require OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst.GzHaltsRows.
Require OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst.GzNameOk.

Lemma world_plain_is_images :
  mkImage Src_zlib_gzio_fuzzer_repro.M.loaded_segments Src_zlib_gzio_fuzzer_repro.M.init_pc Src_zlib_gzio_fuzzer_repro.M.phdrs = Images.plain.
Proof. reflexivity. Qed.

Theorem plain_halts_any_exit_holds : Statements.plain_halts_any_exit.
Proof.
  unfold Statements.plain_halts_any_exit. rewrite <- world_plain_is_images.
  exact ((OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst.GzHaltsRows.gzio_halts_plain_fin OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst.GzNameOk.name_ok)).
Qed.
