(* SPDX-License-Identifier: MIT *)
(** [Statements.ubsan_halts], from a theorem of this proof library: the halting walk of [ubsan_halts_any_exit] with its exit set narrowed
    to [Exits.ok_or_refused] (lib/ubsan_halts/OkrModel.v: every exit the program model reaches exits with status 0 or 2).
    The library states that theorem over its own name for the memory image; the alias text in its World folder makes it
    the repository's image of the UBSan build, which [world_ubsan_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.example_flush_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_ubsan.World Require Tgt_example_flush_fuzzer_ubsan.
Require OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.ubsan_halts.OkrThm.

Lemma world_ubsan_is_images :
  mkImage Tgt_example_flush_fuzzer_ubsan.M.loaded_segments Tgt_example_flush_fuzzer_ubsan.M.init_pc Tgt_example_flush_fuzzer_ubsan.M.phdrs = Images.ubsan.
Proof. reflexivity. Qed.

Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof.
  unfold Statements.ubsan_halts. rewrite <- world_ubsan_is_images.
  exact (OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.ubsan_halts.OkrThm.halts_ubsan_okr_forced_only).
Qed.
