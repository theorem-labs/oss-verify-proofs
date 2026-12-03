(* SPDX-License-Identifier: MIT *)
(** [Statements.plain_halts], from a theorem of this proof library: the halting walk of [plain_halts_any_exit] with its exit set narrowed
    to [Exits.ok_or_refused] (lib/plain_halts/OkrModel.v: every exit the program model reaches exits with status 0 or 2).
    The library states that theorem over its own name for the memory image; the alias text in its World folder makes it
    the repository's image of the plain build, which [world_plain_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.example_flush_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain.World Require Src_zlib_example_flush_fuzzer_repro.
Require OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.plain_halts.OkrThm.

Lemma world_plain_is_images :
  mkImage Src_zlib_example_flush_fuzzer_repro.M.loaded_segments Src_zlib_example_flush_fuzzer_repro.M.init_pc Src_zlib_example_flush_fuzzer_repro.M.phdrs = Images.plain.
Proof. reflexivity. Qed.

Theorem plain_halts_holds : Statements.plain_halts.
Proof.
  unfold Statements.plain_halts. rewrite <- world_plain_is_images.
  exact (OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.plain_halts.OkrThm.halts_plain_okr_forced_only).
Qed.
