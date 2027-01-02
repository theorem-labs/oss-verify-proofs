(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts], from a theorem of this proof library: the halting chain of [asan_halts_any_exit] with
    its exit set narrowed to [Exits.ok_or_refused] (lib/asan_halts/HaltsOkrA.v: every canonical trace of the ASan
    build exits with status 0 or 2).  The library states that theorem over its own name for the memory image; the
    alias text in its World folder makes it the repository's image of the ASan build, which [world_asan_is_images]
    below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.example_flush_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_example_flush_fuzzer_asan.
Require OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_halts.HaltsFlushAsanOkr.

Lemma world_asan_is_images :
  mkImage Tgt_example_flush_fuzzer_asan.M.loaded_segments Tgt_example_flush_fuzzer_asan.M.init_pc Tgt_example_flush_fuzzer_asan.M.phdrs = Images.asan.
Proof. reflexivity. Qed.

Theorem asan_halts_holds : Statements.asan_halts.
Proof.
  unfold Statements.asan_halts. rewrite <- world_asan_is_images.
  exact (OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_halts.HaltsFlushAsanOkr.halts_asan_okr_fo).
Qed.
