(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts], from a theorem of this proof library (the halting theorem of [asan_halts_any_exit] with its
    exit set narrowed to [Exits.ok_or_refused], lib/asan_halts).  The library states that theorem over
    its own names for the memory images; the alias texts in its World folder make each of them the
    repository's image of the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.example_large_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_example_large_fuzzer_asan.
Require OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO.FOCore OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.ThmAsan OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_halts.TopA_final_okr.

Lemma world_asan_is_images :
  mkImage Tgt_example_large_fuzzer_asan.M.loaded_segments Tgt_example_large_fuzzer_asan.M.init_pc Tgt_example_large_fuzzer_asan.M.phdrs = Images.asan.
Proof. reflexivity. Qed.

Theorem asan_halts_holds : Statements.asan_halts.
Proof.
  unfold Statements.asan_halts. rewrite <- world_asan_is_images.
  apply OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO.FOCore.halts_allowed_T_scfg_budgets_of_core.
  apply (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO.FOCore.halts_core_mono LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO.FOCore.alloc_forced_cfg _ _ _ (LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg_least _)).
  exact (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_halts.TopA_final_okr.halts_asan_okr OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.ThmAsan.M1).
Qed.
