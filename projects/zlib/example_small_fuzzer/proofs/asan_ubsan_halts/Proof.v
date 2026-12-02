(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_halts], from a theorem of this proof library (the halting theorem of [asan_ubsan_halts_any_exit] with its
    exit set narrowed to [Exits.ok_or_refused], lib/asan_ubsan_halts).  The library states that theorem over
    its own names for the memory images; the alias texts in its World folder make each of them the
    repository's image of the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.example_small_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Tgt_example_small_fuzzer_both.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.FO.FOCore OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.ThmBoth OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts.TopB_final_okr.

Lemma world_asan_ubsan_is_images :
  mkImage Tgt_example_small_fuzzer_both.M.loaded_segments Tgt_example_small_fuzzer_both.M.init_pc Tgt_example_small_fuzzer_both.M.phdrs = Images.asan_ubsan.
Proof. reflexivity. Qed.

Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof.
  unfold Statements.asan_ubsan_halts. rewrite <- world_asan_ubsan_is_images.
  apply OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.FO.FOCore.halts_allowed_T_scfg_budgets_of_core.
  apply (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.FO.FOCore.halts_core_mono LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.FO.FOCore.alloc_forced_cfg _ _ _ (LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg_least _)).
  exact (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts.TopB_final_okr.halts_both_okr _ OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.ThmBoth.zlib_okA_closed).
Qed.
