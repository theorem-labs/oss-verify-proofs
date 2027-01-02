(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_halts], from a theorem of this proof library (the halting theorem of [asan_halts_any_exit] for any exit
    set holding the statuses 0 and 2, lib/asan_halts, here at [Exits.ok_or_refused]).  The library states that theorem over
    its own names for the memory images; the alias texts in its World folder make each of them the repository's image of
    the same build, which [world_*_is_images] below checks by computation. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Core Require Shapes.
From OSSVerify.zlib.example_dict_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_example_dict_fuzzer_asan.
Require OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO.FOCore OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_halts.ThmAsanOkr.
Lemma world_asan_is_images :
  mkImage Tgt_example_dict_fuzzer_asan.M.loaded_segments Tgt_example_dict_fuzzer_asan.M.init_pc Tgt_example_dict_fuzzer_asan.M.phdrs = Images.asan.
Proof. reflexivity. Qed.
Lemma ok_or_refused_okr : OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_halts.HaltsOkr.okr_codes OSSVerify.Core.Shapes.Exits.ok_or_refused.
Proof. split; [left | right; left]; reflexivity. Qed.
Theorem asan_halts_holds : Statements.asan_halts.
Proof.
  unfold Statements.asan_halts. rewrite <- world_asan_is_images.
  apply OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO.FOCore.halts_allowed_T_scfg_budgets_of_core.
  apply (OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO.FOCore.halts_core_mono LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO.FOCore.alloc_forced_cfg _ _ _ (LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg_least _)).
  exact (OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_halts.ThmAsanOkr.halts_asan_okr _ ok_or_refused_okr).
Qed.
