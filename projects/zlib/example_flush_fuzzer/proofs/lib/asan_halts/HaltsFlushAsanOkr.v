(* SPDX-License-Identifier: MIT *)
(** * HaltsFlushAsanOkr: [HaltsFlushT1Asan.halts_asan_fo] with the exit set [Exits.ok_or_refused]. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_example_flush_fuzzer_asan.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require ThmAsan.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_halts Require TopA_okr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem halts_asan_okr_fo :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_example_flush_fuzzer_asan.M.loaded_segments Tgt_example_flush_fuzzer_asan.M.init_pc
       Tgt_example_flush_fuzzer_asan.M.phdrs).
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  apply (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _)).
  exact (TopA_okr.halts_asan_okr ThmAsan.RCA).
Qed.
