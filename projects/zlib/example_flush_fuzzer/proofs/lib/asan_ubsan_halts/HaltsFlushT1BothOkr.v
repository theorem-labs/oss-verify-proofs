(* SPDX-License-Identifier: MIT *)
(** * HaltsFlushT1BothOkr: [HaltsFlushT1Both.halts_both_fo] with the exit set narrowed to [Exits.ok_or_refused]

    The same term as [HaltsFlushT1Both.halts_both_fo], over [TopB_final_okr.halts_both_okr] at [ThmBoth.RCB] in
    place of [ThmBoth.halts_both]. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Tgt_example_flush_fuzzer_both.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require ThmBoth.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_halts Require TopB_final_okr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem halts_both_fo_okr :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs).
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  apply (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _)).
  exact (TopB_final_okr.halts_both_okr ThmBoth.RCB).
Qed.
