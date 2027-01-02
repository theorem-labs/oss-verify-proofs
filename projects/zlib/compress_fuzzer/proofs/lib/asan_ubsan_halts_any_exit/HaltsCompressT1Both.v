(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Tgt_compress_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require TargetHalts.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require NoCkStandIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem halts_both_fo :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc
       Tgt_compress_fuzzer_both.M.phdrs).
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  apply (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _)).
  exact (TargetHalts.halts_both NoCkStandIn.no_ckfail).
Qed.
