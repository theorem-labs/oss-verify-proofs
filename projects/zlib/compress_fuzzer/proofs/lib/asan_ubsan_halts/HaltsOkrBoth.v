(* SPDX-License-Identifier: MIT *)
(** * HaltsOkrBoth: the forced-only halting row of the ASan+UBSan build with the exit set [Exits.ok_or_refused]

    [TopB_final_okr.halts_both_okr] at the closed contracts [TargetHalts.RCB] and the harness walk
    [TargetHalts.U2W], with NoCkFail discharged by [FO.NoCkStandIn.no_ckfail]; the row's configuration
    [Run.forced_only_cfg] lies below the
    memory-only forced one ([Run.forced_only_cfg_least]), so the core carries over by [FOCore.halts_core_mono],
    as for [HaltsCompressT1Both.halts_both_fo]. *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Tgt_compress_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require TargetHalts.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require NoCkStandIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts Require TopB_final_okr.

Theorem halts_both_okr_fo :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc
       Tgt_compress_fuzzer_both.M.phdrs).
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  apply (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _)).
  exact (TopB_final_okr.halts_both_okr TargetHalts.RCB TargetHalts.U2W NoCkStandIn.no_ckfail).
Qed.
