(* SPDX-License-Identifier: MIT *)
(** * HaltsCompressT1Asan: the halting theorem of the ASan build on all the runs that the statement is about

    [TargetHalts.halts_asan] is the theorem on the filtered runs, in the configuration [FOCore.alloc_forced_cfg].  Its
    premise [NoCkFail] is discharged by the round-trip proof ([FO.NoCkStandIn.no_ckfail]).  The configuration of the
    statement, [Run.forced_only_cfg], lies below that one ([Run.forced_only_cfg_least]), so the halting carries over by
    monotonicity ([FOCore.halts_core_mono]). *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Tgt_compress_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require TargetHalts.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.FO Require NoCkStandIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem halts_asan_fo :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc
       Tgt_compress_fuzzer_asan.M.phdrs).
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  apply (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _)).
  exact (TargetHalts.halts_asan NoCkStandIn.no_ckfail).
Qed.
