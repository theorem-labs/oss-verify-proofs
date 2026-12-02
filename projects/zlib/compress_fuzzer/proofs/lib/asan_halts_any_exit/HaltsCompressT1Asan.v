(* SPDX-License-Identifier: MIT *)
(** * HaltsCompressT1Asan — compress_fuzzer ASan: the forced-only entry's halting row

    [halts_asan_fo], alone
    in its module so that the ASan tree requires only the ASan side (one tree per flavour).  [ThmAsan.halts_asan] is compress's halting theorem on the filtered run at the
    memory-only forced configuration [FOCore.alloc_forced_cfg] at the shipped budget (16 GiB runtime model), with NoCkFail a premise as for the equivalence row; it is
    discharged by the round-trip proof ([FO.NoCkStandIn.no_ckfail]).  The row's configuration
    [Run.forced_only_cfg] lies below it ([Run.forced_only_cfg_least]), so the core carries over by
    monotonicity ([FOCore.halts_core_mono]). *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Tgt_compress_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require ThmAsan.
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
  exact (ThmAsan.halts_asan NoCkStandIn.no_ckfail).
Qed.
