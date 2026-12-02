(* SPDX-License-Identifier: MIT *)
(** * plain_halts.Thm_halts_fo_okr: example_small_fuzzer plain halts with status 0 or 2, forced-only

    As [plain_halts_any_exit.FO.Thm_halts_fo], with the exit set [Exits.ok_or_refused]: the core
    [HaltsFOOkr.halts_plain_okr_core] under [FOCore.alloc_forced_cfg], then the release shell at [forced_only_cfg]
    by monotonicity ([FOCore.halts_core_mono]). *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts Require HaltsFOOkr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition img : Image :=
  mkImage Src_zlib_example_small_fuzzer_repro.M.loaded_segments Src_zlib_example_small_fuzzer_repro.M.init_pc Src_zlib_example_small_fuzzer_repro.M.phdrs.

Theorem halts_plain_okr_core_af :
  halts_core alloc_forced_cfg source_alloc_limit OSSVerify.Core.Shapes.Exits.ok_or_refused img.
Proof. exact (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts.HaltsFOOkr.halts_plain_okr_core). Qed.

Theorem halts_plain_okr_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused img.
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_plain_okr_core_af).
Qed.
