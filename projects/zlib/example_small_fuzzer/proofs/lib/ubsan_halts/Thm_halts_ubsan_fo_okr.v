(* SPDX-License-Identifier: MIT *)
(** * ubsan_halts.Thm_halts_ubsan_fo_okr: example_small_fuzzer UBSan halts with status 0 or 2, forced-only

    As [ubsan_halts_any_exit.FO.Thm_halts_ubsan_fo], with the exit set [Exits.ok_or_refused]: the core
    [HaltsFOOkr.halts_ubsan_okr_core] under [FOCore.alloc_forced_cfg], then the release shell at [forced_only_cfg]
    by monotonicity ([FOCore.halts_core_mono]). *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_example_small_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts Require HaltsFOOkr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition img : Image :=
  mkImage Tgt_example_small_fuzzer_ubsan.M.loaded_segments Tgt_example_small_fuzzer_ubsan.M.init_pc Tgt_example_small_fuzzer_ubsan.M.phdrs.

Theorem halts_ubsan_okr_core_af :
  halts_core alloc_forced_cfg source_alloc_limit OSSVerify.Core.Shapes.Exits.ok_or_refused img.
Proof. exact (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts.HaltsFOOkr.halts_ubsan_okr_core). Qed.

Theorem halts_ubsan_okr_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused img.
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_ubsan_okr_core_af).
Qed.
