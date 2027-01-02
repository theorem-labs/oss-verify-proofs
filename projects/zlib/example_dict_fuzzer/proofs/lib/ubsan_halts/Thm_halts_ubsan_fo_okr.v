(* SPDX-License-Identifier: MIT *)
(** * OKR.Thm_halts_ubsan_fo_okr — example_dict_fuzzer UBSan halts with status 0 or 2, forced-only

    As [FO.Thm_halts_ubsan_fo], with the exit set [ExitsIn.okr_codes] (statuses 0 and 2): the core
    [HaltsUOkr.halts_ubsan_core_okr] at [FOCore.alloc_forced_cfg], and the release shell, by monotonicity
    ([FOCore.halts_core_mono]), at the release generator's [forced_only_cfg]. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require plain_halts.ExitsIn ubsan_halts.HaltsUOkr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition img_ubsan : Image :=
  mkImage Tgt_example_dict_fuzzer_ubsan.M.loaded_segments Tgt_example_dict_fuzzer_ubsan.M.init_pc
    Tgt_example_dict_fuzzer_ubsan.M.phdrs.

Theorem halts_ubsan_okr_core_af : halts_core alloc_forced_cfg source_alloc_limit OSSVerify.Core.Shapes.Exits.ok_or_refused img_ubsan.
Proof. exact (OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts.HaltsUOkr.halts_ubsan_core_okr). Qed.

Theorem halts_ubsan_okr_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused img_ubsan.
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_ubsan_okr_core_af).
Qed.
