(* SPDX-License-Identifier: MIT *)
(** * ubsan_halts_any_exit.Thm_halts_ubsan_fo: zlib_uncompress3_fuzzer UBSan halts, forced-only

    [Thm_uncompress3_halts_ubsan.halts_ubsan_core_in] at the library contract of [I8U.T_TopI] (the one
    FO/Thm_eq_ubsan_fo.v uses), read off at [forced_only_cfg] by monotonicity in the configuration (as
    asan_halts_any_exit/BaseAsanU3.halts_asan_u3), at the shipped budget, for any exit status and for status 0 or 2. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require I8U.T_TopI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_halts_any_exit Require Import SpecHaltsU Thm_uncompress3_halts_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem halts_ubsan_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes img_ubsan.
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _)
           (halts_ubsan_core_in (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.I8U.T_TopI.zlib_contract_U8)
              AnyExit.codes any_0 any_2)).
Qed.

Theorem halts_ubsan_okr_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused img_ubsan.
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _)
           (halts_ubsan_core_in (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.I8U.T_TopI.zlib_contract_U8)
              OSSVerify.Core.Shapes.Exits.ok_or_refused okr_0 okr_2)).
Qed.
