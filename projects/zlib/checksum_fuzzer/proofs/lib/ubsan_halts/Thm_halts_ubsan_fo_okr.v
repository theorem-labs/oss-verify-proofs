(* SPDX-License-Identifier: MIT *)
(** * ubsan_halts.Thm_halts_ubsan_fo_okr: checksum_fuzzer UBSan halts with status 0 or 2, forced-only

    As [plain_halts.Thm_halts_fo_okr], on the UBSan image: [FOCore] moves the may-fail result
    [Thm_ubsan_okr.halts_ubsan_okr] onto every spurious-failure configuration, and the release shell is the
    [budget] cell at [forced_only_cfg]. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_checksum_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ubsan_halts Require Thm_ubsan_okr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition img_ubsan : Image :=
  mkImage Tgt_checksum_fuzzer_ubsan.M.loaded_segments Tgt_checksum_fuzzer_ubsan.M.init_pc Tgt_checksum_fuzzer_ubsan.M.phdrs.

(** The core: halting with status 0 or 2 under every configuration, no budget premise. *)
Theorem halts_ubsan_okr_core : forall cfg, halts_core cfg source_alloc_limit OSSVerify.Core.Shapes.Exits.ok_or_refused img_ubsan.
Proof.
  intros cfg. apply halts_core_of_halts_allowed_may_fail.
  exact (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ubsan_halts.Thm_ubsan_okr.halts_ubsan_okr).
Qed.

Theorem halts_ubsan_okr_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused img_ubsan.
Proof. apply halts_allowed_T_scfg_budgets_of_core, halts_ubsan_okr_core. Qed.
