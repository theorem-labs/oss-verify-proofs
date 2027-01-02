(* SPDX-License-Identifier: MIT *)
(** * FO.Thm_halts_fo: the plain build of example_flush_fuzzer halts, forced-only

    The forced-only core (halting under [FOCore.alloc_forced_cfg], with no budget premise) is
    [HaltsFO.zc_halts_plain_core], over the filtered run.  The [budget] cell follows, by monotonicity
    ([FOCore.halts_core_mono]), at [Run.forced_only_cfg]. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.World Require Import Src_zlib_example_flush_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain Require HaltsFO.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require FL4Inst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Spec.MF_Kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Plain.PlainClosed.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition img : Image :=
  mkImage Src_zlib_example_flush_fuzzer_repro.M.loaded_segments Src_zlib_example_flush_fuzzer_repro.M.init_pc Src_zlib_example_flush_fuzzer_repro.M.phdrs.

Theorem halts_plain_core_af : halts_core alloc_forced_cfg source_alloc_limit AnyExit.codes img.
Proof. exact (OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain.HaltsFO.zc_halts_plain_core OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.FL4Inst.FL4 OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec.MF_Kit.QF_kit OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Plain.PlainClosed.plain_implC_closed). Qed.

Theorem halts_plain_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes img.
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_plain_core_af).
Qed.
