(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2027-01: the runs of the plain program come from Once/PlainRun.v, and the agreement
   theorem compares both trace sets with Once.Trace.run_T; the contracts and the halting theorem stand in
   TargetHalts.v; files that nothing here uses are no longer loaded. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Once.PlainRun.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_compress_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import TopLevelA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.FO Require FOCore.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Once Require SameTrace TargetRun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** The trace set of each of the two programs is [Once.Trace.run_T] of the same input. *)
Theorem base_asan_budgets : TargetSafeR.NoCkFail ->
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc Src_zlib_compress_fuzzer_repro.M.phdrs)
    (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs).
Proof.
  intros NOCK enS enT inp HeS HeT Hi _.
  destruct (Once.PlainRun.plain_run_2G enS inp HeS Hi) as [HtrP HerrP].
  destruct (T_canon _ _ _ (TargetRun.target_run NOCK) enT inp HeT Hi) as [HtrT HerrT].
  split; [exact HerrP|]. split; [exact HerrT|].
  intros tr. rewrite (HtrP tr), (HtrT tr). symmetry. exact (SameTrace.canonT_same NOCK (in_argv inp) (in_fs inp) tr).
Qed.
