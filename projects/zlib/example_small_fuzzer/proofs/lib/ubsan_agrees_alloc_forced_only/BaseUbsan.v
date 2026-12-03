(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.FO Require FOCore.

(* [comment removed for export] *)
(* [comment removed for export] *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ProofBase.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.P Require Rnd Zlib_iface Impl_closed.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.U Require Zlib_iface Impl_closed.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* forced-only port: the equivalence over the filtered run at the zlib re-issue's configuration. *)
Theorem base_ubsan_pinned_of_zlib :
  forall (RP : Ceiling -> P.Zlib_iface.zreps) (RU : Ceiling -> U.Zlib_iface.zreps),
  (forall (CE__ : Ceiling) (RN__ : P.Rnd.RunRnd), @P.Zlib_iface.zlib_ok CE__ RN__ (RP CE__)) ->
  (forall (CE__ : Ceiling) (RN__ : P.Rnd.RunRnd), @U.Zlib_iface.zlib_ok CE__ RN__ (RU CE__)) ->
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence.strong_universal_error_free_T_scfg
    OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.FO.FOCore.alloc_forced_cfg
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_example_small_fuzzer_repro.M.loaded_segments
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_example_small_fuzzer_repro.M.init_pc
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_example_small_fuzzer_repro.M.phdrs)
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_example_small_fuzzer_ubsan.M.loaded_segments
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_example_small_fuzzer_ubsan.M.init_pc
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_example_small_fuzzer_ubsan.M.phdrs).
Proof.
  intros RP RU ZP ZU. apply base_ubsan_of_impls.
  - exact (P.Impl_closed.impl_P_of_zlib RP ZP).
  - exact (U.Impl_closed.impl_U_of_zlib RU ZU).
Qed.

(* forced-only port: the release's [budget] cell at the same configuration. *)
Theorem base_ubsan_of_zlib :
  forall (RP : Ceiling -> P.Zlib_iface.zreps) (RU : Ceiling -> U.Zlib_iface.zreps),
  (forall (CE__ : Ceiling) (RN__ : P.Rnd.RunRnd), @P.Zlib_iface.zlib_ok CE__ RN__ (RP CE__)) ->
  (forall (CE__ : Ceiling) (RN__ : P.Rnd.RunRnd), @U.Zlib_iface.zlib_ok CE__ RN__ (RU CE__)) ->
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence.strong_universal_error_free_T_scfg_budgets
    OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.FO.FOCore.alloc_forced_cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_target
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_example_small_fuzzer_repro.M.loaded_segments
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_example_small_fuzzer_repro.M.init_pc
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_example_small_fuzzer_repro.M.phdrs)
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_example_small_fuzzer_ubsan.M.loaded_segments
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_example_small_fuzzer_ubsan.M.init_pc
       OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_example_small_fuzzer_ubsan.M.phdrs).
Proof.
  intros RP RU ZP ZU.
  cbv delta [ShippedBudgets.lim_source ShippedBudgets.lim_target].
  exact (strong_universal_error_free_T_scfg_budgets_of_scfg _ _ _ (base_ubsan_pinned_of_zlib RP RU ZP ZU)).
Qed.
