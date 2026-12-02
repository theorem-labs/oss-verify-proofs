(* SPDX-License-Identifier: MIT *)
(** * Halts.AsanTops: [Statements.asan_halts] and [Statements.asan_ubsan_halts] from their two pieces

    Typed against the release's statement library (r2 render, Statements.v md5         ).  [HALTS_HI] for each image
    is HaltsAsan/AsanHaltsHi (ASan tree library) fed by the side srealizes sibling (HaltsAsan/Srz); [LIMDOWN] is the
    model's limit-lowering lemma, the same for both images. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Core Require Shapes.
From OSSVerify.zlib.api_driver Require Statements Images.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.ApiHalts Require Import AsanHalts.

Section Tops.
  Hypothesis LIMDOWN : forall img en inp, valid_entry img en inp -> valid_input inp ->
    ~ run_scfg_budget_refused forced_only_cfg img ShippedBudgets.lim_source en inp ->
    must_exit_in_scfg forced_only_cfg AnyExit.codes img target_alloc_limit en inp ->
    must_exit_in_scfg forced_only_cfg AnyExit.codes img ShippedBudgets.lim_source en inp.

  Hypothesis HALTS_HI_A : forall en inp, valid_entry Images.asan en inp -> valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg AnyExit.codes Images.asan target_alloc_limit en inp.
  Hypothesis HALTS_HI_AU : forall en inp, valid_entry Images.asan_ubsan en inp -> valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg AnyExit.codes Images.asan_ubsan target_alloc_limit en inp.

  Theorem asan_halts_top : Statements.asan_halts.
  Proof.
    unfold Statements.asan_halts. rewrite Shapes.halts_within_budget_is_lps.
    exact (asan_halts_16_of_parts Images.asan HALTS_HI_A (LIMDOWN Images.asan)).
  Qed.

  Theorem asan_ubsan_halts_top : Statements.asan_ubsan_halts.
  Proof.
    unfold Statements.asan_ubsan_halts. rewrite Shapes.halts_within_budget_is_lps.
    exact (asan_halts_16_of_parts Images.asan_ubsan HALTS_HI_AU (LIMDOWN Images.asan_ubsan)).
  Qed.
End Tops.
