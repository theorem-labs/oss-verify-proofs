(* SPDX-License-Identifier: MIT *)
(** * Halts.AsanTopsL: [AsanTops] with [LIMDOWN] discharged by the model lemma [LimFinal.must_exit_lim_down]
    (limdown/: the limit-lowering lemma, proved for every spurious-failure configuration).  What is left of
    [Statements.asan_halts] and [Statements.asan_ubsan_halts] is [HALTS_HI] for each image. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.zlib.api_driver Require Statements Images.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.LimDown Require LimFinal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.ApiHalts Require AsanTops.

Open Scope Z_scope.
Lemma limdown_16 : forall img en inp, valid_entry img en inp -> valid_input inp ->
  ~ run_scfg_budget_refused forced_only_cfg img ShippedBudgets.lim_source en inp ->
  must_exit_in_scfg forced_only_cfg AnyExit.codes img target_alloc_limit en inp ->
  must_exit_in_scfg forced_only_cfg AnyExit.codes img ShippedBudgets.lim_source en inp.
Proof.
  intros img en inp _ _ Hb H.
  assert (Hle : (ShippedBudgets.lim_source <= target_alloc_limit)%Z) by (vm_compute; discriminate).
  exact (LimFinal.must_exit_lim_down img _ _ _ en inp Hle Hb H).
Qed.

Section Tops.
  Hypothesis HALTS_HI_A : forall en inp, valid_entry Images.asan en inp -> valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg AnyExit.codes Images.asan target_alloc_limit en inp.
  Hypothesis HALTS_HI_AU : forall en inp, valid_entry Images.asan_ubsan en inp -> valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg AnyExit.codes Images.asan_ubsan target_alloc_limit en inp.

  Theorem asan_halts_top_l : Statements.asan_halts.
  Proof. exact (AsanTops.asan_halts_top limdown_16 HALTS_HI_A). Qed.
  Theorem asan_ubsan_halts_top_l : Statements.asan_ubsan_halts.
  Proof. exact (AsanTops.asan_ubsan_halts_top limdown_16 HALTS_HI_AU). Qed.
End Tops.
