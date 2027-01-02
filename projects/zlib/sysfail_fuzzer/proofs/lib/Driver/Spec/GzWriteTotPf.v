(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzWriteRun GzRunNoWf
  GzCompRunPf GzCompRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Lemma totL_of_runL_nowf : forall {A} n j garb (m : GH -> SMG A) own (R : A -> list N -> Prop) (Q : A -> Prop),
  GzRunNoWf.gz_runL_nowf n j garb m own R -> (forall a kept, R a kept -> Q a) -> GzRunFacts.gz_totL garb m Q.
Proof.
  intros A n j garb m own R Q H HQ gh.
  destruct (H gh) as (a & gh' & es & E & L & _ & _ & _ & _ & _ & RQ & _ & HR).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact RQ | exact (HQ _ _ HR)].
Qed.

Lemma totL_of_runLd_nowf : forall {A} (n : A -> Z) j garb (m : GH -> SMG A) own (R : A -> list N -> Prop) (Q : A -> Prop),
  GzRunNoWf.gz_runLd_nowf n j garb m own R -> (forall a kept, R a kept -> Q a) -> GzRunFacts.gz_totL garb m Q.
Proof.
  intros A n j garb m own R Q H HQ gh.
  destruct (H gh) as (a & gh' & es & E & L & _ & _ & _ & _ & _ & RQ & _ & HR).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact RQ | exact (HQ _ _ HR)].
Qed.

 
Lemma wtot_of_wrel : forall g r kept, GzWriteRun.wrel g r kept -> GzWriteRun.wtot g r.
Proof. intros g r kept (W & _ & S & _). exact (conj W S). Qed.

 
Theorem gz_init_tot : GzWriteRun.gz_init_tot_stmt.
Proof.
  intros g WW SZ.
  apply (totL_of_runL_nowf _ _ _ _ _ _ _ (GzCompRunNoWf.init_runL6_nowf g WW SZ)).
  intros r kept (WR & _). exact (wtot_of_wrel g r kept WR).
Qed.

Theorem gz_comp_tot : GzWriteRun.gz_comp_tot_stmt.
Proof.
  intros g flush WW FL.
  apply (totL_of_runL_nowf _ _ _ _ _ _ _ (GzCompRunNoWf.gz_comp_run_L_nowf g flush WW FL)).
  intros r kept WR. exact (wtot_of_wrel g r kept WR).
Qed.

Theorem gz_zero_tot : GzWriteRun.gz_zero_tot_stmt.
Proof.
  intros g WW SK.
  apply (totL_of_runLd_nowf _ _ _ _ _ _ _ (GzCompRunNoWf.gz_zero_run_fine_nowf g WW SK)).
  intros r kept WR. exact (wtot_of_wrel g r kept WR).
Qed.
