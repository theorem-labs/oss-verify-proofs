(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzWriteRun GzRunNoWf
  GzWriteRunNoWf GzWriteTotPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

Theorem gz_write_tot : GzWriteRun.gz_write_tot_stmt.
Proof.
  intros g a src len WW LN LS BS.
  destruct (Z.eq_dec len 0) as [L0 | L0].
  - subst len. intros gh. exists (0, g), gh, []. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor|]. split; [exact (conj WW eq_refl) | cbn [fst]; lia].
  - apply (GzWriteTotPf.totL_of_runL_nowf _ _ _ _ _ _ _
             (GzWriteRunNoWf.gz_write_runL_nowf g a src len WW ltac:(lia) LS BS)).
    intros r kept (WR & F). exact (conj (GzWriteTotPf.wtot_of_wrel g r kept WR) F).
Qed.

Theorem gzwrite_tot : GzWriteRun.gzwrite_tot_stmt.
Proof.
  intros g a src len HW LN HL.
  apply (GzWriteTotPf.totL_of_runL_nowf _ _ _ _ _ _ _ (GzWriteRunNoWf.gzwrite_runL_nowf g a src len HW LN HL)).
  intros r kept (W1 & W2 & F). split; [intros M; exact (GzWriteTotPf.wtot_of_wrel g r kept (W1 M))|].
  split; [intros M; exact (proj1 (W2 M)) | exact F].
Qed.
