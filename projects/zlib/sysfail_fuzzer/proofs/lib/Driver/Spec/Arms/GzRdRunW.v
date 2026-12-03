(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzRunFacts ZHooksS StrError GzErrorS GzReadM GzReadFuel
     GzRdOpsM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.


#[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DC := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).

 
Definition gzgetc_runK_stmt : Prop :=
  forall g, GzRdDinvS.rd_entry g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) LK DC hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g)
      (GzStateS.gz_blks g) (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept).
Definition gzfread_runK_stmt : Prop :=
  forall g size nitems, GzRdDinvS.rd_entry g -> 0 <= size -> 0 <= nitems ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZFREAD_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzfread_m strerr (@GzErrorS.gz_error_h) LK DC hk
                   fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS size nitems g)
      (GzStateS.gz_blks g) (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept).
Definition gzungetc_runK_stmt : Prop :=
  forall g c, GzRdDinvS.rd_entry g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZUNGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m strerr (@GzErrorS.gz_error_h) LK DC hk (GzRdSFuel.GZ_RD_SFUEL g) fuelS c g)
      (GzStateS.gz_blks g) (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept).

 
Lemma gzgetc_run_same : GzRdDinvS.gzgetc_run_stmt =
  (forall g, GzRdDinvS.rd_entry g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) LK DC hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g)
      (GzStateS.gz_blks g) (fun _ _ => True)).
Proof. reflexivity. Qed.
Lemma gzfread_run_same : GzRdDinvS.gzfread_run_stmt =
  (forall g size nitems, GzRdDinvS.rd_entry g -> 0 <= size -> 0 <= nitems ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZFREAD_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzfread_m strerr (@GzErrorS.gz_error_h) LK DC hk
                   fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS size nitems g)
      (GzStateS.gz_blks g) (fun _ _ => True)).
Proof. reflexivity. Qed.
Lemma gzungetc_run_same : GzRdDinvS.gzungetc_run_stmt =
  (forall g c, GzRdDinvS.rd_entry g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZUNGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m strerr (@GzErrorS.gz_error_h) LK DC hk (GzRdSFuel.GZ_RD_SFUEL g) fuelS c g)
      (GzStateS.gz_blks g) (fun _ _ => True)).
Proof. reflexivity. Qed.

 
Lemma gzgetc_run_of_runK : gzgetc_runK_stmt -> GzRdDinvS.gzgetc_run_stmt.
Proof.
  intros H. rewrite gzgetc_run_same. intros g E. destruct (H g E) as [j HJ]. exists j.
  eapply GzRunFacts.gz_runL_weaken; [| | | exact HJ]; [lia | lia | intros; exact I].
Qed.
Lemma gzfread_run_of_runK : gzfread_runK_stmt -> GzRdDinvS.gzfread_run_stmt.
Proof.
  intros H. rewrite gzfread_run_same. intros g size nitems E S N. destruct (H g size nitems E S N) as [j HJ]. exists j.
  eapply GzRunFacts.gz_runL_weaken; [| | | exact HJ]; [lia | lia | intros; exact I].
Qed.
Lemma gzungetc_run_of_runK : gzungetc_runK_stmt -> GzRdDinvS.gzungetc_run_stmt.
Proof.
  intros H. rewrite gzungetc_run_same. intros g c E. destruct (H g c E) as [j HJ]. exists j.
  eapply GzRunFacts.gz_runL_weaken; [| | | exact HJ]; [lia | lia | intros; exact I].
Qed.
