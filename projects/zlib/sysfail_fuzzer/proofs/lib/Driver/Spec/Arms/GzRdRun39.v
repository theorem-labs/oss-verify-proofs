(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzRunFacts ZHooksS StrError GzErrorS GzReadM GzReadFuel
     GzCloseRunS GzRdOpsM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.


#[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DC := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).

 
Definition GZREAD_RUN_TICKS : Z := 9.

 
Definition gzread_run_stmt : Prop :=
  forall g len, GzRdDinvS.rd_entry g -> 0 <= len ->
    exists j, GzRunFacts.gz_runL GZREAD_RUN_TICKS j ZHooksD.G0
      (fun hk => GzReadM.gzread_m strerr (@GzErrorS.gz_error_h) LK DC hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g)
      (GzStateS.gz_blks g)
      (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept /\ (List.NoDup kept -> GzCloseRunS.gzclose_ok (snd r))).



Lemma gzread_binding_same : GzRdDinvS.gzgetc_run_stmt =
  (forall g, GzRdDinvS.rd_entry g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) LK DC hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g)
      (GzStateS.gz_blks g) (fun _ _ => True)).
Proof. reflexivity. Qed.
