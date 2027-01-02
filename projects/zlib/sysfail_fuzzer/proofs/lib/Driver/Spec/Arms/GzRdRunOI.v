(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzRunFacts ZHooksS StrError GzErrorS GzReadM GzReadFuel
     GzRdOpsM DslZlibS GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation LK := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DCF F := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m F G).

 
#[local] Abbreviation OIG g := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g)).

 
Definition ROI {A : Type} (r : A * GzStateS.gzst) (kept : list N) : Prop :=
  NoDup kept -> Permutation (GzStateS.gz_blks (snd r)) kept /\ OIG (snd r).

 
Definition gzgetc_runOI_stmt : Prop :=
  forall F SF g, OIG g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) LK (DCF F) hk F SF F g) (GzStateS.gz_blks g) ROI.
Definition gzgetc_macro_runOI_stmt : Prop :=
  forall F SF g, OIG g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_macro_m strerr (@GzErrorS.gz_error_h) LK (DCF F) hk F SF F g) (GzStateS.gz_blks g) ROI.
Definition gzfread_runOI_stmt : Prop :=
  forall F SF g size nitems, OIG g -> 0 <= size -> 0 <= nitems ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZFREAD_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzfread_m strerr (@GzErrorS.gz_error_h) LK (DCF F) hk F SF F size nitems g)
      (GzStateS.gz_blks g) ROI.
Definition gzungetc_runOI_stmt : Prop :=
  forall F SF g c, OIG g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZUNGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m strerr (@GzErrorS.gz_error_h) LK (DCF F) hk SF F c g) (GzStateS.gz_blks g) ROI.



#[local] Abbreviation fuelA := GzReadM.GZ_RD_FUEL.
#[local] Abbreviation SFA g := (GzRdSFuel.GZ_RD_SFUEL g).
Definition gzgetc_runOI_arm_stmt : Prop :=
  forall g, OIG g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h) LK (DCF fuelA) hk fuelA (SFA g) fuelA g) (GzStateS.gz_blks g) ROI.
Definition gzgetc_macro_runOI_arm_stmt : Prop :=
  forall g, OIG g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzgetc_macro_m strerr (@GzErrorS.gz_error_h) LK (DCF fuelA) hk fuelA (SFA g) fuelA g)
      (GzStateS.gz_blks g) ROI.
Definition gzfread_runOI_arm_stmt : Prop :=
  forall g size nitems, OIG g -> 0 <= size -> 0 <= nitems ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZFREAD_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzfread_m strerr (@GzErrorS.gz_error_h) LK (DCF fuelA) hk fuelA (SFA g) fuelA size nitems g)
      (GzStateS.gz_blks g) ROI.
Definition gzungetc_runOI_arm_stmt : Prop :=
  forall g c, OIG g ->
    exists j, GzRunFacts.gz_runL GzRdDinvS.GZUNGETC_RUN_TICKS j ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m strerr (@GzErrorS.gz_error_h) LK (DCF fuelA) hk (SFA g) fuelA c g) (GzStateS.gz_blks g) ROI.
