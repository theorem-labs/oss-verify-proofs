(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzReadM GzReadFuel StrError GzErrorS GzRunBig DslZlibS
  GzReadBigPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Theorem gzread_big2 : forall (g : GzStateS.gzst) (len : Z) (f sf : nat),
  OIdef.OI_D (DslZlibS.ZO_gz g) -> 0 <= len <= Z.of_N DslZlibS.SC_IO ->
  GzRunBig.gz_big_run g (fun hk => GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h)
    (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f len g).
Proof.
  intros g len f sf OI _.
  apply (GzReadBigPf.big_run_of_step g (fun r => snd r) (fun _ => True) _ (fun _ => True)).
  apply GzReadBigPf.big_gzread. intros HM.
  apply OIdef.OI_D_gz in OI.
  destruct OI as (_ & [(_ & H & WQ & _) | (HW & _)] & _).
  - exact (GzReadBigPf.RBI_of_rhinv_wq g H WQ).
  - rewrite HM in HW. discriminate HW.
Qed.
