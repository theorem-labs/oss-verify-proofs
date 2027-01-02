(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRunFacts GzReadRun.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
Definition gz_skip_runW2_stmt : Prop :=
  forall g f sf, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runL 6 6 ZHooksD.G0 (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f g)
      (gz_blks g) (GzReadRun.rrelW g).
 
Definition gz_read_runW2_stmt : Prop :=
  forall g f sf len, 0 <= len < 2 ^ 64 -> GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f len g)
      (gz_blks g) (GzReadRun.rrelW g).
 
Definition gzread_runW2_stmt : Prop :=
  forall g f sf len, 0 <= len < 2 ^ 32 -> GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0 (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f len g)
      (gz_blks g) (GzReadRun.rrelW g).
