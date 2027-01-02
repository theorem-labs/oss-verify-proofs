(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzReadM GzReadRun GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP DPSImg GzRepsC.
Open Scope Z_scope.

Lemma gz_rf_instP : forall m L p g,
  GzReadP.rep DPSImg.psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0) ->
  (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0) -> GzEAKeepLoad.gz_ea g ->
  GzRepsC.gz_rhinvC m L p g.
Proof.
  intros m L p g _ RH (WB & WQ & UI) CP SZ EA.
  exact (conj RH (conj WQ (conj UI (conj WB (conj CP (conj SZ EA)))))).
Qed.
