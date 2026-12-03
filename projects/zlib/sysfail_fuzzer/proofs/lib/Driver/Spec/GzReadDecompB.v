(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzErrorS StrError GzReadM GzReadFuel GzReadRun
  GzReadRunL GzReadDecompL.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.

Definition gz_decomp_user_runPdS_stmtB : Prop :=
  forall g f n, 0 < n -> n < 2 ^ 32 -> GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> gz_how g = GZIP ->
    GzReadM.gz_serious g = true ->
    GzRunFacts.gz_runLd (GzReadRun.gz_decomp_user_nS g) 2 ZHooksD.G0
      (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n) (gz_blks g)
      (fun r kept => GzReadRun.rrelUW g r kept
         /\ ((fst (fst r) =? -1) = false -> GzReadRun.gz_phi (snd r) <= GzReadRun.gz_phi g)
         /\ GzReadM.gz_serious (snd r) = true
         /\ gz_have (snd r) <= n).

Definition gz_decomp_user_runPdL_stmtB : Prop :=
  forall g f n, 0 < n -> n < 2 ^ 32 -> GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> gz_how g = GZIP ->
    GzReadRun.gz_atE g = false -> GzReadM.gz_serious g = false ->
    GzRunFacts.gz_runLd (GzReadDecompL.gz_decomp_user_nL g) 2 ZHooksD.G0
      (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n) (gz_blks g)
      (fun r kept => GzReadRun.rrelUW g r kept
         /\ ((fst (fst r) =? -1) = false -> GzReadRunL.gz_psiL (snd r) <= GzReadRunL.gz_psiL g)
         /\ (fst (fst r) = 0 -> GzReadM.gz_serious (snd r) = true ->
               gz_err (snd r) = Z_MEM_ERROR /\ GzReadRun.gz_atE (snd r) = true)
         /\ gz_have (snd r) <= n).
