(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzErrorS StrError GzReadM GzReadFuel GzReadRun.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
Definition gz_mpL (g : gzst) : Z :=
  if GzReadM.gz_serious g then
    (if gz_again g =? 0 then 0
     else if (GzReadRun.gz_dead g && negb (gz_how g =? LOOK)) || (gz_avail_in g =? 0) then 1 else 2)
  else (if GzReadRun.gz_atE g then 1 else 2).
Definition gz_psiL (g : gzst) : Z := GzReadRun.gz_phi g + gz_mpL g.
Definition gz_fetch_nL (g : gzst) (r : Z * gzst) : Z :=
  if GzReadRun.gz_exitR r then gz_psiL g else gz_psiL g - gz_psiL (snd r) + GzReadRun.gz_chg g.



Definition gz_fetch_runPdL_stmt : Prop :=
  forall g f, GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runLd (gz_fetch_nL g) 5 ZHooksD.G0
      (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
      (gz_blks g)
      (fun r kept => GzReadRun.rrelW g r kept
         /\ (GzReadRun.gz_exitR r = false -> gz_psiL (snd r) <= gz_psiL g)
         /\ (GzReadRun.gz_atE g = true -> gz_how g <> COPY -> gz_have (snd r) = 0)
         /\ (fst r = 0 -> GzReadM.gz_serious (snd r) = true ->
               GzReadM.gz_serious g = true \/ (gz_err (snd r) = Z_MEM_ERROR /\ GzReadRun.gz_atE (snd r) = true))).
