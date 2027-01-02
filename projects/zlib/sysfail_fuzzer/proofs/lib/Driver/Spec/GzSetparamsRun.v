(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunFacts GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsM.
Import ListNotations.
Open Scope Z_scope.

 
Definition sprel (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g.

 
Definition gzsetparams_run_stmt : Prop :=
  forall g level strategy, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0
      (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g level strategy)
      (gz_blks g) (sprel g).

 
Definition sprel_m (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  sprel g r kept /\ gz_mode (snd r) = gz_mode g.

 
Definition gzsetparams_run_mode_stmt : Prop :=
  forall g level strategy, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0
      (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g level strategy)
      (gz_blks g) (sprel_m g).
