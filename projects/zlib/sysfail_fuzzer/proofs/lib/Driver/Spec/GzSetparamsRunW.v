(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunFacts GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsM GzSetparamsRun.
Import ListNotations.
Open Scope Z_scope.

 
Definition sprel_w (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  GzSetparamsRun.sprel_m g r kept /\ (gz_mode (snd r) = GZ_WRITE -> GzWriteRun.gz_wokw (snd r)).

 
Definition gzsetparams_run_w_stmt : Prop :=
  forall g level strategy, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0
      (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g level strategy)
      (gz_blks g) (sprel_w g).
