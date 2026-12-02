(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzRunS GzWriteRun GzWrite_m GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
Import ListNotations.
Open Scope Z_scope.

Definition gzprintf_run_stmt : Prop :=
  forall (g : GzStateS.gzst) (fmt : N) (a : Z) (str : list Z) (wc : Z),
    (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) -> GzWrite_m.byte_list str ->
    GzRunS.gz_runS 16 16 ZHooksD.G0
      (fun hk => GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt fmt) (GzPrintfArmS.pf_args fmt a str wc)) (GzStateS.gz_blks g)
      (fun r kept => (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.wrel g r kept)
                     /\ (GzStateS.gz_mode g <> GzStateS.GZ_WRITE -> r = (GzPrintf_m.Z_STREAM_ERROR, g) /\ Permutation (GzStateS.gz_blks g) kept)).
