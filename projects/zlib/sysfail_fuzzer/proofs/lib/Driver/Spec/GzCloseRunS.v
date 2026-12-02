(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunFacts GzReadM GzWriteRun GzCloseM.
Import ListNotations.
Open Scope Z_scope.



Definition inf_end_free_stmt : Prop :=
  forall g extra, GzReadM.gz_rhinv g -> gz_size g <> 0 ->
    GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (gz_strm g)) (gz_strm_blks (gz_strm g) ++ extra)
      (fun _ kept => Permutation kept extra).



Definition def_end_free_stmt : Prop :=
  forall g extra, GzWriteRun.gz_wokw g -> gz_size g <> 0 -> gz_direct g = 0 ->
    GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (gz_strm g)) (gz_strm_blks (gz_strm g) ++ extra)
      (fun _ kept => Permutation kept extra).

 
Definition gzclose_ok (g : gzst) : Prop :=
  List.NoDup (gz_blks g)
  /\ ((gz_mode g = GZ_READ /\ GzReadM.gz_rhinv g) \/ (gz_mode g = GZ_WRITE /\ GzWriteRun.gz_wokw g))
  /\ (gz_size g = 0 -> gz_in g = None /\ gz_out g = None)
  /\ (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg).

 
Definition gzclose_run_stmt : Prop :=
  inf_end_free_stmt -> def_end_free_stmt ->
  forall g, gzclose_ok g ->
    GzRunS.gz_runS GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g) (gz_blks g)
      (fun _ kept => kept = []).
