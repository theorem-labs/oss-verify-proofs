(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Sorting.Permutation Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterDirectModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzZeroLiftF GzZeroModelL DslZlibS.
Import ListNotations.
Local Open Scope Z_scope.

Lemma history {ptr} (d d':DState.dstate ptr DslZlibS.zt DslZlibS.zobj) log es g g' :
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)<2^32 ->
  List.NoDup (map fst (DState.d_blocks d)) ->
  log=rev es ->
  (forall x e,In (x,e) (DState.d_blocks d') ->
     In (x,e) (DState.d_blocks d) \/ exists req,In (ZHooksD.ZA x req) log) ->
  GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es ->
  Permutation (gz_blks g') (GzRunS.gz_kept (gz_blks g) es) ->
  GzZeroLiftF.gz_oldkeepF d d' /\
  (forall x, In x (gz_blks g') -> In x (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N x).
Proof.
  intros lo hi ids -> table events kept. split.
  - intros x e old found. destruct (table x e (ZliftTblF.blk_lookup_In x _ e found)) as [previous|[req grant]].
    + now apply ZliftTblF.blk_In_lookup.
    + apply (proj2 (in_rev es _)) in grant.
      pose proof (GzZeroModelL.granted_ge es _ [] _ x lo hi events (WriterDirectModelA.gwdA_za_granted es x req grant)). lia.
  - intros x present.
    exact (GzZeroModelL.kept_fresh es _ _ x lo hi events (Permutation_in x kept present)).
Qed.
