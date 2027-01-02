(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcV GzDcL0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
Import ListNotations.
Open Scope Z_scope.

Definition grew {ptr t obj:Type} (d dx:DState.dstate ptr t obj) g h :=
  (forall id e,ZHooksD.blk_lookup id (DState.d_blocks d)=Some e -> ZHooksD.blk_lookup id (DState.d_blocks dx)=Some e) /\
  (forall id e,ZHooksD.blk_lookup id (DState.d_blocks dx)=Some e ->
      ZHooksD.blk_lookup id (DState.d_blocks d)=Some e \/ DState.d_alloc_n d<=Z.of_N id) /\
  gz_self h=gz_self g /\ (forall id,In id (gz_blks h) -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id).

Theorem inflate {ptr t obj:Type} (d dx:DState.dstate ptr t obj) g z ist ans nb acc :
  DState.d_blocks dx=nb++DState.d_blocks d -> List.NoDup (map fst (DState.d_blocks dx)) ->
  (forall id,In id (map fst nb) -> DState.d_alloc_n d<=Z.of_N id) ->
  gz_strm g=GzInf z ist -> Permutation (map fst nb++LibInvD.inf_blks ist) (LibInvD.inf_blks (fst (fst ans))) ->
  grew d dx g (GzDcL0.dg2 acc g ans).
Proof.
  intros added unique range stream keys.
  assert (old:List.NoDup (map fst (DState.d_blocks d))).
  { rewrite added,map_app in unique;now apply NoDup_app_remove_l in unique. }
  split.
  - intros id e before. apply GzLiftSeqP.gzl_in_lookup;[exact unique|]. rewrite added;apply in_or_app;right.
    now apply GzLiftSeqP.gzl_lookup_in.
  - split.
    + intros id e after. apply GzLiftSeqP.gzl_lookup_in in after;rewrite added in after;apply in_app_or in after as [recent|before].
      * right;apply range;exact (in_map fst _ _ recent).
      * left;now apply GzLiftSeqP.gzl_in_lookup.
    + assert (codes:forall id,In id (gz_blks (GzDcL0.dg2c g ans)) -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id).
      { intros id inside. destruct (GzDcV.blks_dg2c_cases g ans z ist (map fst nb) id stream keys inside) as [new|same];
          [right;now apply range|now left]. }
      rewrite GzDcL0.dg2_eq;destruct (0<?Z.of_nat (length (GzDcL0.dacc acc ans)));exact (conj eq_refl codes).
Qed.
