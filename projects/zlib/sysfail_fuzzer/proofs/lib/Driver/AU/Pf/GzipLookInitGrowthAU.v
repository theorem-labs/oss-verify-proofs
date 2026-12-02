(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDecompGrowth ZliftBremsS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=GzMallocCalleeSAU. Module Cells:=GzipLookInitCellsAU.

Lemma included g bi fi bo fo z ist : GzReadM.gz_rhinv g -> gz_size g=0 ->
  incl (gz_blks g) (gz_blks (Cells.state g bi fi bo fo (GzInf z ist))).
Proof.
  intros rh zero b owned. pose proof rh as (_ & _ & bufs & _).
  destruct bufs as [(_ & ei & eo)|(pos & _)];[|lia]. pose proof (GzReadM.gz_rhinv_nostrm g rh zero) as es.
  apply (Permutation_in b (Permutation_sym (GzLookAllocU.la_g1_perm g bi fi bo fo (GzInf z ist) ei eo es))).
  apply in_or_app;now left.
Qed.

Theorem estate d d1 d2 done lib lib1 lib2 m1 m2 bi fi bo fo i o g z ist nb :
  0<=d_alloc_n d -> d_alloc_n d+2<2^31 ->
  M.malloc_resA (gz_want g) d lib (Some (bi,fi)) i d1 lib1 m1 ->
  M.malloc_resA (2*gz_want g) d1 lib1 (Some (bo,fo)) o d2 lib2 m2 ->
  d_blocks done=nb++d_blocks d2 -> List.NoDup (map fst (d_blocks done)) ->
  (forall id,In id (map fst nb) -> d_alloc_n d2<=Z.of_N id) -> Permutation (map fst nb) (LibRepA.inf_blksA ist) ->
  GzReadM.gz_rhinv g -> gz_size g=0 -> GzipDecompGrowth.grew d done g (Cells.state g bi fi bo fo (GzInf z ist)).
Proof.
  intros lo room (ebi & _ & _ & _ & ki & _ & _ & _ & _ & ds1 & _) (ebo & _ & _ & _ & ko & _ & _ & _ & _ & ds2 & _)
    added distinct range inf rh zero.
  assert (n1:d_alloc_n d1=d_alloc_n d+1) by (rewrite ds1;cbn [d_alloc_n sd_alloc_n];apply ZliftBremsS.m32_small;lia).
  assert (n2:d_alloc_n d2=d_alloc_n d+2) by (rewrite ds2;cbn [d_alloc_n sd_alloc_n];rewrite n1,ZliftBremsS.m32_small by lia;lia).
  assert (rb:d_alloc_n d<=Z.of_N bi) by (rewrite ebi,Z2N.id by lia;lia).
  assert (ro:d_alloc_n d<=Z.of_N bo) by (rewrite ebo,n1,Z2N.id by lia;lia).
  rewrite ds2,ds1 in added;cbn [d_blocks sd_alloc_n sd_t sd_blocks] in added.
  rewrite added,map_app in distinct.
  assert (oldnd:List.NoDup (map fst (d_blocks d))) by (apply NoDup_app_remove_l in distinct;cbn [map fst] in distinct;inversion distinct as [|? ? ? nd];inversion nd;assumption).
  split.
  - intros b e before;apply GzLiftSeqP.gzl_in_lookup;[now rewrite added,map_app|].
    rewrite added;apply in_or_app;right;right;right;now apply GzLiftSeqP.gzl_lookup_in.
  - split.
    + intros b e hit;apply GzLiftSeqP.gzl_lookup_in in hit;rewrite added in hit;apply in_app_or in hit as [fresh|[eqo|[eqi|old]]].
      * right;pose proof (range b (in_map fst _ _ fresh));lia.
      * injection eqo as -> _;now right.
      * injection eqi as -> _;now right.
      * left;now apply GzLiftSeqP.gzl_in_lookup.
    + split;[reflexivity|]. intros b member. pose proof rh as (_ & _ & bufs & _).
      destruct bufs as [(_ & ei & eo)|(pos & _)];[|lia]. pose proof (GzReadM.gz_rhinv_nostrm g rh zero) as es.
      pose proof (GzLookAllocU.la_g1_perm g bi fi bo fo (GzInf z ist) ei eo es) as ids.
      apply (Permutation_in b ids) in member. apply in_app_or in member as [before|[eqi|[eqo|state]]];[now left|subst b;now right|subst b;now right|].
      right;pose proof (range b (Permutation_in b (Permutation_sym inf) state));lia.
Qed.
