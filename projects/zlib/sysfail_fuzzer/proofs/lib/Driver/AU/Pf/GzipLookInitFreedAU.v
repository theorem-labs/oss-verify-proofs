(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZliftBremsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookBufferReleaseAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=GzMallocCalleeSAU. Module F:=LookBufferReleaseAU.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation drop b d:=(F.after (Some b) d). Local Notation strip b d lib:=(F.labels (Some b) d lib).

Theorem table d d1 d2 alive lib lib1 lib2 m1 m2 bi fi bo fo i o ni no :
  let once:=drop bo alive in let remaining:=strip bo alive lib2 in let released:=drop bi once in let kept:=strip bi once remaining in
  0<=d_alloc_n d -> d_alloc_n d+2<2^31 ->
  M.malloc_resA ni d lib (Some (bi,fi)) i d1 lib1 m1 -> M.malloc_resA no d1 lib1 (Some (bo,fo)) o d2 lib2 m2 ->
  d_blocks alive=d_blocks d2 ->
  bi<>bo /\ F.pointer (Some bi) alive lib2 i ni /\ F.pointer (Some bo) alive lib2 o no /\
  d_blocks released=d_blocks d /\ kept=lib.
Proof.
  intros once remaining released kept lower upper grant1 grant2 no_state.
  pose proof (F.allocated _ _ _ _ _ _ _ _ grant1) as input;pose proof (F.allocated _ _ _ _ _ _ _ _ grant2) as output.
  destruct grant1 as (id1 & _ & _ & _ & obj1 & _ & lib_1 & _ & _ & ds1 & _).
  destruct grant2 as (id2 & _ & _ & _ & obj2 & _ & lib_2 & _ & _ & ds2 & _).
  assert (next:d_alloc_n d1=d_alloc_n d+1) by (rewrite ds1;cbn [d_alloc_n sd_alloc_n];apply ZliftBremsS.m32_small;lia).
  assert (different:bi<>bo).
  { intros equal;apply (f_equal Z.of_N) in equal;rewrite id2,id1,next,!Z2N.id in equal by lia;lia. }
  split;[exact different|]. split.
  - destruct input as [pid hit];exists pid. rewrite no_state,ds2,lib_2;cbn [d_blocks sd_alloc_n sd_blocks sd_t bmapA].
    rewrite (proj2 (N.eqb_neq bo bi) ltac:(congruence));exact hit.
  - split;[destruct output as [pid hit];exists pid;now rewrite no_state|].
    unfold kept,released,once,remaining;cbn [F.after F.labels d_blocks sd_blocks].
    rewrite no_state,ds2,ds1;cbn [d_blocks sd_alloc_n sd_blocks sd_t blk_remove];rewrite !N.eqb_refl.
    split;[cbn [blk_remove];now rewrite N.eqb_refl|rewrite lib_2,lib_1;repeat progress (cbn [lremA blk_remove];rewrite ?N.eqb_refl);reflexivity].
Qed.
