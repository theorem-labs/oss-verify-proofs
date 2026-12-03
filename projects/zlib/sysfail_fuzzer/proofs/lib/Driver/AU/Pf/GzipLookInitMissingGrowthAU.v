(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDecompGrowth GzReadM ZliftBremsS LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookBufferReleaseAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=GzMallocCalleeSAU. Module F:=LookBufferReleaseAU.
Definition ids {A} (r:option (N*A)):=match r with Some (b,_)=>[b]|None=>[] end.
Definition field {A} (r:option (N*A)):=option_map (fun x=>(fst x,[]:list Z)) r.
Definition temporary {A B} (ri:option (N*A)) (ro:option (N*B)) g:=gz_set_out (field ro) (gz_set_in (field ri) g).

Lemma names {A B} (ri:option (N*A)) (ro:option (N*B)) g id :
  gz_in g=None -> gz_out g=None ->
  (In id (gz_blks (temporary ri ro g)) <-> In id (gz_blks g) \/ In id (ids ri) \/ In id (ids ro)).
Proof.
  intros emptyi emptyo;unfold gz_blks.
  destruct ri as [[bi fi]|],ro as [[bo fo]|];rewrite emptyi,emptyo;
  cbn [temporary field option_map fst gz_set_in gz_set_out gz_self gz_path_blk gz_in gz_out gz_msg gz_strm ids app In];tauto.
Qed.
Lemma rows n d lib r a dx libx mx : 0<=d_alloc_n d -> d_alloc_n d+1<2^31 ->
  M.malloc_resA n d lib r a dx libx mx ->
  exists new, d_blocks dx=new++d_blocks d /\ map fst new=ids r /\
    (forall id,In id (ids r) -> Z.of_N id=d_alloc_n d) /\ d_alloc_n dx=d_alloc_n d+1.
Proof.
  intros low high;destruct r as [[id dirty]|].
  - intros (ident & _ & _ & _ & k & _ & _ & _ & _ & -> & _). exists [(id,(fst (fst k),n))].
    split;[reflexivity|]. split;[reflexivity|]. split;[intros b [<-|[]];rewrite ident,Z2N.id by lia;reflexivity|].
    cbn [d_alloc_n sd_alloc_n];apply ZliftBremsS.m32_small;lia.
  - intros (_ & _ & ->);exists [];split;[reflexivity|]. split;[reflexivity|]. split;[intros id []|].
    cbn [d_alloc_n sd_alloc_n];apply ZliftBremsS.m32_small;lia.
Qed.

Theorem grown d d1 d2 live lib lib1 lib2 ri ro i o ni no m1 m2 g :
  gz_in g=None -> gz_out g=None -> 0<=d_alloc_n d -> d_alloc_n d+2<2^31 ->
  M.malloc_resA ni d lib ri i d1 lib1 m1 -> M.malloc_resA no d1 lib1 ro o d2 lib2 m2 ->
  d_blocks live=d_blocks d2 -> NoDup (map fst (d_blocks live)) ->
  GzipDecompGrowth.grew d live g (temporary ri ro g) /\ incl (gz_blks g) (gz_blks (temporary ri ro g)) /\
  (forall b,In b (ids ri) \/ In b (ids ro) -> d_alloc_n d<=Z.of_N b).
Proof.
  intros ei eo low high input output same unique.
  destruct (rows ni d lib ri i d1 lib1 m1 low ltac:(lia) input) as (ins & blocks1 & inames & ikeys & tick1).
  destruct (rows no d1 lib1 ro o d2 lib2 m2 ltac:(lia) ltac:(lia) output) as (outs & blocks2 & onames & okeys & tick2).
  assert (full:d_blocks live=outs++ins++d_blocks d) by now rewrite same,blocks2,blocks1.
  assert (old:NoDup (map fst (d_blocks d))).
  { rewrite full,!map_app in unique;apply NoDup_app_remove_l in unique;now apply NoDup_app_remove_l in unique. }
  assert (high_id:forall b,In b (ids ri) \/ In b (ids ro) -> d_alloc_n d<=Z.of_N b).
  { intros b [inside|inside];[rewrite (ikeys _ inside)|rewrite (okeys _ inside)];lia. }
  split.
  - split.
    + intros b e known;eapply GzLiftSeqP.gzl_in_lookup;[exact unique|]. rewrite full;
      apply in_or_app;right;apply in_or_app;right;now apply GzLiftSeqP.gzl_lookup_in.
    + split.
      * intros b e hit;apply GzLiftSeqP.gzl_lookup_in in hit;rewrite full in hit.
        apply in_app_or in hit as [outrow|rest];[right;apply high_id;right;rewrite <-onames;exact (in_map fst _ _ outrow)|].
        apply in_app_or in rest as [inrow|prior];[right;apply high_id;left;rewrite <-inames;exact (in_map fst _ _ inrow)|].
        left;now apply GzLiftSeqP.gzl_in_lookup.
      * split;[reflexivity|]. intros b member;apply (names _ _ _ _ ei eo) in member;destruct member as [prior|new];[now left|right;now apply high_id].
  - split;[intros id present;apply (names _ _ _ _ ei eo);now left|exact high_id].
Qed.
