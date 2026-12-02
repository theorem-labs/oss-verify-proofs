(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadComposeAU GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallAU. Module W:=GzReadSAUW2.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(gzfpA (tab d lib) p g).
Local Notation newids d g h:=(forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b).
Local Notation fresh d dx:=(forall b e,ZHooksD.blk_lookup b (d_blocks dx)=Some e ->
  ZHooksD.blk_lookup b (d_blocks d)=Some e \/ d_alloc_n d<=Z.of_N b).
Theorem join {rc:runConstT} resv D T L orig R Rx entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0 m st d lib fc g
  mx sx dx libx fcx h region Y K :
  0<D -> GzipBulkReadComposeAU.disjoint lib0 region -> F.pre resv D T L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B ->
  gz_in_heapA (tab d0 lib0) g0 lib0 ->
  F.post D sp tp L orig lb lib0 fk (fun a=>fp d0 lib0 p g0 a \/ region a) lo entry st d m lib fc B R ->
  C.gz_bkeepA d0 d lib0 (fp d0 lib0 p g0) -> C.gz_lkeepA d0 d lib0 lib -> W.blk_mkeepA g0 g (tab d0 lib0) (tab d lib) ->
  gz_self g=gz_self g0 -> newids d0 g0 g -> fresh d0 d -> d_alloc_n d0<=d_alloc_n d ->
  (forall a,Y a -> fp d lib p g a \/ region a) -> (forall a,K a -> fp d lib p g a) ->
  F.post D sp tp L R lb lib fk Y lo m sx dx mx libx fcx B Rx -> C.gz_bkeepA d dx lib K -> C.gz_lkeepA d dx lib libx ->
  W.blk_mkeepA g h (tab d lib) (tab dx libx) -> gz_self h=gz_self g -> newids d g h -> fresh d dx ->
  F.post D sp tp L orig lb lib0 fk (fun a=>fp d0 lib0 p g0 a \/ region a) lo entry sx dx mx libx fcx B Rx /\
  C.gz_bkeepA d0 dx lib0 (fp d0 lib0 p g0) /\ C.gz_lkeepA d0 dx lib0 libx /\ W.blk_mkeepA g0 h (tab d0 lib0) (tab dx libx) /\
  gz_self h=gz_self g0 /\ newids d0 g0 h /\ fresh d0 dx.
Proof.
  intros depth apart parent owned first b0 k0 map0 self0 members0 fresh0 clock write touched second b1 k1 map1 self1 members1 fresh1.
  pose proof parent as [(_ & relation & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ids & _) & _)].
  assert (listed:forall b e,ZHooksD.blk_lookup b (d_blocks d0)=Some e -> Z.of_N b<d_alloc_n d0).
  { intros b e hit;exact ((proj1 (Forall_forall _ _) ids) (b,e) (GzLiftSeqP.gzl_lookup_in _ _ _ hit)). }
  assert (earlier:forall b,In b (gz_blks g0) -> Z.of_N b<d_alloc_n d0).
  { intros b was. destruct ((proj1 (proj2 owned)) b was) as (k & found & _).
    eapply listed. exact (LibBlkMapKeepA.bmapA_lookup _ _ _ _ relation found). }
  destruct (GzipBulkReadComposeAU.through_handle resv region Y K D T L orig R Rx entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0
    st d m lib fc g sx dx mx libx fcx depth apart parent first b0 k0 self0 members0 write touched second b1 k1)
    as (effect & blocks & kept).
  { intros b e before after. destruct (fresh1 b e after) as [same|high];[exact same|specialize (listed _ _ before);lia]. }
  split;[exact effect|]. split;[exact blocks|]. split;[exact kept|]. split.
  - intros b was now. destruct (members1 b now) as [middle|high];[rewrite (map1 b middle now);apply map0;assumption|specialize (earlier _ was);lia].
  - split;[congruence|]. split.
    + intros b now. destruct (members1 b now) as [was|high];[exact (members0 b was)|right;lia].
    + intros b e now. destruct (fresh1 b e now) as [was|high];[exact (fresh0 b e was)|right;lia].
Qed.
