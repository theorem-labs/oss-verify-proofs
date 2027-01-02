(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileStartFrameA GzipReadFileReportedReturnA
  GzipReadRetryFrameA GzipReadRetryFactsA.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module Return := GzipReadFileReportedReturnA.
Local Notation io := AddrAS.d_sc_io.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (gzfpA (lm d lib) p g).
Local Notation X d lib p g n := (fun a=>fp d lib p g a \/ GzReadP.in_buf io n a).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).

Section Caller.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Local Lemma prefix_lookup resv D T L R R1 R2 m st d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fc mid st1 d1 lib1 fc1 h st2 d2 bytes v ms :
  0<D -> 0<=n<=32768 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st1 d1 mid lib1 fc1 B R1 ->
  GzCallA.gz_bkeepA d d1 lib (fp d lib p g) -> GzCallA.gz_lkeepA d d1 lib lib1 ->
  gz_self h=gz_self g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) ->
  GzipReadRetryFactsA.fresh d d1 ->
  (forall x e,ZHooksD.blk_lookup x (DState.d_blocks d2)=Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d1)=Some e \/ DState.d_alloc_n d<=Z.of_N x) ->
  Return.result D L R1 mid d1 lb lib1 fk p h n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    bytes v d2 st2 R2 ms ->
  Return.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    bytes v d2 st2 R2 ms.
Proof.
  intros deep width entry start first b1 k1 self owner fresh subsequent
    (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & fr & fcx & final & libx &
       returned & last & listed & live & kept & fields & data & mapped & window & amount).
  pose proof entry as [(_ & relation & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  assert (middle:forall x e,ZHooksD.blk_lookup x (DState.d_blocks d)=Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d2)=Some e -> ZHooksD.blk_lookup x (DState.d_blocks d1)=Some e).
  { intros x e old new. destruct (subsequent x e new) as [present|allocated];[exact present|].
    destruct ids as [limits _]. apply GzLiftSeqP.gzl_lookup_in in old.
    rewrite Forall_forall in limits. specialize (limits _ old);cbn [fst] in limits;lia. }
  assert (both_fresh:GzipReadRetryFactsA.fresh d d2).
  { intros x e new. destruct (subsequent x e new) as [present|allocated];[apply fresh;exact present|now right]. }
  pose proof (GzipReadRetryFrameA.through_handle resv (X d1 lib1 p h n) (fp d1 lib1 p h)
    D T L R R1 R2 m st d lb lib fk ra sp tp fc lo B p g n st1 d1 mid lib1 fc1 h st2 d2 final libx fcx
    deep width entry first b1 k1 self owner (fun _ witness=>witness) (fun _ witness=>witness)
    last kept listed middle) as (whole & blocks & both).
  pose proof whole as [(_ & _ & _ & _ & heap & rel_final & _) _].
  pose proof (GzipReadRetryFactsA.map L R2 st2 final d d2 lb lib libx fk g v heap relation rel_final ids
    (proj2 start) live both both_fresh) as original_map.
  exists u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fr,fcx,final,libx.
  exact (conj returned (conj whole (conj both (conj live (conj blocks (conj fields (conj data (conj original_map (conj window amount))))))))).
Qed.

Lemma prefix_after resv D T L R R1 R2 m st d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fc mid st1 d1 lib1 fc1 h st2 d2 bytes v ms :
  0<D -> 0<=n<=32768 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st1 d1 mid lib1 fc1 B R1 ->
  GzCallA.gz_bkeepA d d1 lib (fp d lib p g) -> GzCallA.gz_lkeepA d d1 lib lib1 ->
  gz_self h=gz_self g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) ->
  GzipReadRetryFactsA.fresh d d1 ->
  DState.d_alloc_n d<=DState.d_alloc_n d1 -> GzipReadRetryFactsA.fresh d1 d2 ->
  Return.result D L R1 mid d1 lb lib1 fk p h n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    bytes v d2 st2 R2 ms ->
  Return.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    bytes v d2 st2 R2 ms.
Proof.
  intros deep width entry hand first bkeep lkeep self owner fresh clock later result.
  eapply prefix_lookup;[exact deep|exact width|exact entry|exact hand|exact first|exact bkeep|exact lkeep|exact self|
    exact owner|exact fresh| |exact result].
  intros x e final. destruct (later x e final) as [kept|new];[now left|right;lia].
Qed.

Lemma prefix resv D T L R R1 m st d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fc mid st1 d1 lib1 fc1 h bytes v ms :
  0<D -> 0<=n<=32768 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st1 d1 mid lib1 fc1 B R1 ->
  GzCallA.gz_bkeepA d d1 lib (fp d lib p g) -> GzCallA.gz_lkeepA d d1 lib lib1 ->
  gz_self h=gz_self g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) ->
  GzipReadRetryFactsA.fresh d d1 ->
  Return.result D L R1 mid d1 lb lib1 fk p h n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    bytes v d1 st1 R1 ms ->
  Return.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    bytes v d1 st1 R1 ms.
Proof.
  intros deep width entry hand first bkeep lkeep self owner fresh result.
  eapply prefix_lookup;[exact deep|exact width|exact entry|exact hand|exact first|exact bkeep|exact lkeep|exact self|
    exact owner|exact fresh|intros;now left|exact result].
Qed.
End Caller.
