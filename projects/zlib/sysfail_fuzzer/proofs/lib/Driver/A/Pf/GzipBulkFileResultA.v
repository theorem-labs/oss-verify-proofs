(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzWriteSA GzRepsCA AddrAS GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadLoopA GzipBulkReadComposeA GzipReadFileReportedReturnA
  GzipGetcReadTraceA GzipReadRetryFactsA GzipAvailFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopA. Module F:=GzipAvailFrameA. Module Comp:=GzipBulkReadComposeA.
Local Notation io:=AddrAS.d_sc_io. Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(gzfpA (tab d lib) p g).
Local Notation window d lib p g n:=(fun a=>fp d lib p g a \/ GzReadP.in_buf io n a).
Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Theorem publish {rc:runConstT} resv D L orig R Rx entry st0 d0 lb lib0 fk lo B p n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  fc0 m st d lib fc g bytes h dx sx ms :
  let out:=Loop.finish n bytes h in let region:=GzReadP.in_buf io n in
  0<D -> Comp.disjoint lib0 region -> F.pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B ->
  hand entry d0 lib0 p g0 -> F.post D sp tp L orig lb lib0 fk (window d0 lib0 p g0 n) lo entry st d m lib fc B R ->
  GzCallA.gz_bkeepA d0 d lib0 (fp d0 lib0 p g0) -> GzCallA.gz_lkeepA d0 d lib0 lib -> gz_self g=gz_self g0 ->
  (forall b,In b (gz_blks g) -> In b (gz_blks g0) \/ d_alloc_n d0<=Z.of_N b) -> GzipReadRetryFactsA.fresh d0 d ->
  d_alloc_n d0<=d_alloc_n d -> GzipReadRetryFactsA.fresh d dx -> GzReadRun.gz_rdWB out ->
  GzipReadFileReportedReturnA.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 bytes out dx sx Rx ms ->
  Loop.exit D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (bytes,h,dx) sx Rx ms.
Proof.
  intros out region depth apart original source previous blocks0 lists0 self0 owners0 fresh0 clock recent backing
    (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & fr & fcx & mx & libx &
     physical & relative & lists & owned & keep & represented & data & _ & whole & amount).
  pose proof (GzipGetcReadTraceA.returned_handle dx libx mx p bytes out represented owned backing) as held.
  pose proof original as [(_ & oldtable & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  destruct (Comp.through_handle resv region (window d lib p g n) (fp d lib p g) D GzReadPW2.GZREAD_TICKS_W L orig R Rx
    entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0 st d m lib fc g sx dx mx libx fcx depth apart original previous blocks0 lists0
    self0 owners0 (fun _ hit=>hit) (fun _ hit=>hit) relative keep lists) as (post & allblocks & alllists).
  { intros id e first last. destruct (recent id e last) as [found|large];[exact found|].
    pose proof ((proj1 (Forall_forall _ _) (proj1 ids)) (id,e) (GzLiftSeqP.gzl_lookup_in _ _ _ first));cbn [fst] in *;lia. }
  assert (fresh:GzipReadRetryFactsA.fresh d0 dx).
  { intros id e last. destruct (recent id e last) as [middle|high];[apply fresh0;exact middle|right;lia]. }
  pose proof relative as [(_ & _ & _ & _ & heap & relation & _) _].
  pose proof (GzipReadRetryFactsA.map L Rx sx mx d0 dx lb lib0 libx fk g0 out heap oldtable relation ids (proj2 source) owned alllists fresh) as mapped.
  unfold Loop.exit;cbv zeta;fold out.
  exists u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fr,fcx,mx,libx.
  exact (conj physical (conj post (conj alllists (conj held (conj allblocks (conj data (conj mapped (conj whole amount)))))))).
Qed.
