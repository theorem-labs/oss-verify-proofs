(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS ZHooksS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU GzReadSAU GzReadSAUW2 GzCallAU GzDpostSeqAU GzDpostMonoAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadSeekModelAU GzipBulkReadHistoryAU
  GzipBulkReadComposeAU GzipBulkFetchBufferAU GzipGetsFetchFrameAU GzipBulkReadLoopAU
  GzipAvailFrameAU GzipBulkReadStackAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module Loop:=GzipBulkReadLoopAU. Module C:=GzCallAU.
Module W:=GzReadSAUW2. Module Seek:=GzipBulkReadSeekModelAU. Module Buffer:=GzipBulkFetchBufferAU.
Local Notation img:=psegsAUS. Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(gzfpA (tab d lib) p g).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation time:=GzReadPW2.GZREAD_TICKS_W.
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition current D L R entry d lb lib fk lo B p base n g ra sp tp Rx mx sx dx libx fcx h :=
  F.pre resv D (Loop.budget d dx) L Rx mx sx dx lb libx fk ra sp tp fcx lo B /\ pin mx tp /\ hand mx dx libx p h /\
  W.rd_f2sA h dx /\ Buffer.output base n [] mx /\
  F.post D sp tp L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.in_buf base n a) lo entry sx dx mx libx fcx B Rx /\
  C.gz_lkeepA d dx lib libx /\ C.gz_bkeepA d dx lib (fp d lib p g) /\ W.blk_mkeepA g h (tab d lib) (tab dx libx).

Theorem record D L R Rx entry mid mx st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g base n code h junk f :
  0<D -> 0<n<=32768 -> GzipBulkReadComposeAU.disjoint lib (GzReadP.in_buf base n) -> Buffer.destination base n fk ->
  F.pre resv D time L R entry st d lb lib fk ra sp tp fc lo B -> hand entry d lib p g ->
  F.pre resv D time L R mid st d lb lib fk ra sp tp fc lo B -> hand mid d lib p g -> rw_cells img mid base [CB (Z.to_nat n) junk] ->
  F.post D sp tp L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.in_buf base n a) lo entry st d mid lib fc B R ->
  F.post D sp tp L R lb lib fk (fp d lib p g) lo mid sx dx mx libx fcx B Rx ->
  F.pre resv D (Loop.budget d dx) L Rx mx sx dx lb libx fk ra sp tp fcx lo B -> pin mx tp -> hand mx dx libx p h ->
  W.rd_f2sA h dx -> W.blk_mkeepA g h (tab d lib) (tab dx libx) -> C.gz_lkeepA d dx lib libx ->
  LazyCallRegion.agrees img GzipGetsNativeFetchAU.destination mid mx -> Seek.facts f d n g code h dx ->
  current D L R entry d lb lib fk lo B p base n g ra sp tp Rx mx sx dx libx fcx h.
Proof.
  intros deep width apart placed pre0 held0 pre1 held1 dst first second pre2 pin2 held2 file2 maps listing same facts.
  destruct (proj1 facts) as (fresh & kept & self & members & lower & ending & size & spent).
  pose proof second as [(_ & _ & _ & _ & heap & rel & _) _].
  pose proof (GzipGetsFetchFrameAU.kept D time R L mid st d lb lib fk ra sp tp fc lo B resv p g dx libx h
    pre1 held1 rel (proj2 held2) self fresh kept) as fixed.
  assert (joined:F.post D sp tp L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.in_buf base n a) lo entry sx dx mx libx fcx B Rx).
  { eapply (proj1 (GzipBulkReadComposeAU.through_handle resv (GzReadP.in_buf base n) (fp d lib p g) (fp d lib p g)
      D time L R R Rx entry st d lb lib fk ra sp tp fc lo B p g st d mid lib fc g sx dx mx libx fcx
      deep apart pre0 first ltac:(intros id e before;now left) ltac:(intros id e b _ _ mapped;eapply bmapA_In;exact mapped)
      eq_refl ltac:(intros;now left) ltac:(intros;now left) ltac:(intros;assumption) second fixed listing ltac:(intros;assumption))). }
  assert (before:Buffer.output base n [] mid).
  { pose proof (rw_cells_bound img mid base _ dst) as extent. change (0<=base /\ base+Z.of_nat (Z.to_nat n+0)<=2^64) in extent.
    rewrite Nat.add_0_r,Z2Nat.id in extent by lia.
    unfold Buffer.output. cbn [length Z.of_nat]. rewrite Z.add_0_r,Z.sub_0_r.
    split;[unfold GzReadSAU.buf_bytesA;split;[split;[cbn;tauto|apply bytes_at_nil;lia]|];unfold wr_at;split;[lia|];split;[cbn;lia|intros i hit;cbn in hit;lia]|now exists junk]. }
  pose proof (Buffer.preserve base n [] mid mx L Rx (ModelA.psa_m sx) lb libx fk placed ltac:(cbn;lia) ltac:(lia) before same heap) as bytes.
  exact (conj pre2 (conj pin2 (conj held2 (conj file2 (conj bytes (conj joined (conj listing (conj fixed maps)))))))).
Qed.

Lemma stack D L R entry d lb lib fk lo B p base n g ra sp tp Rx mx mf sx dx libx fcx h :
  4368<=D -> 0<n<=32768 -> (base+n<=lo \/ bv_unsigned sp<=base) ->
  current D L R entry d lb lib fk lo B p base n g ra sp tp Rx mx sx dx libx fcx h ->
  munch [(lo,bv_unsigned sp)] mx mf -> wmono img mx mf -> mem_inv img mf ->
  current D L R entry d lb lib fk lo B p base n g ra sp tp Rx mf sx dx libx fcx h.
Proof.
  intros deep width away (pre & pinned & held & files & bytes & first & listing & kept & maps) writes mono valid.
  destruct (GzipBulkReadStackAU.run resv D (Loop.budget d dx) L Rx mx mf sx dx lb libx fk ra sp tp fcx lo B p h
    deep pre pinned held writes mono valid) as (effect & after & pinned2 & held2).
  set (window:=fun a=>fp d lib p g a \/ GzReadP.in_buf base n a).
  assert (joined:F.post D sp tp L R lb lib fk window lo entry sx dx mf libx fcx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply GzCallInstSAU.gzc_apres_monoA| |].
    - eapply GzDpostSeqAU.gz_call_post_transA;[apply GzCallInstSAU.gzc_apres_transA|apply GzCallInstSAU.gzc_apres_monoA|
        apply GzCallInstSAU.gzc_apres_listA|exact first|exact (effect window)].
    - intros a [hit|hit];exact hit. }
  assert (out:Buffer.output base n [] mf).
  { unfold Buffer.output in bytes |- *. cbn [length Z.of_nat] in bytes |- *. rewrite Z.add_0_r,Z.sub_0_r in bytes |- *.
    destruct bytes as [data [junk suffix]]. split.
    - eapply rw_cells_transport;[exact data|exact writes|exact mono|]. change ((base+0<=lo \/ bv_unsigned sp<=base) /\ True). intuition lia.
    - exists junk;eapply rw_cells_transport;[exact suffix|exact writes|exact mono|].
      cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r,Z2Nat.id by lia. intuition lia. }
  exact (conj after (conj pinned2 (conj held2 (conj files (conj out (conj joined (conj listing (conj kept maps)))))))).
Qed.

Lemma contents D f L R entry d lb lib fk lo B p base n g ra sp tp Rx mx sx dx libx fcx h :
  0<n<=32768 -> GzBoundS.gz_bndU g -> 0<=gz_have g -> gz_skip h=0 ->
  Seek.facts f d n g 0 h dx ->
  current D L R entry d lb lib fk lo B p base n g ra sp tp Rx mx sx dx libx fcx h ->
  Loop.contents resv D L R entry d lb lib fk lo B p base n g ra sp tp Rx mx sx dx libx fcx h [] /\ Loop.ticks f d n f [] h dx.
Proof.
  intros width [_ bound] have clear (seen & cond & mode & high & tick)
    (pre & pinned & held & files & bytes & post & listing & kept & maps).
  destruct seen as (fresh & live & self & members & low & pos & size & spent).
  split;[|exact (tick eq_refl files)]. unfold Loop.contents. cbn [length Z.of_nat]. rewrite Z.add_0_r,Z.sub_0_r.
  destruct bytes as [data suffix]. cbn [length Z.of_nat] in suffix;rewrite Z.add_0_r,Z.sub_0_r in suffix.
  repeat first [solve [eassumption]|solve [unfold GzReadP.GZREAD_TICKS_S;lia]|solve [unfold GzBoundS.gz_sum in bound;lia]|split].
Qed.
End Frame.
