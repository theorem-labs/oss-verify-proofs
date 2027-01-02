(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcIdleAU GzipGetsFetchFrameAU GzipGetsNativeFetchAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module F := GzipGetsFetchFrameAU.
Module N := GzipGetsNativeFetchAU.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation window d lib p g := (fun a=>fp d lib p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a).

Theorem join_from_kept {rc:runConstT} resv D T Tnext L R Rx m mm final st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g h next :
  0<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  pre resv D Tnext L Rx mm sx dx lb libx fk ra sp tp fcx lo B -> handle mm dx libx p h ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mm libx fcx B Rx -> GzCallAU.gz_lkeepA d dx lib libx ->
  GzCallAU.gz_bkeepA d dx lib (fp d lib p g) -> gz_self h=gz_self g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) -> d_alloc_n d<=d_alloc_n dx ->
  gz_self next=gz_self h -> gz_blks next=gz_blks h ->
  post D sp tp L Rx lb libx fk (fun a=>fp dx libx p h a \/ GzReadP.no_buf a) lo mm sx dx final libx fcx B Rx ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx final libx fcx B Rx.
Proof.
  intros depth entry hand before live outer kept keeps self owned alloc self_next blocks put.
  assert (framed:F.tracked D L lb fk lo B p 0 sp tp R m d lib g Rx mm sx dx libx h).
  { split.
    - exists fcx. eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact outer|intros;now left].
    - split;[|exact (conj kept (conj self (conj owned alloc)))].
      intros b e named;destruct (keeps b e named) as [survived|changed];[now left|right].
      intros k member ptr a hit;left;exact (changed k member ptr a hit). }
  assert (write:post D sp tp L Rx lb libx fk (window dx libx p h) lo mm sx dx final libx fcx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact put|intros a [yes|no];[now left|contradiction]]. }
  destruct (F.stored D L lb fk lo B p 0 ra sp tp resv T R m st d lib g fc entry depth Tnext Rx mm sx dx libx h fcx final next
    framed before live self_next blocks write) as [(unused & [final_post _]) _].
  eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact (conj final_post (proj2 put))|].
  intros a [yes|empty];[exact yes|unfold GzReadP.in_buf in empty;lia].
Qed.

Theorem join {rc:runConstT} resv D T Tnext L R Rx m mm final st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g h next :
  0<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  pre resv D Tnext L Rx mm sx dx lb libx fk ra sp tp fcx lo B -> handle mm dx libx p h ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mm libx fcx B Rx -> GzCallAU.gz_lkeepA d dx lib libx ->
  N.fresh_blocks d dx -> N.kept_blocks d dx g -> gz_self h=gz_self g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) -> d_alloc_n d<=d_alloc_n dx ->
  gz_self next=gz_self h -> gz_blks next=gz_blks h ->
  post D sp tp L Rx lb libx fk (fun a=>fp dx libx p h a \/ GzReadP.no_buf a) lo mm sx dx final libx fcx B Rx ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx final libx fcx B Rx.
Proof.
  intros depth entry hand before live outer kept fresh old self owned alloc self_next blocks put.
  eapply (join_from_kept resv D T Tnext L R Rx m mm final st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g h next);try eassumption.
  pose proof (proj1 outer) as (_ & _ & _ & _ & _ & tables & _).
  exact (F.kept D T R L m st d lb lib fk ra sp tp fc lo B resv p g dx libx h entry hand tables (proj2 live) self fresh old).
Qed.
