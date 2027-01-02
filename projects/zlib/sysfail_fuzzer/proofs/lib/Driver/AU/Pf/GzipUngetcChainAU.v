(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzipUngetcRetryModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharErrorStateAU PublicWriteFrameAU GzWriteIdlePfAU GzipReadRetryReportAU GzipGetcCallerAU GzipGetcIdleAU GzipGetsFetchFrameAU GzipGetsNativeFetchAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU AddrAUS.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module F := GzipGetsFetchFrameAU.
Module N := GzipGetsNativeFetchAU.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU.
Local Notation err d lib p g := (GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation pin m := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m (Z_to_bv 64 RATP_A)).
Local Notation thread := (Z_to_bv 64 RATP_A).

Lemma current {rc:runConstT} resv D T Tnext L R Rx m mm st sx d dx lb lib libx fk ra sp fc fcx lo B p g h :
  0<D -> bv_unsigned ra mod 2=0 ->
  pre resv D T L R m st d lb lib fk ra sp thread fc lo B -> pin m -> handle m d lib p g ->
  post D sp thread L R lb lib fk (fp d lib p g) lo m sx dx mm libx fcx B Rx ->
  GzCallAU.gz_bkeepA d dx lib (fp d lib p g) -> GzCallAU.gz_lkeepA d dx lib libx ->
  gz_self h=gz_self g -> (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) ->
  d_sched32 dx=d_sched32 d -> d_cfg dx=d_cfg d -> d_alloc_n d<=d_alloc_n dx -> d_alloc_n dx+Tnext<2^31 ->
  F.tracked D L lb fk lo B p 0 sp thread R m d lib g Rx mm sx dx libx h /\
  pre resv D Tnext L Rx mm sx dx lb libx fk ra sp thread fcx lo B /\ pin mm.
Proof.
  intros depth even entry pinned old outer keep listed self owned sch cfg count budget.
  assert (with_io:post D sp thread L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a)
    lo m sx dx mm libx fcx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact outer|intros;now left]. }
  split.
  - split;[now exists fcx|]. split;[|exact (conj listed (conj self (conj owned count)))].
    intros b e before. destruct (keep b e before) as [same|touched];[now left|right].
    intros k member ptr a hit;left;exact (touched k member ptr a hit).
  - exact (GzipReadRetryReportAU.next_budget resv D T Tnext L R Rx m mm st sx d dx lb lib libx fk ra sp fc fcx
      lo B p g 0 ra even depth ltac:(lia) entry pinned old with_io sch cfg count budget).
Qed.

Lemma after_clear {rc:runConstT} resv D small T Tnext L R Rx m mm st sx d dx lb lib libx fk ra sp fc fcx lo B p g h :
  0<small<=D -> (bv_unsigned sp-small) mod 8=0 -> bv_unsigned ra mod 2=0 ->
  pre resv D T L R m st d lb lib fk ra sp thread fc lo B -> pin m -> handle m d lib p g ->
  post small sp thread L R lb lib fk (err d lib p g) lo m sx dx mm libx fcx B Rx ->
  GzCallAU.gz_bkeepA d dx lib (err d lib p g) -> GzCallAU.gz_lkeepA d dx lib libx ->
  h=gz_error_m g 0 None None -> d_sched32 dx=d_sched32 d -> d_cfg dx=d_cfg d -> d_alloc_n dx=d_alloc_n d ->
  d_alloc_n dx+Tnext<2^31 ->
  F.tracked D L lb fk lo B p 0 sp thread R m d lib g Rx mm sx dx libx h /\
  pre resv D Tnext L Rx mm sx dx lb libx fk ra sp thread fcx lo B /\ pin mm.
Proof.
  intros deep align even entry pinned old short kept listed cleared sch cfg count budget.
  assert (large:post D sp thread L R lb lib fk (err d lib p g) lo m sx dx mm libx fcx B Rx).
  { eapply CharErrorStateAU.extend with (inner:=small)(T:=T);[exact deep|exact align|exact entry| |exact short].
    intros a hit. eapply PublicWriteFrameAU.w0_errx_blkA;[exact (proj1 (proj1 old))|apply GzWriteIdlePfAU.gzwi_in_heap_app;exact (proj2 old)|exact hit]. }
  assert (covers:forall a,err d lib p g a -> fp d lib p g a) by (intros;eapply PublicWriteFrameAU.w0_errx_fpA;[exact (proj1 (proj2 old))|assumption]).
  eapply (current resv D T Tnext);try eassumption;try lia.
  - eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact large|exact covers].
  - intros b e prior;destruct (kept b e prior) as [same|changed];[now left|right].
    intros k member ptr a inside;exact (covers a (changed k member ptr a inside)).
  - subst h;reflexivity.
  - intros b hit;left;subst h;exact (GzipUngetcRetryModel.cleared_blocks g b hit).
Qed.
