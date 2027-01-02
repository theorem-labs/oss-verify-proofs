(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Step Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateBlkA LibBlkMapA GzipUngetcRetryModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzWriteSAU
  GzOpenSAU GzRepsCAU GzDpostMonoAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcIdleAU GzipUngetcLookCallAU
  GzipGetsFetchFrameAU GzipGetsSkipTraceAU GzipUngetcChainAU PublicWriteFrameAU GzipRuntimePinAU.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module F := GzipGetsFetchFrameAU.
Module W := GzReadSAUW2.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation rep := (GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation err d lib p g := (GzOpenSAU.gz_error_xA (table d lib) p g).
Local Notation thread := (Z_to_bv 64 RATP_A).
Local Notation pin m := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m thread).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation cleared g := (gz_error_m g 0 None None).
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma state size D T0 T Tnext L R0 m0 st0 d0 lb lib0 fk ra sp fc0 lo B p g0 R m st d lib g fc Rx mx sx dx libx fcx cells :
  0<size -> size mod 16=0 -> depth<=D-size -> bv_unsigned ra mod 2=0 -> Z.of_nat (cells_size cells)=size ->
  pre resv D T0 L R0 m0 st0 d0 lb lib0 fk ra sp thread fc0 lo B ->
  F.tracked D L lb fk lo B p 0 sp thread R0 m0 d0 lib0 g0 R m st d lib g ->
  pre resv D T L R m st d lb lib fk ra sp thread fc lo B -> pin m -> handle m d lib p g -> gz_mode g=GZ_READ ->
  rw_cells psegsAUS m (bv_unsigned sp-size) cells ->
  post depth (Z_to_bv 64 (bv_unsigned sp-size)) thread L R lb lib fk (err d lib p g) lo m sx dx mx libx fcx B Rx ->
  GzCallAU.gz_bkeepA d dx lib (err d lib p g) -> GzCallAU.gz_lkeepA d dx lib libx ->
  rep mx (table dx libx) p (cleared g) -> GzStateBlkA.gz_in_heapA (table dx libx) (cleared g) libx ->
  GzipGetsSkipTraceAU.result d g dx (cleared g) -> d_sched32 dx=d_sched32 d -> d_cfg dx=d_cfg d ->
  d_alloc_n dx=d_alloc_n d -> d_alloc_n dx+Tnext<2^31 ->
  W.rd_f2sA g d -> DslZlibS.zt_sys (d_t dx)=DslZlibS.zt_sys (d_t d) -> DslZlibS.zt_errno (d_t dx)=DslZlibS.zt_errno (d_t d) ->
  rw_cells psegsAUS mx (bv_unsigned sp-size) cells /\
  F.tracked D L lb fk lo B p 0 sp thread R0 m0 d0 lib0 g0 Rx mx sx dx libx (cleared g) /\
  pre resv D Tnext L Rx mx sx dx lb libx fk ra sp thread fcx lo B /\ pin mx /\ handle mx dx libx p (cleared g) /\ W.rd_f2sA (cleared g) dx.
Proof.
  intros positive aligned fits even width initial history before pinned hand mode saved child kept listed represented owned trace schedule config count budget files sys errno.
  assert (deep:0<depth) by (apply Z.ltb_lt;reflexivity).
  assert (covers:forall a,err d lib p g a -> fp d lib p g a) by (intros;eapply PublicWriteFrameAU.w0_errx_fpA;[exact (proj1 (proj2 hand))|assumption]).
  assert (effect:post depth (Z_to_bv 64 (bv_unsigned sp-size)) thread L R lb lib fk
    (fun a=>fp d lib p g a \/ GzReadP.no_buf a) lo m sx dx mx libx fcx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact child|intros;left;now apply covers]. }
  destruct (GzipUngetcLookCallAU.frame resv size D depth T L R Rx m st d lb lib fk ra sp thread fc lo B p g sx dx mx libx fcx cells
    positive aligned (conj deep fits) eq_refl width before hand saved effect) as (slots & outer).
  destruct trace as (fresh & survivors & self & members & _).
  pose proof (F.after_read D L lb fk lo B p 0 ra sp thread resv T0 R0 m0 st0 d0 lib0 g0 fc0 initial ltac:(lia)
    T R m st d lib g ra fc Rx mx sx dx libx (cleared g) fcx history before (proj2 hand) owned outer listed fresh survivors self members ltac:(lia)) as joined.
  assert (keep:GzCallAU.gz_bkeepA d dx lib (fp d lib p g)).
  { intros b e row;destruct (kept b e row) as [same|touched];[now left|right]. intros k in_k equal a band;exact (covers a (touched k in_k equal a band)). }
  destruct (GzipUngetcChainAU.current resv D T Tnext L R Rx m mx st sx d dx lb lib libx fk ra sp fc fcx lo B p g (cleared g)
    ltac:(lia) even before pinned hand outer keep listed self members schedule config ltac:(lia) budget) as (_ & entered & pinx).
  split;[exact slots|]. split;[exact joined|]. split;[exact entered|]. split;[exact pinx|]. split.
  - split;[|exact owned]. split;[exact represented|]. split.
    + destruct (proj1 (proj2 (proj1 hand)) mode) as (rh & wq & ui & wb & copy).
      intros _. exact (conj (GzGetcAgainP.ag_rhinv0 g rh) (conj wq (conj ui (conj wb copy)))).
    + intros writing;change (gz_mode g=GZ_WRITE) in writing;unfold GZ_READ,GZ_WRITE in *;lia.
  - unfold W.rd_f2sA,W.rd_f2A in *;rewrite sys,errno;exact files.
Qed.
End Driver.
