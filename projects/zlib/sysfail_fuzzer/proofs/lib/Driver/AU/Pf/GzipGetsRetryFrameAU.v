(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU GzCallAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsFetchFrameAU GzipGetcCallerAU
  GzipGetcIdleAU GzipGetsLineAU CharNativeRepresentationAU GzipReadBufferLoopFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipGetsFetchFrameAU.
Local Notation io := AddrAUS.d_sc_io.
Local Notation image := psegsAUS.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation hand := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io 1 a).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipFetchCallerFrameAU
  GzRdOpsNrLeafPfAU GzipGetsMemchrWindowAU.
Module Saved := GzipFetchCallerFrameAU.
Local Notation pin := (GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsSkipTraceAU.
Module Trace := GzipGetsSkipTraceAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).

Lemma restore {rc:runConstT} resv D T R m st d lb lib fk L ra sp tp fc lo B p n g start Rx mx sx dx libx h fcx slots :
  let top:=bv_unsigned sp in
  4368<=D -> 0<=n<=32768 -> pre resv D 1 L R m st d lb lib fk ra sp tp fc lo B ->
  pre resv D 1 L R start st d lb lib fk ra sp tp fc lo B -> hand m d lib p g -> hand start d lib p g ->
  munch [(top-144,top)] m start -> wmono image m start ->
  post D sp tp L R lb lib fk (fp d lib p g) lo start sx dx mx libx fcx B Rx ->
  GzCallAU.gz_lkeepA d dx lib libx -> Trace.result d g dx h -> hand mx dx libx p h ->
  pre resv D 1 L Rx mx sx dx lb libx fk ra sp tp fcx lo B -> d_alloc_n dx+T<2^31 -> gz_blkA mx p ->
  Saved.saved Saved.gzgets p start R top lo slots -> rw_cells image mx (top-144) slots ->
  F.tracked D L lb fk lo B p n sp tp R m d lib g Rx mx sx dx libx h /\
  pre resv D T L Rx mx sx dx lb libx fk ra sp tp fcx lo B /\ Saved.saved Saved.gzgets p mx Rx top lo slots.
Proof.
  intros top depth width original initial old at_call changes wm after listed trace updated parent budget hblock
    (_ & (_ & _ & _ & geometry & [img stack]) & apart & _) cells.
  pose proof after as [(growth & valid & whole & _) _].
  pose proof geometry as (enough & _). change (lo+144<=top) in enough.
  pose proof parent as [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & _ & tail)].
  change (ATOP+4096<=lo) in floor. fold top in whole.
  pose proof (proj1 (stk_split image mx lo (top-144) top whole ltac:(lia))) as short.
  assert (area:GzRdOpsNrLeafPfAU.nrl_fpA Rx 144 top).
  { split;eapply Zone.rng_fpk;[exact growth|exact img|apply Zone.zapart_img;unfold Base.AIMG_HI;lia|
      exact growth|exact stack|apply Zone.zapart_atop;lia]. }
  split;[exact (Trace.tracked resv D 1 1 L R Rx m start mx st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g h n
    depth width original initial old at_call updated changes wm after listed trace)|].
  split;[exact (conj (proj1 parent) (conj h1 (conj h2 (conj h3 (conj h4 (conj h5 (conj h6 (conj h7 (conj h8 (conj budget tail))))))))))|].
  exact (conj hblock (conj (conj cells (conj short (conj valid (conj geometry area)))) (conj apart
    (CharNativeRepresentationAU.footprint L Rx (ModelA.psa_m sx) mx dx lb libx fk p h updated (proj1 (proj1 parent)))))).
Qed.
