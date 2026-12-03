(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Walk Frame Cells ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipGetcCallerA GzipGetcIdleA GzSkipWalkA
  GzipGetsFetchFrameA GzipReadBufferLoopFrameA GzipGetsMemchrWindowA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipGetsFetchFrameA.
Module Loop := GzipReadBufferLoopFrameA.
Local Notation image := psegsAS.
Local Notation pre := GzipGetcCallerA.pre.
Local Notation pin := (GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA).
Local Notation hand := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Theorem header {rc:runConstT} resv D T0 T R m st d lb lib fk L ra sp tp fc lo B p g Rx mx sx dx libx h fcx mid cells :
  let top:=bv_unsigned sp in
  4368<=D -> pre resv D T0 L R m st d lb lib fk ra sp tp fc lo B ->
  F.tracked D L lb fk lo B p 0 sp tp R m d lib g Rx mx sx dx libx h ->
  pre resv D T L Rx mx sx dx lb libx fk ra sp tp fcx lo B -> pin mx tp -> hand mx dx libx p h ->
  gz_blkA mx p -> gz_fpA Rx p -> Z.of_nat (cells_size cells)=192 ->
  munch [(top-192,top)] mx mid -> wmono image mx mid -> GzSkipWalkA.sk_midA 192 mid Rx top lo cells ->
  F.tracked D L lb fk lo B p 0 sp tp R m d lib g Rx mid sx dx libx h /\
  pre resv D T L Rx mid sx dx lb libx fk ra sp tp fcx lo B /\ pin mid tp /\ hand mid dx libx p h /\
  GzSkipWalkA.sk_st_preA 192 p mid Rx top lo cells.
Proof.
  intros top depth original history before pinned represented block footprint size writes wm middle.
  pose proof middle as (frame & short & valid & geometry & area).
  pose proof (Loop.bounds resv D T L Rx mx sx dx lb libx fk ra sp tp fcx lo B p h depth before represented)
    as (above & hi & floor & enough & _). fold top in enough.
  pose proof before as [(heap & _ & _ & _ & _ & _ & _ & _ & heap_floor & _) _].
  change (ATOP+4096<=lo) in heap_floor. pose proof geometry as (_ & _ & ceiling & _);change (top<=2^47) in ceiling.
  pose proof (stk_release image mid lo (top-192) cells short frame ltac:(lia)) as stack.
  rewrite size in stack;replace (top-192+192) with top in stack by ring.
  assert (current:GzipGetcIdleA.native_post D sp tp L Rx lb libx fk (fun a=>fp dx libx p h a \/ GzReadP.in_buf AddrAS.d_sc_io 0 a)
    lo mx sx dx mid libx fcx B Rx).
  { eapply Loop.caller;first [exact before|exact represented|eassumption|lia|idtac].
    eapply munch_weaken;[|exact writes]. intros a outside_;fold top in outside_;cbn [outside] in *;intuition lia. }
  split;[exact (F.stored D L lb fk lo B p 0 ra sp tp resv T0 R m st d lib g fc original ltac:(lia)
    T Rx mx sx dx libx h fcx mid h history before represented eq_refl eq_refl current)|].
  destruct (Loop.reenter resv D T L Rx mx mid sx dx lb libx fk ra sp tp fcx lo B p h 0 ltac:(lia) ltac:(lia) before pinned represented current) as [next strong].
  split;[exact next|]. split;[exact strong|]. split.
  - exact (proj2 (GzipGetsMemchrWindowA.stack_preserves L Rx (ModelA.psa_m sx) lb libx fk mx mid dx p h
      (top-192) top heap represented ltac:(lia) ceiling writes wm)).
  - assert (new:gz_blkA mid p).
    { eapply gz_blkA_munch;[| |exact block|exact writes].
      - assert (0<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity);lia.
      - intros a hit. pose proof (@ATOP_lo rc). unfold ATOP_MIN,HIGHMEM_LO in *;cbn [outside];intuition lia. }
    assert (apart:p+248<=top-192) by lia.
    exact (conj new (conj middle (conj (or_introl apart) footprint))).
Qed.
