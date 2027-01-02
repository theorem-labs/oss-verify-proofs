(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU AddrAUS LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompApartAU GzipDecompUserBuffersAU
  GzipLookCopyDataAU GzipDecompStaticOutputAU.
Import ListNotations. Open Scope Z_scope.
Module M:=AMalloc_iface. Module A:=GzipDecompApartAU.
Module G:=GzInflCallSAU. Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation ids:=LibInvD.inf_blks.
Local Notation inside:=GzipDecompStaticOutputAU.inside.

Section Regions.
Context {rc:runConstT}.
Theorem keep L R st lb lib fk m bl g p inp internal dst had used z ist sp :
  let bm:=bmapA bl lib in let all:=GzCallAU.gz_blocksA lb lib fk in
  let safe:=fun a => 0<=a<2^64 /\ M.aclient_addr (M.aci AI) all sp a /\
    ~G.gzi_xAU bm (p+136) ist (dst+used) (had-used) a in
  M.AHEAP AI L R st all m -> gz_in_heapA bm g (lb++lib) -> blk_isA bm (gz_self g) p 248 ->
  GzipLookCopyDataAU.buffer_locations bm g inp internal -> gz_strm g=GzInf z ist ->
  inside dst had -> 0<=used<had -> 0<gz_size g -> ATOP<=sp ->
  (forall a,p<=a<p+136 -> safe a) /\ (forall a,sp<=a<2^47 -> safe a) /\
  (forall id obj a,In id (gz_blks g) -> ~In id (ids ist) -> id<>gz_self g ->
     bm id=Some obj -> ab3_addr obj<=a<ab3_addr obj+ab3_size obj ->
     (forall bytes,gz_out g=Some (id,bytes) -> False) -> safe a) /\
  (forall a,dst<=a<dst+used -> safe a).
Proof.
  intros bm all safe heap owned self source stream fixed used_ok positive stack.
  destruct (A.caller_regions L R st lb lib fk m heap bl g p inp internal 0 z ist sp
    owned self source stream ltac:(lia) stack) as (front & saved & others).
  assert (low : AddrAUS.d_sc_io+32769<=AddrAUS.img_hi) by (vm_compute;discriminate).
  pose proof fixed as [begin end_].
  assert (lift : forall a,AddrAUS.img_hi<=a ->
      (0<=a<2^64 /\ M.aclient_addr (M.aci AI) all sp a /\
       ~G.gzi_xAU bm (p+136) ist (internal+0) (2*gz_size g-0) a) -> safe a).
  { intros a hi (range & client & untouched);split;[exact range|]. split;[exact client|].
    intros [stream_addr|[inflater|[out|counter]]];[apply untouched;now left|apply untouched;right;now left|lia|apply untouched;do 3 right;exact counter]. }
  assert (above: forall id obj,bm id=Some obj -> AddrAUS.img_hi+4<=ab3_addr obj).
  { intros id obj member;apply (A.above_image L R st lb lib fk m heap);eapply bmapA_In;exact member. }
  split.
  - intros a field;apply lift;[|now apply front].
    destruct self as (k & hit & base & _);pose proof (above _ _ hit);lia.
  - split.
    + intros a field;apply lift;[|now apply saved].
      pose proof (@ATOP_lo rc). change (AddrAUS.img_hi<=a).
      assert (AddrAUS.img_hi<=ATOP_MIN) by (vm_compute;discriminate);lia.
    + split.
      * intros id obj a member not_engine not_self mapped extent not_out;apply lift.
        -- pose proof (above id obj mapped);lia.
        -- apply (others id obj a member not_engine not_self mapped extent).
           intros bs eq;contradiction (not_out bs eq).
      * intros a prefix. destruct (GzipDecompUserBuffersAU.separate L R st m bl lb lib fk p g inp internal z ist dst had
            heap owned self source stream fixed ltac:(lia)) as (_ & _ & outside).
        destruct (outside a ltac:(lia)) as (not_stream & not_inflate & _ & not_stat).
        split;[assert (0<=AddrAUS.d_sc_io /\ AddrAUS.img_hi<2^64) by (split;[apply Z.leb_le|apply Z.ltb_lt];vm_compute;reflexivity);lia|].
        split;[apply (GzipUserPlacement.client _ _ _ dst had);[exact (conj GzipUserPlacement.concrete fixed)|lia]|].
        intros [stream_addr|[inflater|[out|counter]]];[exact (not_stream stream_addr)|exact (not_inflate inflater)|lia|exact (not_stat counter)].
Qed.
End Regions.
