(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Step Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateKeepA GzCallA GzReadSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require FsKit AFake_iface AMalloc_iface ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsNativeFetchA.
Import ListNotations. Local Open Scope Z_scope.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module Fk:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.
Module Slots:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.FsKit.
Local Notation img:=psegsAS. Local Notation io:=AddrAS.d_sc_io.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation region:=GzipGetsNativeFetchA.destination.
Definition destination base n fk := base=io \/ exists fb,base=fb+32 /\ n=1 /\ In (B.mkABlock (B.ABFake 0) fb 64) fk.
Definition output base n acc m := GzReadSA.buf_bytesA base acc m /\
  exists suffix,rw_cells img m (base+len acc) [CB (Z.to_nat (n-len acc)) suffix].
Lemma preserve {rc:runConstT} base n acc m mx L Rx s lb lib fk :
  destination base n fk -> 0<n-len acc -> n<=32768 -> output base n acc m ->
  LazyCallRegion.agrees img region m mx ->
  H.AHEAP AInstanceFSA.AI_SA L Rx s (GzCallA.gz_blocksA lb lib fk) mx -> output base n acc mx.
Proof.
  intros [->|(fb & -> & -> & live)] active total (data & junk & tail) same heap.
  - assert (keep:forall a cs,io<=a -> a+Z.of_nat (cells_size cs)<=io+32769 -> rw_cells img m a cs -> rw_cells img mx a cs).
    { intros a cs lower upper owned. eapply GzStateKeepA.rw_cells_agree_wkA;[exact owned| |];intros x hit;
      assert (inside:region x) by (unfold region;lia);
      first [exact (proj2 (same x inside))|exact (proj1 (same x inside))]. }
    split.
    + eapply keep;[lia|cbn [cells_size csize];rewrite Nat.add_0_r;lia|exact data].
    + exists junk;eapply keep;[lia|cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;lia|exact tail].
  - assert (nilacc:acc=[]) by (destruct acc;[reflexivity|cbn [length] in active;lia]). subst acc.
    assert (member:In (B.mkABlock (B.ABFake 0) fb 64) (GzCallA.gz_blocksA lb lib fk)) by (apply in_or_app;now right).
    rewrite AInstanceFSA.AI_SA_E in heap. destruct heap as (_ & _ & _ & fake).
    destruct (Fk.afake_lb _ _ _ 0 fb 64 fake member) as (_ & _ & _ & _ & lower & upper & _).
    destruct fake as (_ & _ & _ & _ & _ & physical & _).
    assert (writable:Slots.dc_at mx (fb+32) 1) by (eapply Slots.dc_sub;[exact physical|lia|lia|lia]).
    destruct writable as (bytes & known). split.
    + exact (stage_siteSA_io_proof.rw_cells_CB_prefixA mx (fb+32) 0 1 bytes known).
    + replace (fb+32+len (@nil Z)) with (fb+32) by (cbn [length Z.of_nat];ring). now exists bytes.
Qed.
