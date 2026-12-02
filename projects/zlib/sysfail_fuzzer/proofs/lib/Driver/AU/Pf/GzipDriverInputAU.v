(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzipInputOrigin GzStateS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AInstLawsSAU AFake_iface AMalloc_iface.
Module ClientHeap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Local Open Scope Z_scope.
Definition hull (glob : (word -> option byte) -> Prop) (client : list Layout.ablock -> Z -> Z -> Prop) a n :=
  a < AddrAUS.img_hi -> a+n <= AddrAUS.img_hi /\
  forall x, 64*(a/64) <= x < 64*((a+n+63)/64) ->
    (forall blocks sp, client blocks sp (ShadowA.shadow_of x)) \/
    (forall m, glob m -> Mem.wr_at DAUSImg.psegsAUS m (ShadowA.shadow_of x) 1).

Definition origin glob client L g := forall a,
  GzStateS.gz_next_in g = GzStateS.GpAt a -> 0 < GzStateS.gz_avail_in g ->
  (a+GzStateS.gz_avail_in g <= Layout.al_fake L \/ Layout.al_fake L+Fake.FAKESZ <= a) /\
  hull glob client a (GzStateS.gz_avail_in g).

Lemma numeric glob client L g : origin glob client L g ->
  GzipInputOrigin.handle (Layout.al_fake L) (Layout.al_fake L+Fake.FAKESZ) g.
Proof. intros bound a ptr active. exact (proj1 (bound a ptr active)). Qed.

Lemma strict glob client L g : GzWrite_m.gz_wok g -> origin glob client L g.
Proof.
  intros normal a ptr positive. destruct (GzipInputOrigin.pending_internal g normal) as [zero|(q & internal)]; [lia|congruence].
Qed.

Section Origin.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Definition permitted L := GzipInputOrigin.permitted (Layout.al_fake L) (Layout.al_fake L+Fake.FAKESZ).

  Lemma staged L R st blocks m offset n :
    ClientHeap.AHEAP AI L R st blocks m -> 0 <= offset -> offset+n <= 32768 ->
    permitted L (AddrAUS.d_sc_io+offset) n.
  Proof.
    intros heap start end_. rewrite AInstanceFSAU.AI_SA_E in heap.
    destruct (AInstanceFSAU.AHI_fake_geo L R st blocks m heap) as (_ & range & _).
    pose proof (proj1 (Layout.ablk_lin _ _ range)) as floor.
    assert (bytes_below_image : AddrAUS.d_sc_io + 32768 <= Layout.AIMG_HI) by (apply Z.leb_le; reflexivity).
    unfold permitted, GzipInputOrigin.permitted. right. left. lia.
  Qed.

  Lemma allocated L R st blocks m k a n :
    ClientHeap.AHEAP AI L R st blocks m -> In (GzCallAU.to_ablockS k) blocks ->
    LibBlkMapA.ab3_addr k <= a -> a+n <= LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k ->
    permitted L a n.
  Proof.
    intros heap live start stop.
    destruct k as [[p base] size]. cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in start,stop.
    pose proof (AInstLawsSAU.hb_fake_strict _ L R st blocks m p base size heap live) as gap.
    unfold permitted, GzipInputOrigin.permitted, Fake.FAKESZ. right. lia.
  Qed.
End Origin.
