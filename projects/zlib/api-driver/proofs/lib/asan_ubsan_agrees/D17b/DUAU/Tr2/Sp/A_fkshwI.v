(*          (               )            (                   ;            's assignment          , the     's final word       ):
   D17b/DUAU/Tr2/Sp/A_fkshwI.v = the AU INSTANCE LEMMA of          's Sp/A1_callA Section hypothesis FKSHW (             ; its
   text word for word,                    ), closed at AI := ASpMachI.AI_I (           's ed.2          = AInstanceF.AI_of
   AInstanceF.AHI_free): the fake region's whole shadow is writable under the AU heap.
   ROUTE (         's notes,                   ): AHEAP at AI_I is AInstanceF's AHEAP_I; its fourth part is AInstance.AHI's
   ah_fake = AFake_iface.AFAKE, whose SEVENTH conjunct is FsKit.dc_at m (shad (al_fake L)) (shlen FAKESZ) (AFake_iface.v l.142);
   dc_at is a rw_cells of one CB cell (FsKit.v l.117-118), and Lib.SysStep.rw_cells_wr_at turns it into wr_at (the cell's size
   is Z.to_nat (shlen FAKESZ), with 0 <= shlen FAKESZ by computation). No ASan twin to port (                   the A side
   carries the fact in the fpA footprint, not as a lemma). AU-only. Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface AImg ABase AFake_iface FsKit ARep AInstance AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI.
Import ListNotations.
Open Scope Z_scope.

Section FkshwI.
  Context {rc : runConstT}.

  (**          's FKSHW at AI := ASpMachI.AI_I *)
  Lemma fkshw_I : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.AI_I L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).
  Proof.
    intros L RNG st LB m H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.AI_I,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of in H.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP] in H.
    destruct H as (_ & _ & _ & HFK).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstance.AHI
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in HFK.
    destruct HFK as (_ & _ & _ & _ & _ & _ & (bs & RW) & _).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_wr_at; [exact RW|].
    assert (S0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ)
      by (vm_compute; discriminate).
    cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by exact S0. lia.
  Qed.
End FkshwI.
