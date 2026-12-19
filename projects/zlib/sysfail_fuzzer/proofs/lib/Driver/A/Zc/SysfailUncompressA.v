(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2StuckOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zc Require ZcU2TotU ZcU2CarInitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2FactsUS ZcU2DtOkUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeR6a ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipInitLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require CompressInitA UncompressWrapE UncompressInnerA UncompressInnerAtA ZcStmtSAE
  UncompressMarkedCallsA UncompressMarkedRuntimeA UncompressImageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require DecodeAsan.

Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.
Module W := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.UncompressWrapE.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.UncompressMarkedCallsA.
Module R := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.UncompressMarkedRuntimeA.
Module T := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.UncompressImageA.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Section Native.
  Context {rc : runConstT}.
  Local Open Scope Z_scope.
  Variable reservations : list (Z * Z).

  Lemma at_entry entry : UncompressInnerAtA.uncompress2z_at (CompressInitA.allocator entry) reservations T.image entry.
  Proof.
    set (marked := CompressInitA.allocator entry).
    set (known := ImgShKeepSA.imgsh_keepSA entry).
    apply UncompressInnerA.uncompress2z_proofA.
    - intros l r st b m [_ preserve]. exact preserve.
    - exact (R.stack2 marked known (M.heap entry) (M.writable entry)).
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeR6a.asan_memset_run6aR_ok.
    - exact (R.flag marked known eq_refl (M.heap entry)).
    - exact (R.release marked known (M.heap entry) (M.writable entry)).
    - exact (M.initialize reservations entry).
    - exact (M.decode reservations entry).
    - exact (M.finish reservations entry).
    - exact ZcU2StuckOk.inf_stuck.
    - exact ZcU2FactsUS.car_inflate_u2.
    - exact ZcU2FactsUS.ui_inflate_u2.
    - exact ZcU2TotU.tot_inflate_u2.
    - exact ZcU2DtOkUS.u2_dt_ok.
    - exact ZcU2CarInitU.car_init2_u.
    - exact ZcU2FactsUS.ui_init2_u2.
    - intros m [facts _]. exact facts.
    - intros m [_ trees]. exact trees.
    - exact T.frame.
    - intros L R st blocks m [raw _]. rewrite I.AI_SA_E in raw.
      destruct (I.AHI_fake_geo L R st blocks m raw) as (page & block & _).
      split.
      + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ block) as (_ & low & _ & top).
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *.
        destruct block as [[b0 b1]|[b0 b1]]; [left|right]; split; lia.
      + split; [clear - page; Z.div_mod_to_equations;lia|exact block].
    - intros L R st b m c f n [raw _] mem. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzipInitLayoutA.fake L R st b m c f n raw mem).
  Qed.

  Theorem inner : W.uncompress2z_stmtA I.AI_SA reservations T.image.
  Proof.
    unfold W.uncompress2z_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src slc dlen inb junk errv pre IMG0 INB INBB INL SRC0 PAD DSTC DL DST0 DLC D8 SLC S8 SLC0
      CSRC CDST CDLC CSLC HBS HBD AP1 AP2 AP3 AP4 AP5 AP6 SRCI DSTI DLCI SLCI SRC47 DST47 DLC47 SLC47
      SLS SLD DLCC SLCC SMF0 UCHW RA4K RAM S0SP SPTOP.
    eapply K.implMDA_mono.
    - eapply (at_entry m L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk errv eq_refl); try eassumption.
      destruct pre as [raw rest]. split; [split; [exact raw|exact (ImgShKeepSA.imgsh_keepSA_refl m)]|exact rest].
    - intros [[[[code out] size] read] d'] s' rng' ms' post. cbn beta iota in post |- *.
      destruct post as (fp & x0 & x1 & x2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & x3 & x4 & x5 & x6 & fr & fc' & m' & spare & state & frm & done & ticks & [raw known] & rest).
      split; [exact fp|]. exists x0, x1, x2, r1, r2, r3, r4, r5, r6, r7, x3, x4, x5, x6, fr, fc', m', spare.
      split; [exact state|]. split; [exact frm|]. split; [exact done|]. split; [exact ticks|]. split; [exact raw|exact rest].
  Qed.

  Lemma aligned L R st b m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP I.AI_SA L R st b m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L mod 8 = 0.
  Proof. intros raw. rewrite I.AI_SA_E in raw. destruct (I.AHI_fake_geo L R st b m raw) as [page _]. apply Z.mod_divide in page; [|discriminate]. apply Z.mod_divide; [discriminate|]. destruct page as [q ->]. exists (q * 512). ring. Qed.

  Definition size_t := DecodeAsan.size_t I.AI_SA reservations T.image
    (DecodeAsan.inner I.AI_SA reservations T.image inner).

  Definition decompression := DecodeAsan.linked I.AI_SA reservations T.image
    (W.uncompress_of_z I.AI_SA reservations T.image T.frame aligned size_t)
    (W.uncompress2_of_z I.AI_SA reservations T.image T.frame aligned size_t).

  Theorem uncompress2 : ZcStmtSAE.uncompress2_stmtSAE I.AI_SA reservations T.image.
  Proof. exact (DecodeAsan.uncompress2 I.AI_SA reservations T.image decompression). Qed.
  Theorem uncompress : ZcStmtSAE.uncompress_stmtSAE I.AI_SA reservations T.image.
  Proof. exact (DecodeAsan.uncompress I.AI_SA reservations T.image decompression). Qed.
End Native.
