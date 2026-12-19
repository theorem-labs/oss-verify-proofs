(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateEnd Require ReleaseDeflateAsan.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFkwrInstSA GzAheapFakeApartInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeR6a SmOcc6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipInitLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDeflateNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcStmtSAE ZcC2WrapE CompressInitA CompressInnerA.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require LinkAsan.

Section Native.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA rc).
  Variable resv : list (Z * Z).

  Theorem inner : ZcC2WrapE.compress2z_stmtA AI resv.
  Proof.
    apply (CompressInnerA.compress2z_proofA AI resv) with (marked := CompressInitA.allocator); try reflexivity.
    - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA_E. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.SmOcc6a.stack_malloc_occ6a_2.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeR6a.asan_memset_run6aR_ok.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzFkwrInstSA.gzv_fake_flag_SA.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzFkwrInstSA.gzv_frel_SA.
    - intro entry. exact (CompressInitA.initialize entry resv).
    - intro entry. apply ReleaseDeflateAsan.finish. exact GzipInitLayoutA.errno.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipDeflateNativeA.nonempty.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzAheapFakeApartInstSA.gza_aheap_fake_apart_AI_SA.
    - intros L R st blocks m heap. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipDeflateNativeA.fake L R st blocks m heap) as [_ [region aligned]].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA_E in heap. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AHI_fake_geo L R st blocks m heap) as [_ [bounds _]].
      exact (conj region (conj aligned bounds)).
  Qed.

  Definition size_t := LinkAsan.size_t AI resv (LinkAsan.inner AI resv inner).

  Definition compression := LinkAsan.linked AI resv
    (ZcC2WrapE.compress_of_z AI resv size_t) (ZcC2WrapE.compress2_of_z AI resv size_t).

  Theorem compress2 : ZcStmtSAE.compress2_stmtSAE AI resv.
  Proof. exact (LinkAsan.compress2 AI resv compression). Qed.
  Theorem compress : ZcStmtSAE.compress_stmtSAE AI resv.
  Proof. exact (LinkAsan.compress AI resv compression). Qed.
End Native.
