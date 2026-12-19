(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzAheapFakeApartInstSA AFakeOkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a SmOcc6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FakeHeapAU GzipDeflateHooksAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU CompressClientWrapAU CompressClientHeapAU CompressInitAU CompressClientInnerAU.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require LinkCombined.

Section Native.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  Variable resv : list (Z * Z).

  Theorem inner : CompressClientWrapAU.compress2z_stmtA AI resv.
  Proof.
    apply (CompressClientInnerAU.compress2z_proofA AI resv) with (marked := CompressClientHeapAU.allocator); try reflexivity.
    - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_E. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.SmOcc6a.stack_malloc_occ6a_2.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeR6a.asan_memset_run6aR_ok.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FakeHeapAU.gzv_fake_flag_SA.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FakeHeapAU.gzv_frel_SA.
    - intro entry. exact (CompressInitAU.initialize resv entry).
    - intro entry. exact (CompressInitAU.release resv entry).
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipDeflateHooksAU.nonempty.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzAheapFakeApartInstSA.gza_aheap_fake_apart_AI_SA.
    - intros L R st blocks m heap. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_E in heap.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AFakeOkAU.afake_factsAU _ L R st blocks m heap) as [_ [region aligned]].
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AHI_fake_geo L R st blocks m heap) as [_ [bounds _]].
      exact (conj region (conj aligned bounds)).
  Qed.

  Definition size_t := LinkCombined.size_t AI resv (LinkCombined.inner AI resv inner).

  Definition compression := LinkCombined.linked AI resv
    (CompressClientWrapAU.compress_of_z AI resv size_t) (CompressClientWrapAU.compress2_of_z AI resv size_t).

  Theorem compress2 : CompressClientStmtAU.compress2_stmtSAE AI resv.
  Proof. exact (LinkCombined.compress2 AI resv compression). Qed.
  Theorem compress : CompressClientStmtAU.compress_stmtSAE AI resv.
  Proof. exact (LinkCombined.compress AI resv compression). Qed.
End Native.
