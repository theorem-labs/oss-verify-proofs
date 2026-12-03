(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzAheapFakeApartInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FakeHeapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflHkzA ZdDeflW4TopA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflInstWA SmFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDeflCallPfA GzipDeflateNativeAU.
Local Open Scope Z_scope.
Section Deflate.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Lemma nonempty : ZdDeflHkzA.HKZ_stmtA AI.
Proof.
  apply (ZdDeflW4TopA.deflate_hkA1_of AI).
  - intro fx. apply (DeflInstWA.deflate_run6agF_AIw AI).
    + intros L R st bs m heap. rewrite AInstanceFSAU.AI_SA_E in heap. exact (AInstanceFSAU.AHI_fake_geo L R st bs m heap).
    + apply Z.leb_le; reflexivity.
  - intro fx. rewrite AInstanceFSAU.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_1.
  - exact FakeHeapAU.gzv_frel_SA.
  - split; apply Z.ltb_lt; reflexivity.
  - split; apply Z.ltb_lt; reflexivity.
  - apply Z.leb_le; reflexivity.
Qed.
Definition call_of_empty (empty : ZdDeflHkzA.HNZ_stmtA AI) : GzipDeflateNativeAU.footprint :=
  GzDeflCallPfA.gz_deflate_callA AI nonempty empty GzAheapFakeApartInstSA.gza_aheap_fake_apart_AI_SA.
Definition cv_of_empty resv empty := GzipDeflateNativeAU.cv_of_footprint resv (call_of_empty empty).
End Deflate.
