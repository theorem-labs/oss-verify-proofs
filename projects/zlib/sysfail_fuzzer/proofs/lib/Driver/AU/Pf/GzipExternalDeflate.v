(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AFakeOkAU GzRepsCAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobTabsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzipDeflateAtAU GzipDeflateConventionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ExternalDeflateHook ExternalDeflateTop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ExternalDeflateAt ExternalDeflateSite ExternalDeflateConvention.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzAheapFakeApartInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FakeHeapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflHkzA ZdDeflW4TopA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflInstWA SmFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDeflCallPfA GzipDeflateNativeAU.
Local Open Scope Z_scope.
Section Deflate.
Context {rc : runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Lemma nonempty : ExternalDeflateHook.deflate_hkA1 AI GzRepsCAU.HKA_ZC.
Proof.
  apply (ExternalDeflateTop.deflate_hkA1_of AI).
  - intro fx. apply (DeflInstWA.deflate_run6agF_AIw AI).
    + intros L R st bs m heap. rewrite AInstanceFSAU.AI_SA_E in heap. exact (AInstanceFSAU.AHI_fake_geo L R st bs m heap).
    + apply Z.leb_le; reflexivity.
  - intro fx. rewrite AInstanceFSAU.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_1.
  - exact FakeHeapAU.gzv_frel_SA.
  - split; apply Z.ltb_lt; reflexivity.
  - split; apply Z.ltb_lt; reflexivity.
  - apply Z.leb_le; reflexivity.
Qed.
Definition call := ExternalDeflateSite.gz_deflate_callA AI nonempty GzAheapFakeApartInstSA.gza_aheap_fake_apart_AI_SA.
Variable resv : list (Z * Z).
Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
Definition deflate :=
    ExternalDeflateConvention.gz_deflate_cv_ofA AI ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)
      GzRepsCAU.gz_defrepCA GzStackDepthsSA.DEFL_STACK_SA
      ltac:(apply Z.leb_le; reflexivity) ltac:(region) ltac:(split; region) ltac:(region) ltac:(region)
      GlobalShadowAU.gs_frame_AI_SA
      ltac:(intros L R st bs m heap; rewrite AInstanceFSAU.AI_SA_E in heap; eapply AFakeOkAU.afake_factsAU; exact heap)
      call.
End Deflate.
