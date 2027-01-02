(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDeflateNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ExternalDeflateHook ExternalDeflateTop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ExternalDeflateAt ExternalDeflateSite ExternalDeflateConvention.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzFkwrInstSA GzRepsCA GzCallInstSA
  GzDeflCallSA GzDeflCvSA GzAheapFakeApartInstSA GzCallA GzStackDepthsSA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDeflCallPfA GzDeflCvPfA GlobalShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require SmFk6a DeflInstWSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflHkzA ZdDeflW4TopA HnzAtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
Local Open Scope Z_scope.

Section Deflate.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
Lemma nonempty : ExternalDeflateHook.deflate_hkA1 AI GzRepsCA.HKA_ZC.
Proof.
    apply (ExternalDeflateTop.deflate_hkA1_of AI DeflInstWSA.deflate_run6agF_AIw_SA).
    - intro fx. rewrite AInstanceFSA.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_1.
    - exact GzFkwrInstSA.gzv_frel_SA.
    - split; apply Z.ltb_lt; reflexivity.
    - split; apply Z.ltb_lt; reflexivity.
    - apply Z.leb_le; reflexivity.
  Qed.
Definition call := ExternalDeflateSite.gz_deflate_callA AI nonempty GzAheapFakeApartInstSA.gza_aheap_fake_apart_AI_SA.
Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Variable resv : list (Z * Z).
Definition deflate :=
    ExternalDeflateConvention.gz_deflate_cv_ofA AI ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)
      GzRepsCA.gz_defrepCA ZcDeflStmtA.DEFL_STACK_A
      ltac:(apply Z.leb_le; reflexivity) ltac:(region) ltac:(split;region) ltac:(region)
      ltac:(region) ltac:(region) AInstanceFSA.AI_SA_tp16 GlobalShadowA.gs_frame_AI_SA GzipDeflateNativeA.fake call.

End Deflate.
