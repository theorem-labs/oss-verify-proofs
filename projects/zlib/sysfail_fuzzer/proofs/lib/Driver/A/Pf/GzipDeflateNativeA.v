(* SPDX-License-Identifier: MIT *)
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
  Local Notation AI := (@AInstanceFSA.AI_SA rc).
  Lemma nonempty : ZdDeflHkzA.HKZ_stmtA AI.
  Proof.
    apply (ZdDeflW4TopA.deflate_hkA1_of AI DeflInstWSA.deflate_run6agF_AIw_SA).
    - intro fx. rewrite AInstanceFSA.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_1.
    - exact GzFkwrInstSA.gzv_frel_SA.
    - split; apply Z.ltb_lt; reflexivity.
    - split; apply Z.ltb_lt; reflexivity.
    - apply Z.leb_le; reflexivity.
  Qed.
  Definition call_of_empty (empty : ZdDeflHkzA.HNZ_stmtA AI) :=
    GzDeflCallPfA.gz_deflate_callA AI nonempty empty GzAheapFakeApartInstSA.gza_aheap_fake_apart_AI_SA.
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Lemma fake : GzCallA.GZA_AHEAP_FAKE (AMalloc_iface.AHEAP AI).
  Proof.
    intros L R s bs m heap. rewrite AInstanceFSA.AI_SA_E in heap.
    pose proof (AInstanceFSA.AHI_fake_geo L R s bs m heap) as geo.
    destruct heap as (_ & (_ & _ & _ & _ & _ & _ & area & shadow & tls & _) & _).
    destruct geo as (aligned & range & _).
    split; [exact (conj area (conj shadow tls))|]. split.
    - pose proof (ABase.ablk_lin _ _ range) as (_ & _ & _ & top).
      unfold LayoutA.amem_rng, ABase.ablk, ABase.AIMG_HI, ABase.KLS, ShadowA.SHB, LayoutA.HIGHMEM_LO in *.
      clear - top range. lia.
    - Z.div_mod_to_equations. lia.
  Qed.
  Variable resv : list (Z * Z).
  Definition cv_of_empty (empty : ZdDeflHkzA.HNZ_stmtA AI) :=
    GzDeflCvPfA.gz_deflate_cv_ofA AI ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)
      GzRepsCA.gz_defrepCA ZcDeflStmtA.DEFL_STACK_A
      ltac:(apply Z.leb_le; reflexivity) ltac:(region) ltac:(split;region) ltac:(region)
      ltac:(region) ltac:(region) AInstanceFSA.AI_SA_tp16 GlobalShadowA.gs_frame_AI_SA fake (call_of_empty empty).

  Definition cv_of_empty_run run := cv_of_empty (HnzAtSA.hnz_at_SA_of_erun run).
End Deflate.
