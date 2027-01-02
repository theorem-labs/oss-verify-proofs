(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AFakeOkAU GzRepsCAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobTabsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzipDeflateAtAU GzipDeflateConventionAU.
Local Open Scope Z_scope.
Section Deflate.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Local Notation AI := (@AInstanceFSAU.AI_SA rc).
  Definition footprint := GzipDeflateAtAU.gz_deflate_stmtSAU GzRepsCAU.gz_defrepCA
    (GzCallInstSAU.gzc_AHEAPA AI) GzCallInstSAU.gzc_RATPA GlobTabsSAU.trees_tab_shzSAU GlobTabsSAU.ck_tabs_shz0SAU
    GzStackDepthsSA.DEFL_STACK_SA.
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Definition cv_of_footprint (run : footprint) :=
    GzipDeflateConventionAU.gz_deflate_cv_ofA AI ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)
      GzRepsCAU.gz_defrepCA GzStackDepthsSA.DEFL_STACK_SA
      ltac:(apply Z.leb_le; reflexivity) ltac:(region) ltac:(split; region) ltac:(region) ltac:(region)
      GlobalShadowAU.gs_frame_AI_SA
      ltac:(intros L R st bs m heap; rewrite AInstanceFSAU.AI_SA_E in heap; eapply AFakeOkAU.afake_factsAU; exact heap)
      run.
End Deflate.
