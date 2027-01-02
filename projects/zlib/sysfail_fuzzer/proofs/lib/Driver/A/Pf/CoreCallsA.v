(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA GzFkwrInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciCellsSA AInstLawsSA AciCellsStatSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibLawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobRelroHeapA RtMemsetArtA SmOcc6a.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS A_nsiteA RelroCellsAS LawsGlueA A_rkzsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeSnp6aP AsanFwrite6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require report_siteSA_proof hget0_siteSA_proof hgetN_siteSA_proof hget0_siteSA hgetN_siteSA.
Import ListNotations.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.

Ltac operation_frame :=
  first [exact (LibLawsGlueA.LR_FRAME_lawA_of _ _ LibRepFullA.lib_lawsA_full)
        |exact (LibLawsGlueA.LR_VM_lawA_of _ _ LibRepFullA.lib_lawsA_full)
        |exact (LibLawsGlueA.LR_HP_NZ_lawA_of _ _ LibRepFullA.lib_lawsA_full)
        |exact (LawsGlueA.LR_KINDS_lawA_of _ _ LibRepFullA.lib_lawsA_full)
        |exact GlobalShadowA.gs_frame_AI_SA
        |exact AInstLawsSA.aci_file_AI_SA |exact AInstLawsSA.aci_buf_AI_SA].

Ltac operation_runtime :=
  first [operation_frame
        |exact RelroCellsAS.got_std_lawA_ok |exact RelroCellsAS.stdc_lawA_ok
        |exact (GlobRelroHeapA.stdout_sho_heapA AI)
        |exact GzFkwrInstSA.gzv_frel_SA |exact (RtMemsetArtA.rtms_heapA AI)
        |exact SmOcc6a.stack_malloc_occ6a_0 |exact SmOcc6a.stack_malloc_occ6a_3
        |exact GzFkwrInstSA.gzv_fake_flag_SA
        |exact CalleeSnp6aP.vsnprintf_run6a_proof |apply AsanFwrite6a.fwrite_run6a_ok].

Ltac driver_cell iv I :=
  exists iv; split; [rewrite AInstanceFSA.AI_SA_aci; apply in_or_app; left; apply AciLocaleSA.drv_img_rangesL_incl; exact I|lia].

Ltac operation_cell :=
  first [solve [destruct AciCellsStatSA.cell_dslcSA as (iv & I & L & H); driver_cell iv I]
        |solve [destruct AciCellsSA.cell_errnoSA as (iv & I & L & H); driver_cell iv I]
        |solve [destruct AciCellsSA.cell_rauxvSA as (iv & I & L & H); driver_cell iv I]
        |solve [destruct AciCellsSA.cell_sysSA as (iv & I & L & H); driver_cell iv I]].

Theorem note_call {rc : runConstT} : A_nsiteS.note_siteA_stmt LR HP AI.
Proof. apply A_nsiteA.note_siteA; first [operation_runtime |operation_cell]. Qed.

Theorem report_call {rc : runConstT} : A_rkzsiteS.report_siteA_stmt LR HP AI.
Proof. apply report_siteSA_proof.report_siteSA_ok; first [operation_frame |exact note_call]. Qed.

Theorem hget0_call {rc : runConstT} : hget0_siteSA.hget0_siteSA_stmt LR HP AI.
Proof. apply hget0_siteSA_proof.hget0_siteSA_proof; operation_frame. Qed.

Theorem hgetN_call {rc : runConstT} : hgetN_siteSA.hgetN_siteSA_stmt LR HP AI.
Proof. apply hgetN_siteSA_proof.hgetN_siteSA_proof; operation_frame. Qed.
