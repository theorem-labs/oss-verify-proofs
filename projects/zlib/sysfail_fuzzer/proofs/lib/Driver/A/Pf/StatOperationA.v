(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA GzFkwrInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A32_proof GlobalShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciCellsSA AInstLawsSA AciCellsStatSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibLawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobRelroHeapA RtMemsetArtA SmOcc6a.

Theorem stat_operation {rc : runConstT} resv : operation resv 32%N.
Proof.
  unfold operation. apply SA_A32_proof.sa32_arm.
  all: first [exact (LibLawsGlueA.LR_FRAME_lawA_of _ _ LibRepFullA.lib_lawsA_full)
             |exact (LibLawsGlueA.LR_VM_lawA_of _ _ LibRepFullA.lib_lawsA_full)
             |exact GlobalShadowA.gs_frame_AI_SA
             |exact AInstLawsSA.aci_file_AI_SA |exact AInstLawsSA.aci_buf_AI_SA
             |exact (GlobRelroHeapA.stdout_sho_heapA AInstanceFSA.AI_SA)
             |exact GzFkwrInstSA.gzv_frel_SA |exact (RtMemsetArtA.rtms_heapA AInstanceFSA.AI_SA)
             |exact SmOcc6a.stack_malloc_occ6a_0 |exact SmOcc6a.stack_malloc_occ6a_3
             |exact GzFkwrInstSA.gzv_fake_flag_SA |reflexivity |idtac].
  1: destruct AciCellsStatSA.cell_dslcSA as (iv & I & L & H).
  2: destruct AciCellsSA.cell_errnoSA as (iv & I & L & H).
  3: destruct AciCellsSA.cell_rauxvSA as (iv & I & L & H).
  all:
       exists iv; split; [rewrite AInstanceFSA.AI_SA_aci; apply in_or_app; left; apply AciLocaleSA.drv_img_rangesL_incl; exact I|lia].
Qed.
