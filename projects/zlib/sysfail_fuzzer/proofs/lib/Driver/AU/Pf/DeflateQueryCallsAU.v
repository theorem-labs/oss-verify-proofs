(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require ReadPendingCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require ReadBoundCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateBound_siteOSAU deflateBound_siteOSAU_proof deflatePending_siteOSAU deflatePending_siteOSAU_proof.

Local Ltac query_frame :=
  first [exact LibRepFullA.lib_lawsA_full | solve [intros; reflexivity]
        | CoreCallsAU.operation_frame | CoreCallsAU.operation_cell].

Theorem bound {rc:runConstT} :
  deflateBound_siteOSAU.deflateBound_siteOSAU_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSAU.AI_SA.
Proof. apply deflateBound_siteOSAU_proof.deflateBound_siteOSAU_proof; first [exact ReadBoundCombined.lower | query_frame]. Qed.

Theorem pending {rc:runConstT} :
  deflatePending_siteOSAU.deflatePending_siteOSAU_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSAU.AI_SA.
Proof. apply deflatePending_siteOSAU_proof.deflatePending_siteOSAU_proof; first [exact ReadPendingCombined.lower | query_frame]. Qed.
