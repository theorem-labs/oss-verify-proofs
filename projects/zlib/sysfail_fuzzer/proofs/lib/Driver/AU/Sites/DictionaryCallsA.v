(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdGetDictA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require IgdwClosedSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateGetDictionary_siteOSAU deflateGetDictionary_siteOSAU_proof
  inflateGetDictionary_siteOSAU inflateGetDictionary_siteOSAU_proof.

Local Ltac frame := first [exact LibRepFullA.lib_lawsA_full | solve [intros; reflexivity]
  | CoreCallsAU.operation_frame | CoreCallsAU.operation_cell].

Theorem deflate {rc:runConstT} : deflateGetDictionary_siteOSAU.deflateGetDictionary_siteOSAU_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSAU.AI_SA.
Proof. apply deflateGetDictionary_siteOSAU_proof.deflateGetDictionary_siteOSAU_proof; first [exact ZdGetDictA2.deflateGetDictionary_stmtA_ok | frame]. Qed.

Theorem inflate {rc:runConstT} : inflateGetDictionary_siteOSAU.inflateGetDictionary_siteOSAU_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSAU.AI_SA.
Proof. apply inflateGetDictionary_siteOSAU_proof.inflateGetDictionary_siteOSAU_proof; first [exact IgdwClosedSAU.igdw_closedSAU | frame]. Qed.
