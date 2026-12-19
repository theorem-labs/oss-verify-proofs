(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateDictionary Require ReadDictionaryAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require IgdwClosedSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateGetDictionary_siteOSA deflateGetDictionary_siteOSA_proof
  inflateGetDictionary_siteOSA inflateGetDictionary_siteOSA_proof.

Local Ltac frame := first [exact LibRepFullA.lib_lawsA_full | solve [intros; reflexivity]
  | CoreCallsA.operation_frame | CoreCallsA.operation_cell].

Theorem deflate {rc:runConstT} : deflateGetDictionary_siteOSA.deflateGetDictionary_siteOSA_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA.
Proof. apply deflateGetDictionary_siteOSA_proof.deflateGetDictionary_siteOSA_proof; first [exact ReadDictionaryAsan.lower | frame]. Qed.

Theorem inflate {rc:runConstT} : inflateGetDictionary_siteOSA.inflateGetDictionary_siteOSA_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA.
Proof. apply inflateGetDictionary_siteOSA_proof.inflateGetDictionary_siteOSA_proof; first [exact IgdwClosedSA.igdw_closedSA | frame]. Qed.
