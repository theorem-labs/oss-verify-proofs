(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU SharedCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA note_msg_siteSA_proof.
Theorem call {rc:runConstT} :
 note_msg_siteSA.note_msg_siteSA_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSAU.AI_SA.
Proof. apply note_msg_siteSA_proof.note_msg_siteSA_proof;first [solve [CoreCallsAU.note_laws]|CoreCallsAU.operation_cell|exact SharedCallsAU.report_call|exact (GlobRelroHeapA.rtsl_heapA AInstanceFSAU.AI_SA)]. Qed.
