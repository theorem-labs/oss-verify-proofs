(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require note_msg_siteSA note_msg_siteSA_proof.
Theorem call {rc:runConstT} :
 note_msg_siteSA.note_msg_siteSA_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA.
Proof. apply note_msg_siteSA_proof.note_msg_siteSA_proof;first [CoreCallsA.operation_runtime|CoreCallsA.operation_cell|exact CoreCallsA.report_call|exact (GlobRelroHeapA.rtsl_heapA AInstanceFSA.AI_SA)]. Qed.
