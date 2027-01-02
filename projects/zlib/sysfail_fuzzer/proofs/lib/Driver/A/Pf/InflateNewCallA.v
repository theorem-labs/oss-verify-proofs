(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require NewStreamSiteA new_stream_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
Theorem new_stream_call {rc : runConstT} (resv : list (Z*Z)) :
 NewStreamSiteA.NewStreamSiteA_stmt resv LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA.
Proof. apply new_stream_siteSA_proof.NewStreamSiteA_ok; first [exact RelroCellsAS.got_std_lawA_ok |exact RelroCellsAS.stdc_lawA_ok |CoreCallsA.operation_frame |CoreCallsA.operation_runtime | idtac]. all: CoreCallsA.operation_cell. Qed.
