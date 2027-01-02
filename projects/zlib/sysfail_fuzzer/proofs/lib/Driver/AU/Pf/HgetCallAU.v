(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU hget0_siteSAU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.

Theorem hget0_call {rc : runConstT} :
  hget0_siteSAU.hget0_siteSAU_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSAU.AI_SA.
Proof.
  apply hget0_siteSAU_proof.hget0_siteSAU_proof.
  all: first [operation_frame |operation_cell |exact LibRepFullA.lib_lawsA_full
             |exact (LibRepA.ll_hp_nzA _ _ LibRepFullA.lib_lawsA_full)].
Qed.
