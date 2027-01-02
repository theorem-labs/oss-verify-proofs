(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA stage_siteSA_stmt stage_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.

Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Theorem stage_call {rc : runConstT} : stage_siteSA_stmt.stage_siteSA_stmt LR HP AI.
Proof.
  apply stage_siteSA_proof.stage_siteSA; try operation_frame.
  all: first [operation_cell |exact (LibRepA.ll_hp_noneA _ _ LibRepFullA.lib_lawsA_full)
             |exact (LibRepA.ll_bytesA _ _ LibRepFullA.lib_lawsA_full)
             |intros m d ps LA LBL e L I; pose proof
               (LibRepA.ll_kindsA _ _ LibRepFullA.lib_lawsA_full _ _ _ _ _ _ L I)
               as (D & H & N & P & R & B & _); exact (conj D (conj H (conj N (conj P (conj R B))))) ].
Qed.
