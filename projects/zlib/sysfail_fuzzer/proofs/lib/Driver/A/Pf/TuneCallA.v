(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateTune_siteSA deflateTune_siteSA_proof.

Theorem tune_call {rc : runConstT} :
  deflateTune_siteSA.deflateTune_siteSA_stmt LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AInstanceFSA.AI_SA.
Proof.
  apply deflateTune_siteSA_proof.deflateTune_siteSA_ok.
  - exact LibRepFullA.rep_lawsA_full.
  - rewrite AInstanceFSA.AI_SA_aci. apply incl_appl. apply incl_refl.
Qed.
