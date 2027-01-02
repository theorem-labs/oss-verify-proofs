(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateTune_siteSA deflateTune_siteSA_proof.

Theorem tune_call {rc : runConstT} :
  deflateTune_siteSA.deflateTune_siteSA_stmt LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AInstanceFSAU.AI_SA.
Proof.
  apply deflateTune_siteSA_proof.deflateTune_siteSA_ok.
  - exact LibRepFullA.rep_lawsA_full.
  - rewrite AInstanceFSAU.AI_SA_aci. apply incl_appl. apply incl_refl.
Qed.
