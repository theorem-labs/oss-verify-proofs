(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import zinfo_siteSAU compressBound_siteSA compressBound_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Query Require Spec Info Bound BoundModel.

Definition info := Info.api (seg_rom psegsAUS) (evtF psegsAUS) SAU_ZLIBVERSION SAU_ZLIBFLAGS SAU_ZVERSION.
Definition bound := Bound.abi (seg_rom psegsAUS) (evtF psegsAUS) A_COMPRESSBOUND.

Theorem verified : Spec.info info.
Proof.
  apply Info.link.
  - vm_compute. repeat split.
  - intros s t Q. apply zinfo_siteSAU.zlibVersion_siteSA.
  - intros s t Q. apply zinfo_siteSAU.zlibCompileFlags_siteSA.
Qed.

Theorem checked_bound : Spec.bound bound.
Proof.
  apply Bound.link. intros s n V t Q.
  apply compressBound_siteSA_proof.compressBound_siteSA. exact V.
Qed.

Theorem room : Spatial.implements bound Spec.size.
Proof. apply BoundModel.room; [exact checked_bound|intros s n [_ [V _]]; exact V]. Qed.

Theorem version : zinfo_siteSAU.zlibVersion_siteSA_stmt.
Proof. Query.Info.project (Info.returned _ _ _ _ _ verified Spec.Version). Qed.

Theorem flags : zinfo_siteSAU.zlibCompileFlags_siteSA_stmt.
Proof. Query.Info.project (Info.returned _ _ _ _ _ verified Spec.Flags). Qed.

Theorem compress_bound : compressBound_siteSA.compressBound_siteSA_stmt.
Proof. Bound.project (Bound.returned _ _ _ checked_bound). Qed.
