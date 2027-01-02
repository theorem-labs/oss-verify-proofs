(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require Import zinfo_siteSA compressBound_siteSA compressBound_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Query Require Spec Info Bound BoundModel.

Definition info := Info.api (seg_rom psegsAS) (evtF psegsAS) SA_ZLIBVERSION SA_ZLIBFLAGS SA_ZVERSION.
Definition bound := Bound.abi (seg_rom psegsAS) (evtF psegsAS) A_COMPRESSBOUND.

Theorem verified : Spec.info info.
Proof.
  apply Info.link.
  - vm_compute. repeat split.
  - intros s t Q. apply zinfo_siteSA.zlibVersion_siteSA.
  - intros s t Q. apply zinfo_siteSA.zlibCompileFlags_siteSA.
Qed.

Theorem checked_bound : Spec.bound bound.
Proof.
  apply Bound.link. intros s n V t Q.
  apply compressBound_siteSA_proof.compressBound_siteSA. exact V.
Qed.

Theorem room : Spatial.implements bound Spec.size.
Proof. apply BoundModel.room; [exact checked_bound|intros s n [_ [V _]]; exact V]. Qed.

Theorem version : zinfo_siteSA.zlibVersion_siteSA_stmt.
Proof. Query.Info.project (Info.returned _ _ _ _ _ verified Spec.Version). Qed.

Theorem flags : zinfo_siteSA.zlibCompileFlags_siteSA_stmt.
Proof. Query.Info.project (Info.returned _ _ _ _ _ verified Spec.Flags). Qed.

Theorem compress_bound : compressBound_siteSA.compressBound_siteSA_stmt.
Proof. Bound.project (Bound.returned _ _ _ checked_bound). Qed.
