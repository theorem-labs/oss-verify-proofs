(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import zlibVersion_seg_r2 zlibVersion_seg_r2_proof zlibCompileFlags_seg_r2 zlibCompileFlags_seg_r2_proof compressBound_seg_r2 compressBound_seg_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Query Require Spec Info Bound BoundModel.

Definition info := Info.api (seg_rom psegsS) (fun _ : unit => evt psegsS) P_ZLIBVERSION P_ZLIBFLAGS zlibVersion_seg_r2.A_ZVERSION.
Definition bound := Bound.abi (seg_rom psegsS) (fun _ : unit => evt psegsS) P_COMPRESSBOUND.

Theorem verified : Spec.info info.
Proof.
  apply Info.link.
  - vm_compute. repeat split.
  - intros s t Q. apply zlibVersion_seg_r2_proof.zlibVersion_seg_r2.
  - intros s t Q. apply zlibCompileFlags_seg_r2_proof.zlibCompileFlags_seg_r2.
Qed.

Theorem checked_bound : Spec.bound bound.
Proof.
  apply Bound.link. intros s n V t Q.
  apply compressBound_seg_r2_proof.compressBound_seg_r2. exact V.
Qed.

Theorem room : Spatial.implements bound Spec.size.
Proof. apply BoundModel.room; [exact checked_bound|intros s n [_ [V _]]; exact V]. Qed.

Theorem version : zlibVersion_seg_r2.zlibVersion_seg_r2_stmt.
Proof. Query.Info.project (Info.returned _ _ _ _ _ verified Spec.Version). Qed.

Theorem flags : zlibCompileFlags_seg_r2.zlibCompileFlags_seg_r2_stmt.
Proof. Query.Info.project (Info.returned _ _ _ _ _ verified Spec.Flags). Qed.

Theorem compress_bound : compressBound_seg_r2.compressBound_seg_r2_stmt.
Proof. Bound.project (Bound.returned _ _ _ checked_bound). Qed.
