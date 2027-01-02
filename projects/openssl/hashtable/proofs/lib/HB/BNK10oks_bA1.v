(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: the batch is checked in two halves, in BNK10oks_bA1p1.v and BNK10oks_bA1p2.v; this file joins them. *)
From Stdlib Require Import ZArith NArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.openssl.hashtable.images Require Import AsanUbsan.
From OSSVerify.Proofs.openssl.hashtable.lib Require Import PropExec ShapeAlg AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlanCore AsanNodesIO AsanInit.
From OSSVerify.Proofs.openssl.hashtable.lib Require Import CertRefl CxRel CxPlan CxPlanSound CxGlue CxBatch CxOfAps CxReblob.
From OSSVerify.Proofs.openssl.hashtable.lib Require Import HBPlanImage HBAtable HBArg HBCheckG HBChain HBHop HBBatch HBFam2 HBParity HBBatchF9 BNK10oS0 BNK10oIT BNK10oDks BNK10oks_bA1p1 BNK10oks_bA1p2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import APC. Import CAP. Import CXS.
Open Scope Z_scope.
Lemma bA1 : hbatch_ok true 400000 3000 NK10o_IT (map jA1 leaves) = true.
Proof.
  rewrite <- (firstn_skipn 11 leaves), map_app. unfold hbatch_ok. rewrite forallb_app.
  apply andb_true_intro. split; [exact bA1p1 | exact bA1p2].
Qed.
