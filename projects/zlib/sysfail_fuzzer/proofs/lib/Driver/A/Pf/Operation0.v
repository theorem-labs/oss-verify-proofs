(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A00_proof CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require compressBound_siteSA_proof.

Theorem operation_0 {rc : runConstT} resv : OperationBindA.operation resv 0%N.
Proof.
  unfold OperationBindA.operation. apply SA_A00_proof.SA_A00_proof;
    first [operation_frame | exact note_call | exact report_call |
           exact compressBound_siteSA_proof.compressBound_siteSA | reflexivity].
Qed.
