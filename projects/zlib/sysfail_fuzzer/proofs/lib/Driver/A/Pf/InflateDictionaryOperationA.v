(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A16_proof SA_A16_sites InflateDictionaryAcquireA InflateDictionaryRunA InflateDictionaryMessageA CoreCallsA StageCallA.

Theorem operation_16 {rc:runConstT} resv :
  DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 16%N.
Proof.
  intro close. unfold DriverOperationsA.operation. apply SA_A16_proof.SA_A16_proof.
  - reflexivity.
  - exact (InflateDictionaryAcquireA.acquire resv close).
  - apply SA_A16_sites.STAGE16_of, StageCallA.stage_call.
  - exact (InflateDictionaryRunA.call resv).
  - apply SA_A16_sites.NOTE16_of, CoreCallsA.note_call.
  - exact (InflateDictionaryMessageA.message resv).
Qed.
