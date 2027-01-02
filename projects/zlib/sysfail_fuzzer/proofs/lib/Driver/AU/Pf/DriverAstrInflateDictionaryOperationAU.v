(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateDictionaryAcquireAU DriverAstrInflateDictionaryMessageAU DriverAstrInflateDictionaryRunAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A16_proof SAU_A16_sites InflateDictionaryAcquireA InflateDictionaryRunA InflateDictionaryMessageA CoreCallsAU StageCallAU.

Theorem operation_16 {rc:runConstT} resv :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv -> DriverAstrOperationsAU.operation resv 16%N.
Proof.
  intro close. unfold DriverAstrOperationsAU.operation. apply SAU_A16_proof.SAU_A16_proof.
  - reflexivity.
  - exact (DriverAstrInflateDictionaryAcquireAU.acquire resv close).
  - apply SAU_A16_sites.STAGE16_of, DriverAstrCallsAU.stage.
  - exact (DriverAstrInflateDictionaryRunAU.call resv).
  - apply SAU_A16_sites.NOTE16_of, DriverAstrCallsAU.note.
  - exact (DriverAstrInflateDictionaryMessageAU.message resv).
Qed.
