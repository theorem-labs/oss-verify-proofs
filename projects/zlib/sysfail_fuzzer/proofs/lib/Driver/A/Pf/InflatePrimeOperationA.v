(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflatePrimeBodyA InflatePrimeEntryA InflatePrimeByteA
  InflatePrimeShortA InflatePrimeApplyA InflatePrimeCallA InflatePrimeNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseSiteA DriverOperationsA.

Theorem operation_19 {rc:runConstT} resv :
  DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 19%N.
Proof.
  intro close. unfold DriverOperationsA.operation. eapply InflatePrimeBodyA.iprime_SA.
  - reflexivity.
  - exact (InflatePrimeEntryA.want resv close).
  - exact (InflatePrimeByteA.byte resv).
  - exact (InflatePrimeShortA.short resv).
  - apply InflatePrimeApplyA.PRIME19_cl. exact InflatePrimeCallA.prime.
  - exact (InflatePrimeNoteA.note resv).
Qed.
