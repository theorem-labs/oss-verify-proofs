(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflatePrimeEntryA DeflatePrimeBodyA DeflatePrimeReadsA DeflatePrimeShortA
  PrimeScopeA PrimeUpdateA PrimePendingA PrimeClearA PrimeNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseSiteA DriverOperationsA DriverRuntimeKitA DriverDispatchA LibLawsSlotA.

Theorem operation_9 {rc:runConstT} resv :
  DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 9%N.
Proof.
  intro close. unfold DriverOperationsA.operation. eapply DeflatePrimeBodyA.SA_A09_proof with (IN09:=PrimeScopeA.frame).
  - reflexivity.
  - exact (DeflatePrimeEntryA.store resv).
  - exact (DeflatePrimeEntryA.want resv close).
  - exact (DeflatePrimeReadsA.byte resv).
  - exact (DeflatePrimeShortA.short resv).
  - exact (PrimeScopeA.open_scope resv).
  - exact (PrimeScopeA.close_scope resv).
  - exact (PrimeScopeA.inside_scope resv).
  - exact (PrimePendingA.first resv).
  - exact (PrimePendingA.second resv).
  - exact (PrimeUpdateA.reset resv).
  - exact (PrimeClearA.clear resv).
  - exact (PrimeUpdateA.prime resv).
  - exact (PrimeNoteA.note resv).
  - apply LibLawsSlotA.LR_DEF_UNUSED_lawA_ok.
  - exact DriverDispatchA.exit_kit_keep.
  - intros m [((_ & _ & locale) & _) _];exact locale.
Qed.
