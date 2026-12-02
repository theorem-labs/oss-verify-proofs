(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflatePrimeEntryA InflateResetEntryA InflateResetBodyA InflateResetResultA InflateResetSlotA InflateResetNoteA CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA DriverCloseSiteA DriverOperationsA DriverRuntimeKitA DriverDispatchA.

Theorem operation_15 {rc:runConstT} resv :
 DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 15%N.
Proof.
 intro close. unfold DriverOperationsA.operation. apply InflateResetBodyA.SA_A15_proof.
 - reflexivity.
 - exact (DeflatePrimeEntryA.store resv).
 - exact (InflateResetEntryA.want resv close).
 - exact (InflateResetResultA.reset resv).
 - exact (InflateResetResultA.reset2 resv).
 - exact (InflateResetNoteA.note resv).
 - exact (InflateResetSlotA.refile resv).
 - apply ArmReadKitSA.minv_u8_stepA;first [CoreCallsA.operation_frame|CoreCallsA.operation_cell].
 - apply ArmReadKitSA.presF_u8A.
 - apply ArmReadKitSA.dfk_presA.
 - exact DriverDispatchA.exit_kit_keep.
Qed.
