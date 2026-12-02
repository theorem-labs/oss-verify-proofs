(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateResetEntryA DeflateResetBodyA DeflateResetSlotA DeflateResetResultA DeflateResetNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseSiteA DriverOperationsA DriverRuntimeKitA DriverDispatchA.

Theorem operation_13 {rc:runConstT} resv :
  DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 13%N.
Proof.
  intro close. unfold DriverOperationsA.operation. apply DeflateResetBodyA.SA_A13_proof.
  - reflexivity.
  - exact (DeflateResetEntryA.store resv).
  - exact (DeflateResetEntryA.want resv close).
  - exact (DeflateResetResultA.reset resv).
  - exact (DeflateResetSlotA.clear resv).
  - exact (DeflateResetNoteA.note resv).
  - exact DriverDispatchA.exit_kit_keep.
  - intros m [((_ & _ & locale) & _) _];exact locale.
Qed.
