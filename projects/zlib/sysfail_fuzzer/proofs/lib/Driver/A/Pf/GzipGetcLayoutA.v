(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverSlotsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA GzipFetchLayoutA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma child {rc:runConstT} F FB byte_frame :
  actx_okA F -> ABase.ablk FB (FB+1024) -> DriverSlotsA.slot F ->
  GzipFetchLayoutA.required (ac_L F)
    (ABase.mkABlock (ABase.ABFake 0) byte_frame 64 :: ac_fk (arm_ctxA F FB)).
Proof.
  intros ctx block slots. split.
  - exact (DriverSlotsA.after_getc _ _ byte_frame (proj2 (DriverSlotsA.operation_push F FB slots))).
  - exact (proj2 (GzipFetchIndexedA.driver F FB ctx block)).
Qed.
