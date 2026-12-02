(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DictionaryState7A DictionaryBody7A DictionaryInput7A
 DictionaryRead7A DictionaryPrint7A DictionaryKeep7A CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA DriverRuntimeKitA DriverDispatchA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
Theorem operation_7 {rc:runConstT} resv :
 DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 7%N.
Proof.
 intro close. unfold DriverOperationsA.operation,ArmStmtSA.arm_stmtSAx. intros until m.
 intros ok top fake fp inv len frame fk di room bits reserved gp0 tp0 f0 sys gz kit.
 pose proof inv as (c & closed).
 eapply DictionaryBody7A.SA_A07_core with (lo:=lo) (mid:=mid) (DB7:=DictionaryState7A.data) (exit_kitA:=DriverRuntimeKitA.kit);
   first [exact (DictionaryInput7A.want resv close)|exact (DictionaryRead7A.read resv)|exact (DictionaryPrint7A.note resv)|
    exact (DictionaryPrint7A.report resv)|exact (DictionaryKeep7A.keep resv close)|exact DriverDispatchA.exit_kit_keep|
    exact (FrameAlignment.A.arm_frame_aligned _ _ F FB RNG d s m c closed)|CoreCallsA.operation_frame|CoreCallsA.operation_cell|assumption|reflexivity].
Qed.
