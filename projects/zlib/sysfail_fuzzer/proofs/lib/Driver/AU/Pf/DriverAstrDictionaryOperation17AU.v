(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDictionaryInput17AU DriverAstrDictionaryKeep17AU DriverAstrDictionaryPrint17AU DriverAstrDictionaryRead17AU DriverAstrDictionaryState17AU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryState17A DictionaryBody17A DictionaryInput17A
 DictionaryRead17A DictionaryPrint17A DictionaryKeep17A CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverRuntimeKitA DriverDispatchA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
Theorem operation_17 {rc:runConstT} resv :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv -> DriverAstrOperationsAU.operation resv 17%N.
Proof.
 intro close. unfold DriverAstrOperationsAU.operation,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.arm_stmtSAUx. intros until m.
 intros ok top fake fp inv len frame fk di room bits reserved gp0 tp0 f0 sys gz kit.
 pose proof inv as (c & closed).
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DictionaryBody17A.SAU_A07_core with (lo:=lo) (mid:=mid) (DB7:=DriverAstrDictionaryState17AU.data) (exit_kitA:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit);
   first [exact (DriverAstrDictionaryInput17AU.want resv close)|exact (DriverAstrDictionaryRead17AU.read resv)|exact (DriverAstrDictionaryPrint17AU.note resv)|
    exact (DriverAstrDictionaryPrint17AU.report resv)|exact (DriverAstrDictionaryKeep17AU.keep resv close)|exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep|
    exact (FrameAlignment.AU.arm_frame_aligned _ _ F FB RNG d s m c closed)|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell|assumption|reflexivity].
Qed.
