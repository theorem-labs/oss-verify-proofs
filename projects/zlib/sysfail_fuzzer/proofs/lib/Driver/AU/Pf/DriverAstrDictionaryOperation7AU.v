(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDictionaryInput7AU DriverAstrDictionaryKeep7AU DriverAstrDictionaryPrint7AU DriverAstrDictionaryRead7AU DriverAstrDictionaryState7AU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryState7A DictionaryBody7A DictionaryInput7A
 DictionaryRead7A DictionaryPrint7A DictionaryKeep7A CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverRuntimeKitA DriverDispatchA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
Theorem operation_7 {rc:runConstT} resv :
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv -> DriverAstrOperationsAU.operation resv 7%N.
Proof.
 intro close. unfold DriverAstrOperationsAU.operation,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.arm_stmtSAUx. intros until m.
 intros ok top fake fp inv len frame fk di room bits reserved gp0 tp0 f0 sys gz kit.
 pose proof inv as (c & closed).
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DictionaryBody7A.SAU_A07_core with (lo:=lo) (mid:=mid) (DB7:=DriverAstrDictionaryState7AU.data) (exit_kitA:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit);
   first [exact (DriverAstrDictionaryInput7AU.want resv close)|exact (DriverAstrDictionaryRead7AU.read resv)|exact (DriverAstrDictionaryPrint7AU.note resv)|
    exact (DriverAstrDictionaryPrint7AU.report resv)|exact (DriverAstrDictionaryKeep7AU.keep resv close)|exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep|
    exact (FrameAlignment.AU.arm_frame_aligned _ _ F FB RNG d s m c closed)|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell|assumption|reflexivity].
Qed.
