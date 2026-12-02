(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AssembleU UbsanOperations ClosedArmsU44 CloseGzipWriteU CloseGzipPrintU.

Theorem ubsan_impl_from_gzwrite (write : forall rc, @ClosedArmsU44.write_U_stmt rc) :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZTopDsl.ubsanD_impl_stmt ZS KD KI KG SD SI SG SF.
Proof.
  pose proof (UbsanOperations.ubsan_operations
    (fun rc => ClosedArmsU44.arm_44_U (write rc))
    (fun rc => CloseGzipWriteU.arm_45_U (write rc))
    (fun rc => CloseGzipWriteU.arm_46_U (write rc))
    (fun rc => CloseGzipWriteU.arm_47_U (write rc))
    (fun rc => @CloseGzipPrintU.arm_48_U rc)) as arms.
  exact (AssembleU.ubsan_impl_U (fun rc k bound _ => arms rc k bound)
    (fun rc => arms rc 27%N ltac:(reflexivity))).
Qed.
