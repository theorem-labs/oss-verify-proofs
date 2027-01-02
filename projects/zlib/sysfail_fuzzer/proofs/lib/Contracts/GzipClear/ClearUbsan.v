(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzClearerrPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Ubsan.

Section Link.
Context {rc : runConstT}.
Theorem verified : contract Ubsan.image.
Proof. exact (Ubsan.lift GzClearerrPfU.gzclearerr_stmtSU_proof). Qed.
Definition lower := Ubsan.lower verified.
End Link.
