(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require S6Adler.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import PropExec S6AdlerBase S6AdlerIface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Adler Require Import Spec.

Section Link.
Context {fx : FPState}.

Definition image : layout := ltac:(derive_layout S6_adler32_stmt img_ok).

Theorem verified : contract (abi_for image Narrow false).
Proof. apply lift_for; [vm_compute; discriminate|exact S6Adler.s6_adler32]. Qed.

Theorem s6_adler32 : S6_adler32_stmt.
Proof. exact (lower_for image Narrow false checksum verified). Qed.
End Link.
