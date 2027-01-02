(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require U6Adler.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import PropExec U6AdlerBase U6AdlerIface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Adler Require Import Spec.

From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Checksum Require Null NullDirect.

Section Link.
Context {fx : FPState}.

Definition image : layout := ltac:(derive_layout U6_adler32_stmt img_ok).

Theorem verified : contract (abi_for image Narrow false).
Proof. apply lift_for; [vm_compute; discriminate|exact U6Adler.u6_adler32]. Qed.

Theorem u6_adler32 : U6_adler32_stmt.
Proof. exact (lower_for image Narrow false checksum verified). Qed.

Theorem verified_null : Null.contract Null.Adler32 (NullDirect.image image Null.Adler32).
Proof. NullDirect.connect U6Adler.u6_adler32_null. Qed.

Theorem u6_adler32_null : U6_adler32_null_stmt.
Proof. NullDirect.unpack verified_null. Qed.
End Link.
