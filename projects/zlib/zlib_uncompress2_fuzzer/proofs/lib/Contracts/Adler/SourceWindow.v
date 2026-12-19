(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S7Adler.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S7AdlerBase S7AdlerIface.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.Contracts.Checksum Require Null NullDirect.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.

Definition image : layout := ltac:(derive_layout S7_adler32_stmt img_ok).
Theorem verified : contract (abi_for image Narrow true).
Proof. apply lift_for; [vm_compute; discriminate|exact S7Adler.s7_adler32]. Qed.

Theorem s7_adler32 : S7_adler32_stmt.
Proof. exact (lower_for image Narrow true checksum verified). Qed.

Theorem verified_null : Null.contract Null.Adler32 (NullDirect.leaf image Null.Adler32).
Proof. NullDirect.connect_leaf S7Adler.s7_adler32_null. Qed.
Theorem s7_adler32_null : S7_adler32_null_stmt.
Proof. NullDirect.unpack_leaf verified_null. Qed.
End Link.
