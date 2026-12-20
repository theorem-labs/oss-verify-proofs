(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.plain_halts_any_exit Require S8Adler S8AdlerApart.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.plain_halts_any_exit Require Import S8AdlerBase S8AdlerIface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Checksum Require Null NullDirect.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.

Definition image : layout := ltac:(derive_layout S8AdlerApart.S8_adler32_apart_stmt img_ok).
Theorem verified : contract (abi_for image Narrow false).
Proof. apply lift_for; [vm_compute; discriminate|exact S8AdlerApart.s8_adler32_apart]. Qed.

Theorem s8_adler32_apart : S8AdlerApart.S8_adler32_apart_stmt.
Proof. exact (lower_for image Narrow false checksum verified). Qed.

Theorem verified_null : Null.contract Null.Adler32 (NullDirect.leaf image Null.Adler32).
Proof. NullDirect.connect_leaf S8Adler.s8_adler32_null. Qed.
Theorem s8_adler32_null : S8_adler32_null_stmt.
Proof. NullDirect.unpack_leaf verified_null. Qed.
End Link.
