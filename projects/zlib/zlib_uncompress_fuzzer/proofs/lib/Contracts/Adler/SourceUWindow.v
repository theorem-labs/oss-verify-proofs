(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9Adler.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9AdlerBase S9AdlerIface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Checksum Require Null NullDirect.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec RunCtx.
#[local] Existing Instance fx0.
Section Link.
Context {rc : RunCtx}.
#[local] Instance direct_fp : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.plain_halts_any_exit.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.plain_halts_any_exit.PropExec.fx0.

Definition image : layout := ltac:(derive_layout S9_adler32_stmt img_ok).
Theorem verified : contract (abi_for image Narrow true).
Proof. apply lift_for; [vm_compute; discriminate|exact S9Adler.s9_adler32]. Qed.

Theorem s9_adler32 : S9_adler32_stmt.
Proof. exact (lower_for image Narrow true checksum verified). Qed.

Theorem verified_null : Null.contract Null.Adler32 (NullDirect.leaf image Null.Adler32).
Proof. NullDirect.connect_leaf S9Adler.s9_adler32_null. Qed.
Theorem s9_adler32_null : S9_adler32_null_stmt.
Proof. NullDirect.unpack_leaf verified_null. Qed.
End Link.
