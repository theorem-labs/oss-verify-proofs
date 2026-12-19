(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require S8Adler S8AdlerApart.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require Import S8AdlerBase S8AdlerIface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Checksum Require Null NullDirect.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require Import PropExec.
Section Link.
Context {fx : FPState}.
#[local] Instance direct_fp : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.FPState :=
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.mkFP fp_regs fp_csr.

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
