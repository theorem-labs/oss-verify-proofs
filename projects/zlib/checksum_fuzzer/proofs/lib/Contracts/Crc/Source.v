(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require S0Fuzz_crc.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import S0FuzzBase S0FuzzIface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Null NullDirect.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Crc Require Import Spec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import PropExec.
Section Link.
Context {fx : FPState}.
#[local] Instance direct_fp : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.plain_halts_any_exit.PropExec.FPState :=
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.plain_halts_any_exit.PropExec.mkFP fp_regs fp_csr.

Definition image : layout := ltac:(derive_layout S0_crc32_stmt img_ok).
Definition image_z : layout := ltac:(derive_layout S0_crc32_z_stmt img_ok).
Theorem verified : contract (abi_for image Narrow true).
Proof. apply lift_for; [vm_compute; discriminate|exact S0Fuzz_crc.s0_crc32]. Qed.
Theorem verified_z : contract (abi_for image_z Wide true).
Proof. connect_wide S0Fuzz_crc.s0_crc32_z. Qed.

Theorem s0_crc32 : S0_crc32_stmt.
Proof. exact (lower_for image Narrow true digest verified). Qed.
Theorem s0_crc32_z : S0_crc32_z_stmt.
Proof. unpack_wide verified_z. Qed.

Theorem verified_null : Null.contract Null.Crc32 (NullDirect.leaf image Null.Crc32).
Proof. NullDirect.connect_leaf S0Fuzz_crc.s0_crc32_null. Qed.
Theorem s0_crc32_null : S0_crc32_null_stmt.
Proof. NullDirect.unpack_leaf verified_null. Qed.
End Link.
