(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require CrcB_z.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg CkBShadow CkBIface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Null NullShadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Crc Require Import Spec ShadowCall.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Adler Require ShadowCall.

Definition image pc := Build_layout asegs pc CK_CRC32Z_STACK
  (fun m => rt_got m) (fun m => rt_shbase m /\ ck_sh m) (fun r => rng_aimg r /\ rng_aimg_sh r).

Theorem verified : contract (abi (image ACK_CRC32)).
Proof. lift_crc CrcB_z.crc32_proofA. Qed.
Theorem verified_z : contract (abi_for (image ACK_CRC32Z) Wide).
Proof. Adler.ShadowCall.lift_wide CrcB_z.crc32_z_proofA. Qed.

Theorem crc32_proofA : crc32_stmtA.
Proof. recover (image ACK_CRC32) verified. Qed.
Theorem crc32_z_proofA : crc32_z_stmtA.
Proof. Adler.ShadowCall.recover_wide verified_z. Qed.

Theorem verified_null : Null.contract Null.Crc32 (NullShadow.image (image ACK_CRC32) Null.Crc32).
Proof. NullShadow.connect CrcB_z.crc32_null_proofA. Qed.
Theorem crc32_null_proofA : crc32_null_stmtA.
Proof. NullShadow.unpack verified_null. Qed.
