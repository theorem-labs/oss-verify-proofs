(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require AdlB_closed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg CkBShadow CkBIface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Null NullShadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Adler Require Import Spec ShadowCall.

Definition image pc := Build_layout asegs pc CK_ADLER32Z_STACK
  (fun m => rt_got m) (fun m => rt_shbase m) (fun r => rng_aimg r).

Theorem verified : contract (abi (image ACK_ADLER32)).
Proof. lift_machine AdlB_closed.adler32_A. Qed.
Theorem verified_z : contract (abi_for (image ACK_ADLER32Z) Wide).
Proof. lift_wide AdlB_closed.adler32_z_A. Qed.

Theorem adler32_A : adler32_stmtA.
Proof. recover (image ACK_ADLER32) verified. Qed.
Theorem adler32_z_A : adler32_z_stmtA.
Proof. recover_wide verified_z. Qed.

Theorem verified_null : Null.contract Null.Adler32 (NullShadow.image (image ACK_ADLER32) Null.Adler32).
Proof. NullShadow.connect AdlB_closed.adler32_null_A. Qed.
Theorem adler32_null_A : adler32_null_stmtA.
Proof. NullShadow.unpack verified_null. Qed.
