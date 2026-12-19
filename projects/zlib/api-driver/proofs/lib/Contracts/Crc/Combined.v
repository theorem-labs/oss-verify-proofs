(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require FunctionalCall.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Models.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CrcA_z.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Import Spec.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Import ShadowCall.

Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAImg OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAShadow OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAIface.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require RuntimeCombined.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import WideShadow.
Definition image pc := Build_layout RuntimeCombined.instance asegs pc CK_CRC32Z_STACK
  (fun m => rt_got m) (fun m => rt_shbase m /\ ck_sh m) (fun r => rng_aimg r /\ rng_aimg_sh r).
Theorem verified : contract (abi (image ACK_CRC32)).
Proof.
  unfold contract, digest. rewrite Models.combined.
  lift_crc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcA_z.crc32_proofA.
Qed.
Theorem crc32_A : crc32_stmtA.
Proof.
  pose proof verified as LinkProof.
  unfold contract, digest in LinkProof. rewrite Models.combined in LinkProof.
  recover (image ACK_CRC32) LinkProof.
Qed.

Theorem verified_z : contract (abi_for (image ACK_CRC32Z) Wide).
Proof.
  unfold contract, digest. rewrite Models.combined.
  lift_wide OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CrcA_z.crc32_z_proofA.
Qed.
Theorem crc32_z_A : crc32_z_stmtA.
Proof.
  pose proof verified_z as LinkProof.
  unfold contract, digest in LinkProof. rewrite Models.combined in LinkProof.
  recover_wide LinkProof.
Qed.

Theorem result : Functional.functional (abi_for (image ACK_CRC32) Narrow).
Proof. exact (proj1 (FunctionalCall.shadow (image ACK_CRC32) Narrow) verified). Qed.

Theorem result_z : Functional.functional (abi_for (image ACK_CRC32Z) Wide).
Proof. exact (proj1 (FunctionalCall.shadow (image ACK_CRC32Z) Wide) verified_z). Qed.
