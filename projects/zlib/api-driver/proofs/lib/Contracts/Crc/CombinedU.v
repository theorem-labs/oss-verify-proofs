(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require FunctionalCall.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Models.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require U0FuzzBase U0FuzzIface U0Fuzz_crc.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import Direct Layout.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require DirectCombined.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Import Spec.

Section Link.
Context {fx : FPState}.
Definition image : layout := ltac:(derive DirectCombined.instance U0FuzzIface.U0_crc32_stmt U0FuzzBase.img_ok msteps mkst).
Definition image_z : layout := ltac:(derive DirectCombined.instance U0FuzzIface.U0_crc32_z_stmt U0FuzzBase.img_ok msteps mkst).

Theorem verified : contract (abi image).
Proof.
  unfold contract, digest. rewrite Models.combined.
  apply lift; [vm_compute; discriminate | exact U0Fuzz_crc.u0_crc32].
Qed.
Theorem verified_z : contract (abi_for image_z Wide false).
Proof.
  unfold contract, digest. rewrite Models.combined.
  connect_wide U0Fuzz_crc.u0_crc32_z.
Qed.

Theorem call : U0FuzzIface.U0_crc32_stmt.
Proof.
  pose proof verified as LinkProof.
  unfold contract, digest in LinkProof. rewrite Models.combined in LinkProof.
  unpack LinkProof.
Qed.
Theorem call_z : U0FuzzIface.U0_crc32_z_stmt.
Proof.
  pose proof verified_z as LinkProof.
  unfold contract, digest in LinkProof. rewrite Models.combined in LinkProof.
  unpack_wide LinkProof.
Qed.

Theorem result : Functional.functional (abi_for image Narrow false).
Proof. exact (proj1 (FunctionalCall.direct image Narrow false) verified). Qed.

Theorem result_z : Functional.functional (abi_for image_z Wide false).
Proof. exact (proj1 (FunctionalCall.direct image_z Wide false) verified_z). Qed.
End Link.
