(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require FunctionalCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Ck Require CkWBase CkWIface CkW_crc.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import Direct Layout.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require DirectAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Import Spec.

Section Link.
Context {fx : FPState}.
Definition image : layout := ltac:(derive DirectAsan.instance CkWIface.S0_crc32_stmt CkWBase.img_ok msteps mkst).
Definition image_z : layout := ltac:(derive DirectAsan.instance CkWIface.S0_crc32_z_stmt CkWBase.img_ok msteps mkst).

Theorem verified : contract (abi image).
Proof. apply lift; [vm_compute; discriminate | exact CkW_crc.s0_crc32]. Qed.
Theorem verified_z : contract (abi_for image_z Wide false).
Proof. connect_wide CkW_crc.s0_crc32_z. Qed.

Theorem call : CkWIface.S0_crc32_stmt.
Proof. unpack verified. Qed.
Theorem call_z : CkWIface.S0_crc32_z_stmt.
Proof. unpack_wide verified_z. Qed.

Theorem result : Functional.functional (abi_for image Narrow false).
Proof. exact (proj1 (FunctionalCall.direct image Narrow false) verified). Qed.

Theorem result_z : Functional.functional (abi_for image_z Wide false).
Proof. exact (proj1 (FunctionalCall.direct image_z Wide false) verified_z). Qed.
End Link.
