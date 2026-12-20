(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require AdlA_closed.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Adler Require Import Spec ShadowCall.

Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAImg OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAShadow OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.CkAIface.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require RuntimeCombined.
Definition image := Build_layout RuntimeCombined.instance asegs ACK_ADLER32 CK_ADLER32Z_STACK
  (fun m => rt_got m) (fun m => rt_shbase m) (fun r => rng_aimg r).
Theorem verified : contract (abi image).
Proof. lift_machine OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA.AdlA_closed.adler32_A. Qed.
Theorem adler32_A : adler32_stmtA.
Proof. recover image verified. Qed.
