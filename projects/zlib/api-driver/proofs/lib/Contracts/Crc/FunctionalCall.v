(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require CkMathCrc.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Direct Shadow Access.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Resource.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Import Spec.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Export Functional.

Lemma interpreted (L : Access.layout) :
  contract (Access.abi L) <-> functional (Access.abi L).
Proof.
  apply refine_crc. intros s q H.
  exact (Resource.bytes (Access.interpret L s) (pointer q) (contents q) (Access.memory L s) H).
Qed.

Definition direct L w b := interpreted (Direct.reader L w b).
Definition shadow L w := interpreted (Shadow.reader L w).
