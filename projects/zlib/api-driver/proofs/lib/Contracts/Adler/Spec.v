(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Export Spec.

Definition checksum (q : input) := CkModel.adler32_z_model (seed q) (contents q).
Definition contract (M : machine input Z) := implements M checksum.
