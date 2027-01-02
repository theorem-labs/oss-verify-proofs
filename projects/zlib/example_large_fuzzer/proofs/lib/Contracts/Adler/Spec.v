(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require DeflateLz.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Checksum Require Export Spec.

Definition checksum (q : input) :=
  if Z.eqb (pointer q) 0 then 1%Z else DeflateLz.adler32_upd (seed q) (contents q).
Definition contract (M : machine input Z) := implements M checksum.
