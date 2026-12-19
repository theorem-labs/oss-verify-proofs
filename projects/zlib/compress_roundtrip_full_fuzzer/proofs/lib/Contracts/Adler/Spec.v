(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Checksum Require Fold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Checksum Require Export Spec.

Definition checksum (q : input) :=
  if Z.eqb (pointer q) 0 then 1%Z else Fold.adler32_upd (seed q) (contents q).
Definition contract (M : machine input Z) := implements M checksum.
