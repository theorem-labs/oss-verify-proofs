(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.cks Require CkModel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Checksum Require Export Spec.

(* The machine model selects a different loop prefix for each alignment. *)
Definition digest (q : input) := CkModel.crc32_z_model (pointer q) (seed q) (contents q).
Definition contract (M : machine input Z) := implements M digest.
