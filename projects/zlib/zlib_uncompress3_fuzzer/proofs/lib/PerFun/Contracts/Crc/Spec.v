(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require CkModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.
Import ProtectedAnd6More.Spatial.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Checksum Require AccessAndSpec.
Export AccessAndSpec.Spec.

(* The machine model selects a different loop prefix for each alignment. *)
Definition digest (q : input) := CkModel.crc32_z_model (pointer q) (seed q) (contents q).
Definition contract (M : machine input Z) := implements M digest.
