(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.
Import ProtectedAnd6More.Spatial.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Checksum Require AccessAndSpec.
Export AccessAndSpec.Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Adler Require Spec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Crc Require Spec.

Inductive algorithm := Adler32 | Crc32.
Definition digest a := match a with Adler32 => Adler.Spec.checksum | Crc32 => Crc.Spec.digest end.

Definition initial a (_ : unit) : Z :=
  match a with Adler32 => 1 | Crc32 => 0 end.
Definition contract a (M : machine unit Z) := implements M (initial a).
