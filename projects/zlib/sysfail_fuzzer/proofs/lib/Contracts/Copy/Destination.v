(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Import Spec.

Record request (S : Type) := locate {
  logical : input S; destination : Z; storage : list (bv 8)
}.
Arguments locate {S}.
Arguments logical {S}.
Arguments destination {S}.
Arguments storage {S}.
