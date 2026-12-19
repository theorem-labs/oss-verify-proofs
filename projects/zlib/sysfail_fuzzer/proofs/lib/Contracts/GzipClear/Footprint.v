(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.
Local Open Scope Z_scope.

Definition scratch (p : Z) :=
  Preserve.footprint (fun a => p <= a < p + 248)
    (fun a => p + 88 <= a < p + 96 \/ p + 120 <= a < p + 136).
