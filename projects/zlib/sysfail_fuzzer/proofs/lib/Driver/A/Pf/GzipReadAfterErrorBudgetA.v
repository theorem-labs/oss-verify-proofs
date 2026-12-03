(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
Local Open Scope Z_scope.
Definition remaining : Z := Eval cbv in (GzReadPW2.GZREAD_TICKS_W - 1).
