(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA.
Local Open Scope Z_scope.
Definition zcXA (a : Z) : Prop := (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) \/ (RERRNO_A <= a < RERRNO_A + 4).
