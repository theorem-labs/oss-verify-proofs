(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.zlib.sysfail_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require PlainHaltsP.

Theorem plain_halts_holds : Statements.plain_halts.
Proof.
  intros en inp valid input noncount _.
  eapply PlainHaltsP.plain_halts_P; [apply Z.leb_le; reflexivity | exact valid | exact input | exact noncount].
Qed.
