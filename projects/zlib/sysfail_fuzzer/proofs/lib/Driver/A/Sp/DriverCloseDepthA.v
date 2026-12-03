(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
Local Open Scope Z_scope.

 
Definition depth : Z := 49152.

Lemma room : 0 < depth /\ depth + 32 <= ArmStmtSA.ARM_STACK_A.
Proof. split; [apply Z.ltb_lt | apply Z.leb_le]; reflexivity. Qed.
