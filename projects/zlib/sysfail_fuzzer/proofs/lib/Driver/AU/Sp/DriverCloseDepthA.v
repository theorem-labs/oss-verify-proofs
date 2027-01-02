(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
Local Open Scope Z_scope.

 
Definition depth : Z := 49152.

Lemma room : 0 < depth /\ depth + 32 <= ArmStmtSAU.ARM_STACK_A.
Proof. split; [apply Z.ltb_lt | apply Z.leb_le]; reflexivity. Qed.
