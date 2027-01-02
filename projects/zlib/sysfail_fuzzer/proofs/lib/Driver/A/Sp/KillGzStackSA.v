(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
Open Scope Z_scope.

Definition GZCLOSE_STACK_SA : Z := 45056.

Lemma GZCLOSE_STACK_SA_room :
  0 < GZCLOSE_STACK_SA /\ GZCLOSE_STACK_SA + 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ARM_STACK_A.
Proof. split; [reflexivity| intro X; vm_compute in X; discriminate X]. Qed.
