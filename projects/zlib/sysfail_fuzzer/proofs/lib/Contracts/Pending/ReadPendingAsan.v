(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdPendingA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require Spec Asan.

Definition image := Pending.Asan.image.
Theorem verified : Pending.Spec.contract image.
Proof.
  exact (Pending.Asan.lift ZdPendingA2.deflatePending_stmtA_ok).
Qed.
Definition lower := Pending.Asan.lower verified.
