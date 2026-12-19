(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdPendingA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require Spec Combined.

Definition image := Pending.Combined.image.
Theorem verified : Pending.Spec.contract image.
Proof.
  exact (Pending.Combined.lift ZdPendingA2.deflatePending_stmtA_ok).
Qed.
Definition lower := Pending.Combined.lower verified.
