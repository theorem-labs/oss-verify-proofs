(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dbA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require Spec Asan.

Definition image := DeflateBound.Asan.image.
Theorem verified : DeflateBound.Spec.contract image.
Proof.
  exact (DeflateBound.Asan.lift A_dbA.deflateBound_okA).
Qed.
Definition lower := DeflateBound.Asan.lower verified.
