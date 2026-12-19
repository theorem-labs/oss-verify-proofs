(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dbA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require Spec Combined.

Definition image := DeflateBound.Combined.image.
Theorem verified : DeflateBound.Spec.contract image.
Proof.
  exact (DeflateBound.Combined.lift A_dbA.deflateBound_okA).
Qed.
Definition lower := DeflateBound.Combined.lower verified.
