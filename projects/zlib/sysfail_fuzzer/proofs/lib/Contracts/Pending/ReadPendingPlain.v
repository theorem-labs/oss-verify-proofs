(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLiftP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require Spec Plain.

Definition image := Pending.Plain.image ZdRepP.srep_def.
Theorem verified : Pending.Spec.contract image.
Proof.
  exact (Pending.Plain.lift _ (ZdLiftP.deflatePending_stmtP_r11 ZdDeqSmallU.deq_pend14_ok)).
Qed.
Definition lower := Pending.Plain.lower ZdRepP.srep_def verified.
