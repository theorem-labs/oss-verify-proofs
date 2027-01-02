(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLiftU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require Spec Ubsan.

Definition image := Pending.Ubsan.image ZdRepU.srep_def.
Theorem verified : Pending.Spec.contract image.
Proof.
  exact (Pending.Ubsan.lift _ (ZdLiftU.deflatePending_stmtU_r11 ZdDeqSmallU.deq_pend14_ok)).
Qed.
Definition lower := Pending.Ubsan.lower ZdRepU.srep_def verified.
