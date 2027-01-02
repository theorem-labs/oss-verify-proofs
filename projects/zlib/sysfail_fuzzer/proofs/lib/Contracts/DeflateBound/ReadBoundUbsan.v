(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLiftU ZdBoundU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require Spec Ubsan.

Definition image := DeflateBound.Ubsan.image ZdRepU.srep_def ZtRepU.trep.
Theorem verified : DeflateBound.Spec.contract image.
Proof.
  apply (DeflateBound.Ubsan.lift _ _). apply ZdLiftU.deflateBound_lift.
  - exact ZdDeqSmallU.deq_bound_ok.
  - exact (ZdBoundU.deflateBound_stmtU0_holds _ ZtGzU.trep_gz_r2_ok).
Qed.
Definition lower := DeflateBound.Ubsan.lower ZdRepU.srep_def ZtRepU.trep verified.
