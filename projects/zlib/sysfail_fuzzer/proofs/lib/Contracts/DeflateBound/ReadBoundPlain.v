(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLiftP ZdBoundP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZtGzP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require Spec Plain.

Definition image := DeflateBound.Plain.image ZdRepP.srep_def ZtRepP.trep.
Theorem verified : DeflateBound.Spec.contract image.
Proof.
  apply (DeflateBound.Plain.lift _ _). apply ZdLiftP.deflateBound_lift.
  - exact ZdDeqSmallU.deq_bound_ok.
  - exact (ZdBoundP.deflateBound_stmtP0_holds _ ZtGzP.trep_gz_r2P_ok).
Qed.
Definition lower := DeflateBound.Plain.lower ZdRepP.srep_def ZtRepP.trep verified.
