(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateCopy Require Spec Model Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdCopyClosedP ZdCopyClosedPE.

Section Link.
Context {rc : runConstT}.
Variable deq : ZdCopyClosedP.DEQ_DC14_row.
Variable rdi : ZdCopyClosedP.RDI_DC14_row.
Variable ph : ZdCopyClosedP.PH_DEQ_row.

Definition image := DeflateCopy.Plain.layout_for ZdRepP.srep_def true.
Theorem verified : DeflateCopy.Spec.contract image.
Proof.
  exact (DeflateCopy.Plain.lift_mode _ true (ZdCopyClosedPE.copy_closedP_e rc deq rdi ph)).
Qed.

Definition provider : DeflateCopy.Model.implementation :=
  Total.link DeflateCopy.Spec.model image verified
    (DeflateCopy.Plain.semantics ZdRepP.srep_def true).

Definition copy := DeflateCopy.Plain.lower_mode _ true (Total.verified provider).
End Link.
