(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateCopy Require Spec Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdCopyClosedP.

Section Link.
Context {rc : runConstT}.
Variable deq : ZdCopyClosedP.DEQ_DC14_row.
Variable rdi : ZdCopyClosedP.RDI_DC14_row.
Variable ph : ZdCopyClosedP.PH_DEQ_row.

Definition image := DeflateCopy.Plain.layout_for ZdRepP.srep_def false.
Theorem verified : DeflateCopy.Spec.contract image.
Proof.
  exact (DeflateCopy.Plain.lift_mode _ false (ZdCopyClosedP.copy_closedP rc deq rdi ph)).
Qed.

Definition provider : Total.implementation DeflateCopy.Spec.model :=
  Total.link DeflateCopy.Spec.model image verified
    (DeflateCopy.Plain.semantics ZdRepP.srep_def false).

Definition copy := DeflateCopy.Plain.lower_mode _ false (Total.verified provider).
End Link.
