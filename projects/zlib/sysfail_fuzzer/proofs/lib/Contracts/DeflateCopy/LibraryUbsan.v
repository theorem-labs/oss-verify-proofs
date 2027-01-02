(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateCopy Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdCopyClosedU.

Section Link.
Context {rc : runConstT}.
Variable deq : ZdCopyClosedU.DEQ_DC14_row.
Variable rdi : ZdCopyClosedU.RDI_DC14_row.
Variable ph : ZdCopyClosedU.PH_DEQ_row.

Definition image := DeflateCopy.Ubsan.layout_for ZdRepU.srep_def false.
Theorem verified : DeflateCopy.Spec.contract image.
Proof.
  exact (DeflateCopy.Ubsan.lift_mode _ false (ZdCopyClosedU.copy_closed rc deq rdi ph)).
Qed.

Definition provider : Total.implementation DeflateCopy.Spec.model :=
  Total.link DeflateCopy.Spec.model image verified
    (DeflateCopy.Ubsan.semantics ZdRepU.srep_def false).

Definition copy := DeflateCopy.Ubsan.lower_mode _ false (Total.verified provider).
End Link.
