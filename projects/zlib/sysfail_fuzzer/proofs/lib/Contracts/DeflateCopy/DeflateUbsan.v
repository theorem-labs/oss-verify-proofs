(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateCopy Require Spec Model Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdCopyClosedU ZdCopyClosedUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.

Section Link.
Context {rc : runConstT}.
Variable allocate : RMallocE.rmalloc_stmt_e.
Variable deq : ZdCopyClosedU.DEQ_DC14_row.
Variable rdi : ZdCopyClosedU.RDI_DC14_row.
Variable ph : ZdCopyClosedU.PH_DEQ_row.

Definition image := DeflateCopy.Ubsan.layout_for ZdRepU.srep_def true.
Theorem verified : DeflateCopy.Spec.contract image.
Proof.
  exact (DeflateCopy.Ubsan.lift_mode _ true (ZdCopyClosedUE.copy_closedU_e rc allocate deq rdi ph)).
Qed.

Definition provider : DeflateCopy.Model.implementation :=
  Total.link DeflateCopy.Spec.model image verified
    (DeflateCopy.Ubsan.semantics ZdRepU.srep_def true).

Definition copy := DeflateCopy.Ubsan.lower_mode _ true (Total.verified provider).
End Link.
